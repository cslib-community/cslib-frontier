/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Intra-Cubby 7-Block Naor–Reingold Permutation Loop for `QuotientCodeProg`

This module compiles and verifies the 7-block (21-step) intra-cubby Naor–Reingold permutation
loop (`nrIntraLoopGenProg`) used in forward key quotienting (`encodeKeyGenProg`) and inverse key
reconstruction (`decodeKeyGenProg`), supporting Sections 5.1 and 5.3 of
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`) and [NaorReingold1999].

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.NrIntraLoopInput`, `encNrIntraLoopInput`,
  `NrIntraLoopPre`: 34-word input record, register encoding, and safety precondition for the
  intra-cubby Naor–Reingold loop.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrIntraLoopGenProg`: parameter-free
  `Memory.Prog ℕ` implementing both forward (`dir = 0`) and inverse (`dir ≠ 0`) 7-block
  intra-cubby permutations.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_nrIntraLoopGen`: uniform width-free
  (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for `nrIntraLoopGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.clientState_nrIntraLoopGenProg`,
  `clientResult_nrIntraLoopGenProg_lt`, `memoryCost_nrIntraLoop_mkQEnv`: read-only state
  preservation, output range bound (`< 2 ^ sixEll`), and exact memory charge
  (`n * singleEvalCost c`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrIntraLoop_framedTriple`: read-only
  `Memory.FramedTriple` refinement against `intraNREquiv` (forward) and `(intraNREquiv ...).symm`
  (inverse).

## Implementation notes

The 21-step loop is compiled once via `Realizes.iterate₀` over a private single-step program
`nrIntraStepGenProg`, keeping the per-step state (`NrIntraEnv`, `NrIntraState`), loop invariant
(`NrIntraLoopInv`), and per-block Feistel composition (`nrComposedPair`) private to this module.
Direction-indexed seed lookup (`nrIntraSeedIdx`) and block selection (`nrIntraBlocksForDir`)
factor out the shared forward/inverse indexing across both realization and framed-triple proofs.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local wram_arith] cubbyExp

private structure NrInBounds (U w n_max pfx inHalf : ℕ) : Prop where
  halfShiftLt : inHalf <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) < 2 ^ Nat.log 2 n_max
  packedLt :
    pfx ||| (inHalf <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) < 2 ^ Nat.log 2 n_max

private theorem nrInBounds_of_geom {U w n_max pfx inHalf : ℕ} (g : KickGeom U w n_max)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (hin : inHalf < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    NrInBounds U w n_max pfx inHalf := by
  have hadd := g.hadd_m
  have hell := g.hell1
  constructor <;> (unfold cubbyExp at *; fits)

private structure NrIntraEnv where
  qenv : QEnv
  pfx : ℕ
  dir : ℕ

private word_enc_structure encNrIntraEnv : NrIntraEnv where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords

private structure NrIntraState where
  j : ℕ
  lo : ℕ
  hi : ℕ

private word_enc_structure encNrIntraState : NrIntraState where
  j : wordWords,
  lo : wordWords,
  hi : wordWords

private instance : WordEncoding NrIntraState := ⟨3, encNrIntraState⟩

/-- Input record for the parameter-free intra-cubby 7-block Naor–Reingold loop (`34` words). -/
structure NrIntraLoopInput where
  /-- Runtime quotienting and double-tabulation environment (`30` words). -/
  qenv : QEnv
  /-- Packed facility/cubby prefix `fac ||| (cLocal <<< fBits)`. -/
  pfx : ℕ
  /-- Direction flag (`0` for forward `intraNREquiv`, nonzero for inverse). -/
  dir : ℕ
  /-- Initial `cubbyExp n_max`-bit intra-cubby slot coordinate. -/
  sIn : ℕ
  /-- Number of Feistel rounds to execute (`21` for 7 three-round blocks). -/
  nRounds : ℕ

/-- Faithful 34-word register encoding of `NrIntraLoopInput`:
* words `0..29`: `qenv` (`QEnv`, see `encQEnv`),
* word `30`: `pfx`,
* word `31`: `dir`,
* word `32`: `sIn`,
* word `33`: `nRounds`. -/
word_enc_structure encNrIntraLoopInput : NrIntraLoopInput where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords,
  sIn : wordWords,
  nRounds : wordWords

private abbrev nrIntraSeedIdx (dir j : ℕ) : ℕ :=
  if dir = 0 then 3 + j else 23 - j

private theorem nrIntraSeedIdx_lt {dir j : ℕ} (hj : j < 21) : nrIntraSeedIdx dir j < 32 := by
  by_cases hd : dir = 0 <;> simp only [nrIntraSeedIdx, hd, ↓reduceIte] <;> omega

private def nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) : Memory.Prog NrIntraState := do
  let env := d.1
  let st := d.2
  let hp := env.qenv.hp
  let qp := env.qenv.qp
  let idx ←
    if env.dir = 0 then
      let c3 ← pure 3
      pure (c3 + st.j)
    else
      let c23 ← pure 23
      pure (c23 - st.j)
  let off ← pure (idx * qp.sStride)
  let sBase ← pure (qp.sBase0 + off)
  let c3 ← pure 3
  let rem ← pure (st.j % c3)
  let c1 ← pure 1
  let inHalf ← if rem = c1 then pure st.hi else pure st.lo
  let shHalf ← pure (inHalf <<< qp.shPfxHi)
  let uVal ← pure (env.pfx ||| shHalf)
  let c0 ← pure 0
  let raw ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, c0), uVal))
  let mVal ← pure (raw &&& qp.maskHalf)
  let jNext ← pure (st.j + c1)
  if rem = c1 then
    let loNext ← pure (st.lo ^^^ mVal)
    pure ⟨jNext, loNext, st.hi⟩
  else
    let hiNext ← pure (st.hi ^^^ mVal)
    pure ⟨jNext, st.lo, hiNext⟩

private structure NrIntraStepPre (w : ℕ) (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) : Prop where
  env : QuotientEnv w d.1.qenv s
  jLt : d.2.j < 21
  dirFit : Fits w d.1.dir
  pfxLt : d.1.pfx < 2 ^ d.1.qenv.qp.shPfxHi
  loLt : d.2.lo < 2 ^ d.1.qenv.qp.threeEll
  hiLt : d.2.hi < 2 ^ d.1.qenv.qp.threeEll

private theorem memoryCost_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) (s : Memory.State) :
    memoryCost (nrIntraStepGenProg d) s =
      1 + 2 * BitPackedDoubleTabulation.hpD d.1.qenv.hp *
        (BitPackedDoubleTabulation.hpCTab d.1.qenv.hp + 2) := by
  unfold nrIntraStepGenProg
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind] <;>
    simp only [memoryCost_bind', memoryCost_pure,
      BitPackedDoubleTabulation.memoryCost_evalGenProg, Nat.add_zero]

private theorem memoryCost_nrIntraStepGenProg_pos (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) : 1 ≤ memoryCost (nrIntraStepGenProg d) s := by
  rw [memoryCost_nrIntraStepGenProg]
  omega

private theorem clientState_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraStepGenProg d) = s := by
  unfold nrIntraStepGenProg
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind] <;>
    rw [StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg] <;>
    rfl

private def nrIntraStepResult (env : NrIntraEnv) (j lo hi : ℕ) (s : Memory.State) : NrIntraState :=
  let sBase := env.qenv.qp.sBase0 + nrIntraSeedIdx env.dir j * env.qenv.qp.sStride
  let inHalf := if j % 3 = 1 then hi else lo
  let uVal := env.pfx ||| (inHalf <<< env.qenv.qp.shPfxHi)
  let raw := (Memory.spec 0).clientResult s
    (BitPackedDoubleTabulation.evalGenProg (env.qenv.hp, ((sBase, 0), uVal)))
  let mVal := raw &&& env.qenv.qp.maskHalf
  if j % 3 = 1 then ⟨j + 1, lo ^^^ mVal, hi⟩ else ⟨j + 1, lo, hi ^^^ mVal⟩

private theorem clientResult_nrIntraStepGenProg (env : NrIntraEnv) (j lo hi : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (nrIntraStepGenProg (env, ⟨j, lo, hi⟩)) =
      nrIntraStepResult env j lo hi s := by
  unfold nrIntraStepGenProg nrIntraStepResult nrIntraSeedIdx
  by_cases hdir : env.dir = 0 <;> by_cases hrem : j % 3 = 1 <;>
    simp only [hdir, hrem, ↓reduceIte, pure_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]

private theorem realizes_nrIntraStepGen :
    Realizes .exact nrIntraStepGenProg
      (appendWords encNrIntraEnv encNrIntraState) encNrIntraState
      NrIntraStepPre (fun _ _ => 0) := by
  unfold nrIntraStepGenProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals
    -- Unpack the step precondition and translate field bounds to concrete `mkQuotientParams`.
    rcases d with ⟨⟨qenv, pfx, dir⟩, ⟨j, lo, hi⟩⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hj, hdir, hpfx, hlo, hhi⟩ := h
    dsimp only at hw hj hdir hpfx hlo hhi ⊢
    have g := hw.geom
    have hpfx' : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) := hw.shPfxHi_eq ▸ hpfx
    have hlo' : lo < 2 ^ (3 * Dynamic.logLogFactor n_max) := hw.threeEll_eq ▸ hlo
    have hhi' : hi < 2 ^ (3 * Dynamic.logLogFactor n_max) := hw.threeEll_eq ▸ hhi
    -- Derive shifted-half, packed-input, and XOR output fits for both Feistel branches.
    have hnrLo := nrInBounds_of_geom g hpfx' hlo'
    have hnrHi := nrInBounds_of_geom g hpfx' hhi'
    have hxorFit {half raw : ℕ} (hhalf : half < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
        Fits w (half ^^^ (raw &&& qenv.qp.maskHalf)) :=
      (Nat.xor_lt_two_pow hhalf (hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt raw _)).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two g.threeEll_lt_w)
    first
    | omega
    | exact fits_of_lt_pow64 hw (by omega)
    | exact (hw.seedSlot (by omega)).offFits
    | exact (hw.seedSlot (by omega)).baseFits
    | exact g.fits_of_lt_log (hw.shPfxHi_eq.symm ▸ hnrLo.halfShiftLt)
    | exact g.fits_of_lt_log (hw.shPfxHi_eq.symm ▸ hnrHi.halfShiftLt)
    | exact hw.shPfxHi_eq.symm ▸ fits_of_lt_keyBits hw hnrLo.packedLt g.hm_le_a
    | exact hw.shPfxHi_eq.symm ▸ fits_of_lt_keyBits hw hnrHi.packedLt g.hm_le_a
    | exact evalGenPre_of_witness hw (by omega) (by decide)
        (hw.shPfxHi_eq.symm ▸ le_maskM_of_lt_keyBits hw hnrLo.packedLt g.hm_le_a)
    | exact evalGenPre_of_witness hw (by omega) (by decide)
        (hw.shPfxHi_eq.symm ▸ le_maskM_of_lt_keyBits hw hnrHi.packedLt g.hm_le_a)
    | exact hxorFit hlo'
    | exact hxorFit hhi'

private def nrIntraLoopInnerGenProg (p : (NrIntraEnv × NrIntraState) × ℕ) :
    Memory.Prog NrIntraState :=
  iterate nrIntraStepGenProg p.1.1 p.2 p.1.2

private theorem realizes_nrIntraLoopInnerGen :
    Realizes .exact nrIntraLoopInnerGenProg
      (appendWords (appendWords encNrIntraEnv encNrIntraState) wordWords) encNrIntraState
      (fun w p s => iterationSafe nrIntraStepGenProg NrIntraStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encNrIntraEnv encNrIntraState
    realizes_nrIntraStepGen memoryCost_nrIntraStepGenProg_pos

/-- Parameter-free `Memory.Prog ℕ` executing `d.nRounds` steps of the intra-cubby Naor–Reingold
Feistel permutation in direction `d.dir` (`0` forward, nonzero inverse). -/
def nrIntraLoopGenProg (d : NrIntraLoopInput) : Memory.Prog ℕ := do
  let qp := d.qenv.qp
  let lo0 ← pure (d.sIn &&& qp.maskHalf)
  let hi0 ← pure (d.sIn >>> qp.threeEll)
  let c0 ← pure 0
  let res ← nrIntraLoopInnerGenProg ((⟨d.qenv, d.pfx, d.dir⟩, ⟨c0, lo0, hi0⟩), d.nRounds)
  let shHi ← pure (res.hi <<< qp.threeEll)
  pure (res.lo ||| shHi)

/-- Safety precondition for `nrIntraLoopGenProg`. -/
structure NrIntraLoopPre (w : ℕ) (d : NrIntraLoopInput) (s : Memory.State) : Prop where
  /-- Well-formed runtime quotienting environment in `s`. -/
  env : QuotientEnv w d.qenv s
  /-- Round count does not exceed the `21` steps of 7 three-round blocks. -/
  nLe : d.nRounds ≤ 21
  /-- Direction flag fits in a `w`-bit word. -/
  dirFit : Fits w d.dir
  /-- Packed facility/cubby prefix fits below `2 ^ shPfxHi`. -/
  pfxLt : d.pfx < 2 ^ d.qenv.qp.shPfxHi
  /-- Input slot index fits below `2 ^ sixEll`. -/
  sInLt : d.sIn < 2 ^ d.qenv.qp.sixEll

private abbrev nrIntraLoopEnv (d : NrIntraLoopInput) : NrIntraEnv :=
  ⟨d.qenv, d.pfx, d.dir⟩

private abbrev nrIntraInitState (d : NrIntraLoopInput) : NrIntraState :=
  ⟨0, d.sIn &&& d.qenv.qp.maskHalf, d.sIn >>> d.qenv.qp.threeEll⟩

private structure NrIntraLoopInv (d : NrIntraLoopInput) (s : Memory.State)
    (rem : ℕ) (st : NrIntraState) (t : Memory.State) : Prop where
  stepRemEq : st.j + rem = d.nRounds
  loLt : st.lo < 2 ^ d.qenv.qp.threeEll
  hiLt : st.hi < 2 ^ d.qenv.qp.threeEll
  stateEq : t = s

private theorem nrIntraLoop_stepInv {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s)
    (hmask : d.qenv.qp.maskHalf = 2 ^ d.qenv.qp.threeEll - 1)
    (rem : ℕ) (st : NrIntraState) (t : Memory.State)
    (hI : NrIntraLoopInv d s (rem + 1) st t) :
    NrIntraStepPre w (nrIntraLoopEnv d, st) t ∧
    NrIntraLoopInv d s rem
      ((Memory.spec 0).clientResult t (nrIntraStepGenProg (nrIntraLoopEnv d, st)))
      ((Memory.spec 0).clientState t (nrIntraStepGenProg (nrIntraLoopEnv d, st))) := by
  rcases st with ⟨j, lo, hi⟩
  rcases hI with ⟨hsum, hlo, hhi, ht⟩
  dsimp only at hsum hlo hhi
  subst t
  have hnLe := hpre.nLe
  refine ⟨⟨hpre.env, ?_, hpre.dirFit, hpre.pfxLt, hlo, hhi⟩, ?_⟩
  · change j < 21
    omega
  · rw [clientState_nrIntraStepGenProg, clientResult_nrIntraStepGenProg]
    unfold nrIntraStepResult
    by_cases hrem : j % 3 = 1 <;> simp only [hrem, ↓reduceIte]
    · refine ⟨?_, hmask ▸ Nat.xor_lt_two_pow hlo (Nat.and_two_pow_sub_one_lt _ _), hhi, rfl⟩
      dsimp only
      omega
    · refine ⟨?_, hlo, hmask ▸ Nat.xor_lt_two_pow hhi (Nat.and_two_pow_sub_one_lt _ _), rfl⟩
      dsimp only
      omega

private abbrev nrIntraLoopRes (d : NrIntraLoopInput) (s : Memory.State) : NrIntraState :=
  (Memory.spec 0).clientResult s
    (iterate nrIntraStepGenProg (nrIntraLoopEnv d) d.nRounds (nrIntraInitState d))

private structure NrIntraLoopBounds (w : ℕ) (d : NrIntraLoopInput) (s : Memory.State) : Prop where
  safe : iterationSafe nrIntraStepGenProg NrIntraStepPre w
    (nrIntraLoopEnv d) d.nRounds (nrIntraInitState d) s
  outLt : (nrIntraLoopRes d s).lo ||| ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll) <
    2 ^ d.qenv.qp.sixEll
  shHiFits : Fits w ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll)
  outFits : Fits w ((nrIntraLoopRes d s).lo ||| ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll))

private theorem nrIntraLoop_safe_and_bounds {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s) : NrIntraLoopBounds w d s := by
  -- Establish initial half-word bounds from `d.sIn < 2 ^ sixEll`.
  obtain ⟨c, U, k, n_max, base, hw⟩ := hpre.env
  have g := hw.geom
  have hmask := hw.maskHalf_eq
  have hlo0 : d.sIn &&& d.qenv.qp.maskHalf < 2 ^ d.qenv.qp.threeEll :=
    hmask ▸ Nat.and_two_pow_sub_one_lt _ _
  have hhi0 : d.sIn >>> d.qenv.qp.threeEll < 2 ^ d.qenv.qp.threeEll := by
    have hsIn : d.sIn < 2 ^ cubbyExp n_max := hw.sixEll_eq ▸ hpre.sInLt
    unfold cubbyExp at hsIn
    rw [hw.threeEll_eq, Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add]
    exact hsIn.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  -- Propagate `NrIntraLoopInv` through all `d.nRounds` iterations and reassemble the output.
  have h0 : NrIntraLoopInv d s d.nRounds (nrIntraInitState d) s := ⟨Nat.zero_add _, hlo0, hhi0, rfl⟩
  have hinv := iterate_invariant_of nrIntraStepGenProg (nrIntraLoopEnv d) (NrIntraLoopInv d s)
    (fun rem st t hi => (nrIntraLoop_stepInv hpre hmask rem st t hi).2) h0
  have h33 : d.qenv.qp.threeEll + d.qenv.qp.threeEll ≤ d.qenv.qp.sixEll := by
    rw [hw.threeEll_eq, hw.sixEll_eq]
    wram_omega
  have hsh := shiftLeft_lt_two_pow_of_lt hinv.hiLt h33
  have hor := Nat.or_lt_two_pow
    (hinv.loLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hsh
  have hw6 : d.qenv.qp.sixEll < w := hw.sixEll_eq ▸ g.sixEll_lt_w
  exact ⟨iterationSafe_of_stepInv nrIntraStepGenProg NrIntraStepPre w (nrIntraLoopEnv d)
      (NrIntraLoopInv d s) (nrIntraLoop_stepInv hpre hmask) h0, hor,
    hsh.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw6),
    hor.trans (Nat.pow_lt_pow_right Nat.one_lt_two hw6)⟩

/-- Uniform width-free `Realizes .exact` certificate for `nrIntraLoopGenProg`. -/
theorem realizes_nrIntraLoopGen :
    Realizes .exact nrIntraLoopGenProg
      encNrIntraLoopInput wordWords NrIntraLoopPre (fun _ _ => 0) := by
  unfold nrIntraLoopGenProg
  realize [realizes_nrIntraLoopInnerGen]
  all_goals
    have hb := nrIntraLoop_safe_and_bounds h
    first
    | exact hb.safe
    | exact hb.shHiFits
    | exact hb.outFits

/-- `nrIntraLoopGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_nrIntraLoopGenProg (d : NrIntraLoopInput) (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraLoopGenProg d) = s := by
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind,
    clientState_iterate_eq_of nrIntraStepGenProg _ (fun _ t => clientState_nrIntraStepGenProg _ t)]
  rfl

/-- Under `NrIntraLoopPre`, the output of `nrIntraLoopGenProg` fits strictly below `2 ^ sixEll`. -/
theorem clientResult_nrIntraLoopGenProg_lt {w : ℕ} {d : NrIntraLoopInput}
    {s : Memory.State} (hpre : NrIntraLoopPre w d s) :
    (Memory.spec 0).clientResult s (nrIntraLoopGenProg d) < 2 ^ d.qenv.qp.sixEll := by
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientResult_pure]
  exact (nrIntraLoop_safe_and_bounds hpre).outLt

/-- Exact memory charge of `nrIntraLoopGenProg` under `mkQEnv`: `n * singleEvalCost c`. -/
theorem memoryCost_nrIntraLoop_mkQEnv (c U w k n_max base pfx dir sIn n : ℕ)
    (s : Memory.State) :
    memoryCost (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn, n⟩) s =
      n * singleEvalCost c := by
  let env : NrIntraEnv := ⟨mkQEnv c U w k n_max base, pfx, dir⟩
  have hstep : ∀ st t, memoryCost (nrIntraStepGenProg (env, st)) t = singleEvalCost c :=
    fun st t => memoryCost_nrIntraStepGenProg (env, st) t
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, memoryCost_bind', memoryCost_pure, Nat.add_zero]
  rw [memoryCost_iterate_eq_of nrIntraStepGenProg (singleEvalCost c) env hstep n _ s, Nat.mul_comm]

section Refinement

variable {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}

private def nrComposedPair (a' : ℕ) :
    (t : ℕ) → (Fin t → NRBlockFuncs a') →
      Equiv.Perm (Fin (2 ^ nrHalfLow a') × Fin (2 ^ nrHalfHigh a'))
  | 0, _ => Equiv.refl _
  | t + 1, blks =>
    (nrComposedPair a' t (fun i => blks i.castSucc)).trans (nrPairBlock (blks (Fin.last t)))

private theorem nrComposedEquiv_eq_permCongr (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a'),
      nrComposedEquiv a' t blks = (nrSplitEquiv a').symm.permCongr (nrComposedPair a' t blks)
  | 0, _ => by
    rw [nrComposedEquiv_zero]
    exact Equiv.ext fun x => (Equiv.symm_apply_apply (nrSplitEquiv a') x).symm
  | t + 1, blks => by
    rw [nrComposedEquiv_succ, nrComposedEquiv_eq_permCongr a' t]
    exact Equiv.ext fun x => by
      simp only [nrComposedPair, nrBlockEquiv, Equiv.trans_apply, Equiv.permCongr_def,
        Equiv.symm_symm, Equiv.apply_symm_apply]

private abbrev nrIntraBlocksForDir (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (pfx dir : ℕ) : Fin 7 → NRBlockFuncs (cubbyExp n_max) :=
  if dir = 0 then intraNRBlocks c U n_max θ pfx
  else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev

private def nrIntraExpectedStep (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (pfx dir j lo hi : ℕ) (hj : j < 21) : NrIntraState :=
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  let inHalf := if j % 3 = 1 then hi else lo
  let mVal := evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩ θ 0
    (pfx ||| (inHalf <<< sh)) (3 * Dynamic.logLogFactor n_max)
  if j % 3 = 1 then ⟨j + 1, lo ^^^ mVal, hi⟩ else ⟨j + 1, lo, hi ^^^ mVal⟩

private theorem nrIntraStep_framedTriple {pfx dir j lo hi : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hj : j < 21)
    (hin : (if j % 3 = 1 then hi else lo) < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    Memory.FramedTriple w s
      (nrIntraStepGenProg (⟨mkQEnv c U w k n_max base, pfx, dir⟩, ⟨j, lo, hi⟩))
      (singleEvalCost c) ∅ fun res t =>
        res = nrIntraExpectedStep c U n_max θ pfx dir j lo hi hj ∧ t = s := by
  have g := hw.geom
  have hinKey := (nrInBounds_of_geom g hpfx hin).packedLt.trans_le
    (Nat.pow_le_pow_right two_pos g.hm_le_a)
  have hft := evalGen_framedTriple (idx := ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩)
    (salt := 0) hw hrep hfr (by decide) hinKey
  have h640 := g.h640
  have hmask : evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩ θ 0
      (pfx ||| ((if j % 3 = 1 then hi else lo) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
      (SuccinctWhp.bCharWhp n_max) &&& (2 ^ (3 * Dynamic.logLogFactor n_max) - 1) =
      evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩ θ 0
      (pfx ||| ((if j % 3 = 1 then hi else lo) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
      (3 * Dynamic.logLogFactor n_max) :=
    evalSingleSeed_and_mask (by omega)
  unfold nrIntraStepGenProg nrIntraExpectedStep
  unfold nrIntraSeedIdx at hft hmask ⊢
  by_cases hd : dir = 0 <;> by_cases hrem : j % 3 = 1 <;>
    simp only [hd, hrem, ↓reduceIte, pure_bind, mkQEnv_hp, mkQEnv_qp,
      mkQuotientParams] at hft hmask ⊢ <;>
    refine Memory.FramedTriple.mono (c := singleEvalCost c + 0) ?_ (by omega)
      (fun _ _ h => h) <;>
    refine Memory.FramedTriple.call_eq hft subset_rfl ?_ <;>
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩ <;>
    rw [hmask]

private structure NrIntraRoundSeeds (c U n_max r : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (pfx dir : ℕ) (hr : r < 7)
    (x₀ : Fin (2 ^ nrHalfLow (cubbyExp n_max)))
    (x₁ : Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (x₂ : Fin (2 ^ nrHalfLow (cubbyExp n_max))) : Prop where
  seed0Eq :
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r), nrIntraSeedIdx_lt (by omega)⟩ θ 0
      (pfx ||| (x₀.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
      (3 * Dynamic.logLogFactor n_max) =
    ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₀ x₀).val
  seed1Eq :
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r + 1), nrIntraSeedIdx_lt (by omega)⟩ θ 0
      (pfx ||| (x₁.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
      (3 * Dynamic.logLogFactor n_max) =
    ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₁ x₁).val
  seed2Eq :
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r + 2), nrIntraSeedIdx_lt (by omega)⟩ θ 0
      (pfx ||| (x₂.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
      (3 * Dynamic.logLogFactor n_max) =
    ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₂ x₂).val

private theorem nrIntra_round_seeds_eq {r : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (pfx dir : ℕ) (hr : r < 7)
    (x₀ : Fin (2 ^ nrHalfLow (cubbyExp n_max)))
    (x₁ : Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (x₂ : Fin (2 ^ nrHalfLow (cubbyExp n_max))) :
    NrIntraRoundSeeds c U n_max r θ pfx dir hr x₀ x₁ x₂ := by
  have mkEq {a b : ℕ} {ha : a < 32} {hb : b < 32} (hab : a = b) :
      (⟨a, ha⟩ : Fin 32) = ⟨b, hb⟩ := Fin.ext hab
  by_cases hd : dir = 0
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [nrIntraBlocksForDir, nrIntraSeedIdx, hd, ↓reduceIte, intraNRBlocks] <;>
      exact congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ _) (mkEq (by omega))
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [nrIntraBlocksForDir, nrIntraSeedIdx, hd, ↓reduceIte, intraNRBlocks,
        NRBlockFuncs.rev, Fin.val_rev] <;>
      exact congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ _) (mkEq (by omega))

private theorem nrIntra_block_framedTriple {pfx dir r : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hr : r < 7)
    (p : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max))) :
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ 3
        ⟨3 * r, p.1.val, p.2.val⟩)
      (3 * singleEvalCost c) ∅ fun res t =>
        res = ⟨3 * (r + 1),
          (nrPairBlock (nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩) p).1.val,
          (nrPairBlock (nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩) p).2.val⟩ ∧
        t = s := by
  -- Set up the three Feistel sub-steps of block `r` and align their half-widths.
  have hlow : nrHalfLow (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max :=
    nrHalfLow_six_mul (Dynamic.logLogFactor n_max)
  have hhigh : nrHalfHigh (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max :=
    nrHalfHigh_six_mul (Dynamic.logLogFactor n_max)
  set blk := nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩
  set p1 := FeistelPerm.feistelRightEquiv blk.f₀ p
  set p2 := FeistelPerm.feistelPairEquiv blk.f₁ p1
  set p3 := FeistelPerm.feistelRightEquiv blk.f₂ p2
  have hp1_1 : p1.1 = p.1 := by simp [p1, FeistelPerm.feistelRightEquiv_apply]
  have hp2_2 : p2.2 = p1.2 := by
    simp [p2, FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair]
  have hp3_1 : p3.1 = p2.1 := by simp [p3, FeistelPerm.feistelRightEquiv_apply]
  -- Instantiate the three consecutive single-step framed triples.
  have hf0 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r) (lo := p.1.val) (hi := p.2.val)
    hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r) % 3 ≠ 1 by omega] using
      Nat.lt_of_lt_of_eq p.1.isLt (congrArg (2 ^ ·) hlow))
  have hf1 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r + 1) (lo := p.1.val)
    (hi := p1.2.val) hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r + 1) % 3 = 1 by omega] using
      Nat.lt_of_lt_of_eq p1.2.isLt (congrArg (2 ^ ·) hhigh))
  have hf2 := nrIntraStep_framedTriple (dir := dir) (j := 3 * r + 2) (lo := p2.1.val)
    (hi := p1.2.val) hw hrep hfr hpfx (by omega)
    (by simpa [show (3 * r + 2) % 3 ≠ 1 by omega] using
      Nat.lt_of_lt_of_eq p2.1.isLt (congrArg (2 ^ ·) hlow))
  -- Rewrite each step's expected XOR output into the corresponding Feistel half-word.
  unfold nrIntraExpectedStep at hf0 hf1 hf2
  simp only [show (3 * r) % 3 ≠ 1 by omega, show (3 * r + 1) % 3 = 1 by omega,
    show (3 * r + 2) % 3 ≠ 1 by omega, ↓reduceIte] at hf0 hf1 hf2
  have hseeds := nrIntra_round_seeds_eq θ pfx dir hr p.1 p1.2 p2.1
  have hp2_val : p.1.val ^^^ (blk.f₁ p1.2).val = p2.1.val := by
    simp [p2, FeistelPerm.feistelPairEquiv_apply, FeistelPerm.feistelPair,
      FeistelPerm.val_feistelHead, hp1_1]
  have hp3_val : p1.2.val ^^^ (blk.f₂ p2.1).val = p3.2.val := by
    simp [p3, FeistelPerm.feistelRightEquiv_apply, hp2_2]
  rw [hseeds.seed0Eq, ← FeistelPerm.val_recoverLeft blk.f₀ p.2 p.1] at hf0
  rw [hseeds.seed1Eq, hp2_val] at hf1
  rw [hseeds.seed2Eq, hp3_val] at hf2
  let env : NrIntraEnv := ⟨mkQEnv c U w k n_max base, pfx, dir⟩
  change Memory.FramedTriple w s
    (nrIntraStepGenProg (env, ⟨3 * r, p.1.val, p.2.val⟩) >>= fun st1 =>
      nrIntraStepGenProg (env, st1) >>= fun st2 =>
        nrIntraStepGenProg (env, st2) >>= fun st3 => pure st3) _ _ _
  framed_triple

private theorem nrIntra_blocks_framedTriple {pfx dir : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (p0 : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (t : ℕ) (ht : t ≤ 7) :
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ (3 * t)
        ⟨0, p0.1.val, p0.2.val⟩)
      (3 * t * singleEvalCost c) ∅ fun res t' =>
        res = ⟨3 * t,
          (nrComposedPair (cubbyExp n_max) t
            (fun i => nrIntraBlocksForDir c U n_max θ pfx dir ⟨i.val, i.isLt.trans_le ht⟩)
            p0).1.val,
          (nrComposedPair (cubbyExp n_max) t
            (fun i => nrIntraBlocksForDir c U n_max θ pfx dir ⟨i.val, i.isLt.trans_le ht⟩)
            p0).2.val⟩ ∧
        t' = s := by
  induction t with
  | zero =>
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ, iterate_add]
    have h1 := ih (Nat.le_of_succ_le ht)
    have h2 := nrIntra_block_framedTriple (dir := dir) hw hrep hfr hpfx ht
      (nrComposedPair (cubbyExp n_max) t
        (fun i => nrIntraBlocksForDir c U n_max θ pfx dir
          ⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le ht)⟩) p0)
    exact (Memory.FramedTriple.call_eq h1 subset_rfl h2).mono (by rw [Nat.add_mul]) fun _ _ h => h

/-- Read-only `Memory.FramedTriple` refinement of the 21-step `nrIntraLoopGenProg` against
`intraNREquiv` (when `dir = 0`) and `(intraNREquiv ...).symm` (when `dir ≠ 0`). -/
theorem nrIntraLoop_framedTriple {pfx dir : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (sIn : Fin (cubbySize n_max)) :
    Memory.FramedTriple w s
      (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn.val, 21⟩)
      (21 * singleEvalCost c) ∅ fun r t =>
        r = (if dir = 0 then (intraNREquiv c U n_max θ pfx sIn).val
             else ((intraNREquiv c U n_max θ pfx).symm sIn).val) ∧ t = s := by
  -- Split `sIn` into its low and high `3 * logLogFactor n_max`-bit halves.
  let sIn' : Fin (2 ^ cubbyExp n_max) := ⟨sIn.val, sIn.isLt⟩
  let p0 := nrSplitEquiv (cubbyExp n_max) sIn'
  have h7 := nrIntra_blocks_framedTriple (dir := dir) hw hrep hfr hpfx p0 7 le_rfl
  have hlow : nrHalfLow (cubbyExp n_max) = 3 * Dynamic.logLogFactor n_max :=
    nrHalfLow_six_mul (Dynamic.logLogFactor n_max)
  have hp0_1 : sIn.val &&& (mkQEnv c U w k n_max base).qp.maskHalf = p0.1.val := by
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    change sIn.val &&& (2 ^ (3 * Dynamic.logLogFactor n_max) - 1) =
      FeistelQuotient.keyLow (nrHalfLow (cubbyExp n_max)) sIn.val
    rw [FeistelQuotient.keyLow, hlow, Nat.and_two_pow_sub_one_eq_mod]
  have hp0_2 : sIn.val >>> (mkQEnv c U w k n_max base).qp.threeEll = p0.2.val := by
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    change sIn.val >>> (3 * Dynamic.logLogFactor n_max) =
      FeistelQuotient.keyQuotient (nrHalfLow (cubbyExp n_max)) sIn.val
    rw [FeistelQuotient.keyQuotient, hlow, Nat.shiftRight_eq_div_pow]
  -- Recombine the final Feistel pair and identify it with `intraNREquiv` / `intraNREquiv.symm`.
  set blks := nrIntraBlocksForDir c U n_max θ pfx dir
  set pFinal := nrComposedPair (cubbyExp n_max) 7 blks p0
  have hpure : Memory.FramedTriple w s
      (pure (pFinal.1.val ||| (pFinal.2.val <<< (mkQEnv c U w k n_max base).qp.threeEll))) 0 ∅
      fun r t => r = (if dir = 0 then (intraNREquiv c U n_max θ pfx sIn).val
        else ((intraNREquiv c U n_max θ pfx).symm sIn).val) ∧ t = s := by
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    rw [mkQEnv_qp]
    dsimp only [mkQuotientParams]
    rw [← hlow, Nat.or_shiftLeft_eq_add_mul pFinal.1.isLt]
    have hcomp_fin : (nrSplitEquiv (cubbyExp n_max)).symm pFinal =
        nrComposedEquiv (cubbyExp n_max) 7 blks sIn' := by
      rw [nrComposedEquiv_eq_permCongr, Equiv.permCongr_apply, Equiv.symm_symm]
    have hcomp : pFinal.1.val + 2 ^ nrHalfLow (cubbyExp n_max) * pFinal.2.val =
        (nrComposedEquiv (cubbyExp n_max) 7 blks sIn).val :=
      (congrArg Fin.val hcomp_fin).trans
        (congrArg (fun x => (nrComposedEquiv (cubbyExp n_max) 7 blks x).val) (Fin.ext rfl))
    rw [hcomp]
    by_cases hdir : dir = 0
    · simp only [hdir, ↓reduceIte, blks, nrIntraBlocksForDir]
      rfl
    · simp only [hdir, ↓reduceIte, blks, nrIntraBlocksForDir, ← nrComposedEquiv_symm]
      rfl
  unfold nrIntraLoopGenProg nrIntraLoopInnerGenProg
  simp only [pure_bind, hp0_1, hp0_2]
  exact (Memory.FramedTriple.call_eq h7 subset_rfl hpure).mono (by omega) fun _ _ h => h

end Refinement

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
