/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleDamgard
public import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Concrete collision resistance of Merkle–Damgård hashing

This module states conditional concrete `(t, ε)` collision-resistance transfers from a compression
function `h` to both raw Merkle–Damgård hashing `Cslib.Crypto.merkleDamgard h` (for key lengths
`n ≥ 2`) and length-strengthened Merkle–Damgård `Cslib.Crypto.lengthStrengthenedMD h` (whenever the
adversary step bound keeps padded block counts within `(t + n / 2) / n + 1 < 2 ^ (n / 2)`), with an
explicit polynomial Turing-machine reduction overhead `Φ(n, t)` depending only on `h`.

Note on resource model: `Cslib.Crypto.Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)`
covers actual key lengths (`k.length = n ≤ n` in `collisionGame`), contains no reduction witness,
and charges actual halting transitions `T n m ≤ t` on a per-parameter `MultiTapePTM` without
bounding finite-control size `(k, |State|)`. Accordingly, these theorems are conditional concrete
transfers rather than asymptotic `CollisionResistant` recoveries from `SuccWithin`; asymptotic
collision resistance via uniform `IsPPTOn` is established separately in
`CslibFrontier.Crypto.Computational.MerkleDamgard` and
`CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened`.

## Main definitions

* `Cslib.Crypto.mdCollisionAdversary`: collision-extractor wrapper for `merkleDamgard h`.
* `Cslib.Crypto.lengthStrengthenedExtract`: pure compression-collision extractor for
  `lengthStrengthenedMD h` independent of adversary runtime.
* `Cslib.Crypto.lengthStrengthenedCollisionAdversary`: collision-extractor wrapper for
  `lengthStrengthenedMD h`.

## Main results

* `Cslib.Crypto.exists_merkleDamgard_cr_concrete`: conditional concrete `(t, ε)` transfer from `h`
  to `merkleDamgard h` (`2 ≤ n`) with polynomial reduction time overhead `Φ`.
* `Cslib.Crypto.exists_lengthStrengthenedMD_cr_concrete`: conditional concrete `(t, ε)` transfer
  from `h` to `lengthStrengthenedMD h` under `(t + n / 2) / n + 1 < 2 ^ (n / 2)`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Theorem 8.3.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

section CaptureHelpers

private theorem eval_seq_prependOutput_pair {α β σ : Type}
    {input : α ↪ List Bool} {frame : σ ↪ List Bool} {middle : β ↪ List Bool}
    {k₀ k₁ : ℕ} {State₀ State₁ : Type} [Finite State₀] [Finite State₁]
    (prepare : MultiTapeTM k₀ Bool State₀) (machine : MultiTapePTM k₁ Bool State₁)
    (keep : α → σ) (prog : α → ProbComp β) {tp tm_p s_p : α → ℕ}
    (hprepare : ∀ a, prepare.ComputesTidilyInTimeAndSpace (input a)
      (delimit (frame (keep a))) (tp a) (s_p a))
    (hmachine : ∀ a, PMF.map middle (prog a).eval = (machine.runClosed (tm_p a) (input a)).eval ∧
      ∀ final ∈ (machine.runClosedConfigFrom (tm_p a)
          (machine.initialConfig (input a))).eval.support,
        final.tapes.state = none) :
    ComputesInTimeOn input (encProd frame middle) (fun a => tp a + tm_p a)
      (fun a => (fun b => (keep a, b)) <$> prog a) := by
  let k := max k₀ k₁
  let e₀ : Fin k₀ ↪ Fin k := Fin.castLEEmb (le_max_left k₀ k₁)
  let e₁ : Fin k₁ ↪ Fin k := Fin.castLEEmb (le_max_right k₀ k₁)
  let machine' : MultiTapePTM k Bool State₁ := machine.extendTapes e₁
  refine ⟨k, _, inferInstance, (ofDeterministic (prepare.extendTapes e₀)).seq machine', fun a => ?_⟩
  have hprepRun : (prepare.extendTapes e₀).runFrom
      ((prepare.extendTapes e₀).initCfg (input a)) (tp a) =
      wordsCfg (input a) none (fun _ => []) (delimit (frame (keep a))) :=
    ((hprepare a).extendTapes e₀).runFrom_initCfg_eq
  have hhalt : ∀ final ∈ (machine'.runClosedConfigFrom (tm_p a)
      (machine'.initialConfig (input a))).eval.support,
      final.tapes.state = none := by
    intro final hfinal
    let coinChoose : {α : Type} → ReaderT Bool Id α → ProbComp α :=
      fun ch => ch <$> ProbComp.uniform Bool
    have hch : ∀ {α β : Type} (f : α → β) (ch : ReaderT Bool Id α),
        coinChoose (f <$> ch) = f <$> coinChoose ch := fun f ch => by
      simp [coinChoose, Functor.map_map]; rfl
    change final ∈ (ProbComp.eval (MultiTapeMachine.runConfigFrom machine' coinChoose Empty.elim
      (tm_p a) (machine'.initialConfig (input a)))).support at hfinal
    rw [MultiTapeMachine.initialConfig_extendTapes,
      MultiTapeMachine.runConfigFrom_embed machine e₁ coinChoose hch Empty.elim,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hfinal
    obtain ⟨orig, horig, rfl⟩ := hfinal
    exact (hmachine a).2 orig horig
  refine ⟨?_, seq_prependOutput_halted (prepare.extendTapes e₀) machine'
    (input a) (delimit (frame (keep a))) (tp a) (tm_p a) hprepRun hhalt⟩
  have hext : (machine'.runClosed (tm_p a) (input a)).eval =
      (machine.runClosed (tm_p a) (input a)).eval := by
    let coinChoose : {α : Type} → ReaderT Bool Id α → ProbComp α :=
      fun ch => ch <$> ProbComp.uniform Bool
    change ProbComp.eval (MultiTapeMachine.run machine' coinChoose Empty.elim
      (tm_p a) (input a)) = _
    rw [MultiTapeMachine.run_extendTapes machine e₁ coinChoose (fun f ch => by
      simp [coinChoose, Functor.map_map]; rfl)]
    rfl
  rw [eval_seq_prependOutput (prepare.extendTapes e₀) machine' (input a)
    (delimit (frame (keep a))) (tp a) (tm_p a) hprepRun hhalt, hext, ← (hmachine a).1]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encProd_apply]

private theorem exists_polyOverhead_map_with {α β γ σ : Type}
    {input : α ↪ List Bool} {frame : σ ↪ List Bool}
    {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {keep : α → σ} {post : σ × β → γ}
    (hkeep : ComputableInPolyTime (fun a => delimit (frame (keep a))) input encBits)
    (hpost : ComputableInPolyTime post (encProd frame middle) output) :
    ∃ c₀ d₀ c₁ d₁ : ℕ, ∀ (tp : α → ℕ) (prog : α → ProbComp β),
      ComputesInTimeOn input middle tp prog →
      ComputesInTimeOn input output
        (fun a => 2 * (c₀ * ((input a).length + 1) ^ d₀ + tp a) +
          c₁ * (c₀ * ((input a).length + 1) ^ d₀ + tp a + 1) ^ d₁ + 4)
        (fun a => (fun b => post (keep a, b)) <$> prog a) := by
  obtain ⟨tk, sk, htk, hsk, hkC⟩ := hkeep.exists_bounds
  obtain ⟨ck, dk, htk_le⟩ := polynomiallyBounded_iff_le.mp htk
  obtain ⟨ck_s, dk_s, hsk_le⟩ := polynomiallyBounded_iff_le.mp hsk
  obtain ⟨c_tidy, k₀, State₀, _, prepare, hprepare⟩ :=
    hkC.exists_computableTidilyInTimeAndSpace
  obtain ⟨tp_f, sp_f, htp_f, hsp_f, hf_C⟩ := hpost.exists_bounds
  obtain ⟨c_f, d_f, htp_le⟩ := polynomiallyBounded_iff_le.mp htp_f
  let c₀ := 2 * ck + 3 * ck_s + c_tidy
  let d₀ := max dk dk_s
  refine ⟨c₀, d₀, c_f, d_f, fun tp prog hprog => ?_⟩
  obtain ⟨k₁, State₁, _, machine, hmachine⟩ := hprog
  have hpair := eval_seq_prependOutput_pair prepare machine keep prog
    (fun a => by simpa [encBits_apply] using hprepare a) hmachine
  have hpair_mono : ComputesInTimeOn input (encProd frame middle)
      (fun a => c₀ * ((input a).length + 1) ^ d₀ + tp a)
      (fun a => (fun b => (keep a, b)) <$> prog a) := by
    refine hpair.mono fun a => ?_
    have h1 := htk_le (input a).length
    have h2 := hsk_le (input a).length
    have hp1 : ((input a).length + 1) ^ dk ≤ ((input a).length + 1) ^ d₀ :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : ((input a).length + 1) ^ dk_s ≤ ((input a).length + 1) ^ d₀ :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc 2 * tk (input a).length + 3 * sk (input a).length + c_tidy + tp a
        ≤ 2 * (ck * ((input a).length + 1) ^ d₀) + 3 * (ck_s * ((input a).length + 1) ^ d₀) +
          c_tidy * ((input a).length + 1) ^ d₀ + tp a := by
            have hpow : 1 ≤ ((input a).length + 1) ^ d₀ := Nat.one_le_pow _ _ (by omega)
            nlinarith
      _ = c₀ * ((input a).length + 1) ^ d₀ + tp a := by simp only [c₀]; ring
  obtain ⟨kp, Statep, hfp, tmp, htmp⟩ := hf_C
  have hpost_mono : ComputableInTimeAndSpaceOfLength post (encProd frame middle) output
      (fun L => c_f * (L + 1) ^ d_f) sp_f :=
    ⟨kp, Statep, hfp, tmp, fun b => ⟨(htmp b).1, (htmp b).2.1.mono (htp_le _), (htmp b).2.2⟩⟩
  refine (hpair_mono.map_ofLength hpost_mono fun a b hab =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).congr fun a => ?_
  simp only [Functor.map_map]

end CaptureHelpers

section Overhead

private theorem length_encInput_le {n m : ℕ} {k : List Bool} (hk : k.length = m) :
    (encProd encUnary encBits (n, k)).length ≤ 2 * n + 2 + m := by
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply, hk]
  omega

private theorem withinTimeUpTo_extract
    (extract : List Bool → List Bool → List Bool → List Bool × List Bool)
    (hextract : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      extract p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits))
      (encProd encBits encBits)) :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (n t : ℕ) (adversary : CollisionFinder),
        Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary →
        Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n (Φ n t)
          (fun m k => do let pair ← adversary m k; pure (extract k pair.1 pair.2))) := by
  have hkeep : ComputableInPolyTime (fun p : ℕ × List Bool => delimit (encBits p.2))
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨c₀, d₀, c₁, d₁, hcomp⟩ := exists_polyOverhead_map_with hkeep hextract
  let Φ : ℕ → ℕ → ℕ := fun n t =>
    2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
      c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
  refine ⟨c₀, d₀, c₁, d₁, ?_, ?_, ?_⟩
  · intro n t₁ t₂ ht
    dsimp only [Φ]
    have hpow : (c₀ * (3 * n + 3) ^ d₀ + t₁ + 1) ^ d₁ ≤
        (c₀ * (3 * n + 3) ^ d₀ + t₂ + 1) ^ d₁ :=
      Nat.pow_le_pow_left (by omega) _
    gcongr
  · intro T hT
    dsimp only [Φ]
    have hlin : PolynomiallyBounded (fun n => 3 * n + 3) :=
      ((PolynomiallyBounded.const 3).mul .id).add (.const 3)
    have hinner : PolynomiallyBounded (fun n => c₀ * (3 * n + 3) ^ d₀ + T n) :=
      ((PolynomiallyBounded.const c₀).mul (hlin.pow d₀)).add hT
    exact (((PolynomiallyBounded.const 2).mul hinner).add
      ((PolynomiallyBounded.const c₁).mul ((hinner.add (.const 1)).pow d₁))).add (.const 4)
  · intro n t adversary ⟨T, hT_le, hcomp_T⟩
    let T' : ℕ → ℕ → ℕ := fun n' m' =>
      2 * (c₀ * (2 * n' + 2 + m' + 1) ^ d₀ + T n' m') +
        c₁ * (c₀ * (2 * n' + 2 + m' + 1) ^ d₀ + T n' m' + 1) ^ d₁ + 4
    refine ⟨T', fun m hm => ?_, ?_⟩
    · dsimp only [Φ, T']
      dsimp only at hm
      have hT := hT_le m hm
      have hb1 : (2 * n + 2 + m + 1) ^ d₀ ≤ (3 * n + 3) ^ d₀ :=
        Nat.pow_le_pow_left (by omega) _
      have hb2 : c₀ * (2 * n + 2 + m + 1) ^ d₀ + T n m ≤ c₀ * (3 * n + 3) ^ d₀ + t := by
        gcongr
      have hb3 : (c₀ * (2 * n + 2 + m + 1) ^ d₀ + T n m + 1) ^ d₁ ≤
          (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ :=
        Nat.pow_le_pow_left (by omega) _
      gcongr
    · refine ((hcomp (fun p => T p.1 p.2.length) (fun p => adversary p.1 p.2) hcomp_T).congr
        fun ⟨n', k'⟩ => by simp [bind_pure_comp]).mono fun ⟨n', k'⟩ => ?_
      dsimp only [T']
      have hlen := length_encInput_le (n := n') (m := k'.length) rfl
      have hb1 : ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ ≤
          (2 * n' + 2 + k'.length + 1) ^ d₀ :=
        Nat.pow_le_pow_left (by omega) _
      have hb2 : c₀ * ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ + T n' k'.length ≤
          c₀ * (2 * n' + 2 + k'.length + 1) ^ d₀ + T n' k'.length := by gcongr
      have hb3 : (c₀ * ((encProd encUnary encBits (n', k')).length + 1) ^ d₀ +
          T n' k'.length + 1) ^ d₁ ≤
          (c₀ * (2 * n' + 2 + k'.length + 1) ^ d₀ + T n' k'.length + 1) ^ d₁ :=
        Nat.pow_le_pow_left (by omega) _
      gcongr

end Overhead

section MerkleDamgardConcrete

/-- Collision-extractor wrapper for `merkleDamgard h`: runs `adversary m k` and extracts a
compression-function collision using `extractMerkleDamgardCollision h k`. -/
def mdCollisionAdversary (h : List Bool → List Bool → List Bool)
    (adversary : CollisionFinder) : CollisionFinder := fun m k => do
  let pair ← adversary m k
  pure (extractMerkleDamgardCollision h k pair.1 pair.2)

/-- **Concrete `(t, ε)` collision resistance of raw Merkle–Damgård hashing** (for `n ≥ 2`).
From any concrete `Game.SuccWithin` security bound `ε` on `h` against
`Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)`, there exists an explicit polynomial
reduction-time overhead `Φ : ℕ → ℕ → ℕ` (depending only on `h`, monotone in `t`, and preserving
polynomial time bounds) such that `merkleDamgard h` satisfies `Game.SuccWithin` with error
`if 2 ≤ n then ε n (Φ n t) else 1`, and for `2 ≤ n` every adversary running in `t` steps on keys of
length at most `n` succeeds with probability at most `ε n (Φ n t)`. -/
theorem exists_merkleDamgard_cr_concrete {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin (fun adv n => (collisionGame h validCompressionInput adv n).eval)
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε) :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      Game.SuccWithin (fun adv n => (collisionGame (merkleDamgard h) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t => if 2 ≤ n then ε n (Φ n t) else 1) ∧
      (∀ n t adversary, 2 ≤ n →
        Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary →
        Game.succProbability
          (collisionGame (merkleDamgard h) (fun _ _ => true) adversary n).eval ≤ ε n (Φ n t)) := by
  have hext : ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) =>
        extractMerkleDamgardCollision h p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) :=
    computableInPolyTime_extractMerkleDamgardCollision hh hlen
  obtain ⟨c₀, d₀, c₁, d₁, hmono, hpoly, hwithin⟩ :=
    withinTimeUpTo_extract (extractMerkleDamgardCollision h) hext
  let Φ : ℕ → ℕ → ℕ := fun n t =>
    2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
      c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
  have hpoint : ∀ n t adversary, 2 ≤ n →
      Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary →
      Game.succProbability
        (collisionGame (merkleDamgard h) (fun _ _ => true) adversary n).eval ≤ ε n (Φ n t) := by
    intro n t adversary hn hadv
    have hle := succProbability_collisionGame_le_of_extract
      (H₁ := merkleDamgard h) (valid₁ := fun _ _ => true)
      (H₂ := h) (valid₂ := validCompressionInput)
      (fun _ => extractMerkleDamgardCollision h) adversary n fun k hk m₁ m₂ hcol => by
        simp only [isCollision, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
          Bool.true_and] at hcol
        rw [← hk]
        exact isCollision_extractMerkleDamgardCollision (hlen k) (hk ▸ hn) hcol.1 hcol.2
    exact hle.trans (hCR n (Φ n t) (mdCollisionAdversary h adversary) (hwithin n t adversary hadv))
  refine ⟨Φ, hmono, hpoly, fun n t adversary hadv => ?_, hpoint⟩
  by_cases hn : 2 ≤ n
  · simpa [hn] using hpoint n t adversary hn hadv
  · simp only [hn, ↓reduceIte]
    exact Game.succProbability_le_one _

end MerkleDamgardConcrete

section LengthStrengthenedConcrete

/-- Pure compression-collision extractor for `lengthStrengthenedMD h` independent of adversary
runtime: checks `m₁ ≠ m₂ ∧ lengthStrengthenedMD h k m₁ = lengthStrengthenedMD h k m₂` and applies
`extractChainCollision` to `mdLengthBlocks k.length m₁` and `mdLengthBlocks k.length m₂`. -/
def lengthStrengthenedExtract (h : List Bool → List Bool → List Bool)
    (k m₁ m₂ : List Bool) : List Bool × List Bool :=
  if m₁ ≠ m₂ ∧ lengthStrengthenedMD h k m₁ = lengthStrengthenedMD h k m₂ then
    extractChainCollision h k (List.replicate k.length false)
      (mdLengthBlocks k.length m₁) (mdLengthBlocks k.length m₂)
  else ([], [])

/-- Collision-extractor wrapper for `lengthStrengthenedMD h`. -/
def lengthStrengthenedCollisionAdversary (h : List Bool → List Bool → List Bool)
    (adversary : CollisionFinder) : CollisionFinder := fun m k => do
  let pair ← adversary m k
  pure (lengthStrengthenedExtract h k pair.1 pair.2)

private theorem computableInPolyTime_lengthStrengthenedExtract
    {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length) :
    ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      lengthStrengthenedExtract h p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) := by
  have hMD := computableInPolyTime_lengthStrengthenedMD hh hlen
  have hExt := computableInPolyTime_extractChainCollision hh hlen
  have hcond : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      decide (p.2.1 ≠ p.2.2 ∧ lengthStrengthenedMD h p.1 p.2.1 = lengthStrengthenedMD h p.1 p.2.2))
      (encProd encBits (encProd encBits encBits)) encBool := by
    have hk : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.1)
        (encProd encBits (encProd encBits encBits)) encBits := ComputableInPolyTime.fst _ _
    have hm1 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.1)
        (encProd encBits (encProd encBits encBits)) encBits :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hm2 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.2)
        (encProd encBits (encProd encBits encBits)) encBits :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have h1 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        !(decide (p.2.1 = p.2.2)))
        (encProd encBits (encProd encBits encBits)) encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        lengthStrengthenedMD h p.1 p.2.1)
        (encProd encBits (encProd encBits encBits)) encBits := hMD.comp (hk.prod hm1)
    have h3 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        lengthStrengthenedMD h p.1 p.2.2)
        (encProd encBits (encProd encBits encBits)) encBits := hMD.comp (hk.prod hm2)
    have h4 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
        decide (lengthStrengthenedMD h p.1 p.2.1 = lengthStrengthenedMD h p.1 p.2.2))
        (encProd encBits (encProd encBits encBits)) encBool := by fun_prop
    simpa [bne_iff_ne, Bool.decide_and, Bool.cond_eq_ite] using
      h1.ite h4 (ComputableInPolyTime.const false)
  have hkl : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.1.length)
      (encProd encBits (encProd encBits encBits)) encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.fst _ _)
  have hblocks1 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      mdLengthBlocks p.1.length p.2.1)
      (encProd encBits (encProd encBits encBits)) (encList encBits) :=
    computableInPolyTime_mdLengthBlocks.comp
      (hkl.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hblocks2 : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      mdLengthBlocks p.1.length p.2.2)
      (encProd encBits (encProd encBits encBits)) (encList encBits) :=
    computableInPolyTime_mdLengthBlocks.comp
      (hkl.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hbranch : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) =>
      extractChainCollision h p.1 (List.replicate p.1.length false)
        (mdLengthBlocks p.1.length p.2.1) (mdLengthBlocks p.1.length p.2.2))
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) :=
    hExt.comp ((ComputableInPolyTime.fst _ _).prod
      (((ComputableInPolyTime.bitsReplicate false).comp hkl).prod (hblocks1.prod hblocks2)))
  unfold lengthStrengthenedExtract
  simpa only [decide_eq_true_eq] using hcond.ite hbranch (ComputableInPolyTime.const ([], []))

private theorem length_fst_snd_le_encProd {a b : List Bool} {t : ℕ}
    (h : (encProd encBits encBits (a, b)).length ≤ t) : a.length ≤ t ∧ b.length ≤ t := by
  simp only [length_encProd, encBits_apply] at h
  omega

private theorem mdLengthBlockCount_le_of_length_le {n m_len t : ℕ} (hle : m_len ≤ t) :
    (m_len + n / 2) / n + 1 ≤ (t + n / 2) / n + 1 :=
  Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

private theorem succProbability_collisionGame_lengthStrengthenedMD_le_bound
    {h : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {n t : ℕ} {adversary : CollisionFinder}
    (ht : Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary)
    (hblock : (t + n / 2) / n + 1 < 2 ^ (n / 2)) :
    Game.succProbability
        (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n).eval ≤
      Game.succProbability
        (collisionGame h validCompressionInput
          (lengthStrengthenedCollisionAdversary h adversary) n).eval := by
  obtain ⟨T, hT_le, hcomp_T⟩ := ht
  let valid_t : ℕ → List Bool → Bool := fun _ m => decide (m.length ≤ t)
  have heq : (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n).eval =
      (collisionGame (lengthStrengthenedMD h) valid_t adversary n).eval := by
    simp only [collisionGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk_len : k.length = n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
    simp only [ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pair hpair => ?_
    have hlen_pair := length_fst_snd_le_encProd
      ((hcomp_T.on.length_le (n, k) hpair).trans (hT_le k.length (hk_len ▸ le_rfl)))
    simp only [isCollision, valid_t, hlen_pair.1, hlen_pair.2, decide_true, Bool.true_and]
  rw [heq]
  refine succProbability_collisionGame_le_of_extract (fun _ => lengthStrengthenedExtract h)
    adversary n fun k hk m₁ m₂ hcol => ?_
  simp only [isCollision, valid_t, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
    at hcol
  rcases hcol with ⟨⟨⟨hm1, hm2⟩, hmne⟩, hmd⟩
  have hb1 : mdLengthBlockCount k.length m₁ < 2 ^ (k.length / 2) :=
    lt_of_le_of_lt (mdLengthBlockCount_le_of_length_le hm1) (hk ▸ hblock)
  have hb2 : mdLengthBlockCount k.length m₂ < 2 ^ (k.length / 2) :=
    lt_of_le_of_lt (mdLengthBlockCount_le_of_length_le hm2) (hk ▸ hblock)
  have hns1 : ¬ mdLengthBlocks k.length m₁ <:+ mdLengthBlocks k.length m₂ :=
    fun hs => hmne ((mdLengthBlocks_suffix_iff hb2).mp hs)
  have hns2 : ¬ mdLengthBlocks k.length m₂ <:+ mdLengthBlocks k.length m₁ :=
    fun hs => hmne ((mdLengthBlocks_suffix_iff hb1).mp hs).symm
  simp only [lengthStrengthenedExtract, hmne, hmd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  rw [← hk]
  exact isCollision_extractChainCollision_of_not_suffix (hlen k) (List.length_replicate)
    (fun _ hx => length_of_mem_mdLengthBlocks hx)
    (fun _ hx => length_of_mem_mdLengthBlocks hx)
    hmd hns1 hns2

/-- **Concrete `(t, ε)` collision resistance of length-strengthened Merkle–Damgård hashing**
([BonehShoup2023], Theorem 8.3). For any concrete compression-function security bound `ε` against
`Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)`, there exists an explicit polynomial
reduction-time overhead `Φ : ℕ → ℕ → ℕ` (depending only on `h`) such that every `t`-step adversary
against `lengthStrengthenedMD h` on unrestricted messages succeeds with probability at most
`ε n (Φ n t)` whenever `(t + n / 2) / n + 1 < 2 ^ (n / 2)` (and `≤ 1` otherwise). -/
theorem exists_lengthStrengthenedMD_cr_concrete {h : List Bool → List Bool → List Bool}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, x.length = 2 * k.length → (h k x).length = k.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin (fun adv n => (collisionGame h validCompressionInput adv n).eval)
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε) :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      Game.SuccWithin (fun adv n =>
          (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t => if (t + n / 2) / n + 1 < 2 ^ (n / 2) then ε n (Φ n t) else 1) ∧
      (∀ n t adversary, (t + n / 2) / n + 1 < 2 ^ (n / 2) →
        Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary →
        Game.succProbability
          (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n).eval ≤
          ε n (Φ n t)) := by
  obtain ⟨c₀, d₀, c₁, d₁, hmono, hpoly, hwithin⟩ := withinTimeUpTo_extract
    (lengthStrengthenedExtract h) (computableInPolyTime_lengthStrengthenedExtract hh hlen)
  let Φ : ℕ → ℕ → ℕ := fun n t =>
    2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
      c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
  have hpoint : ∀ n t adversary, (t + n / 2) / n + 1 < 2 ^ (n / 2) →
      Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) n t adversary →
      Game.succProbability
        (collisionGame (lengthStrengthenedMD h) (fun _ _ => true) adversary n).eval ≤
        ε n (Φ n t) := fun n t adversary hblock hadv =>
    (succProbability_collisionGame_lengthStrengthenedMD_le_bound hlen hadv hblock).trans
      (hCR n (Φ n t) (lengthStrengthenedCollisionAdversary h adversary)
        (hwithin n t adversary hadv))
  refine ⟨Φ, hmono, hpoly, fun n t adversary hadv => ?_, hpoint⟩
  by_cases hblock : (t + n / 2) / n + 1 < 2 ^ (n / 2)
  · simpa [hblock] using hpoint n t adversary hblock hadv
  · simp only [hblock, ↓reduceIte]
    exact Game.succProbability_le_one _

end LengthStrengthenedConcrete

end Cslib.Crypto
