/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Conditional concrete `(t, ε)` one-time security steps for Lamport signatures

This module lifts the slot-guessing reduction of
`CslibFrontier.Crypto.Computational.OneWayToSignature` (`succProbability_eufOneTimeGame_lamport_le`)
from one-time forging of Lamport's basic scheme `lamportScheme f hf` ([BonehShoup2023],
Section 14.1, pp. 584–585) to inverting `f` on a declared domain `valid` (`inversionGameOn`,
Section 8.11.1, Definition 8.6) into `Game.SuccWithin`, without modifying existing source files or
introducing new hardness assumption predicates.

These are **conditional reduction steps**: the reduction `lamportInverter f hf adversary` invokes
`OracleComp.interpret` against `oneTimeSigningOracle`, whose halting time bound is left explicit as
a hypothesis (`ht` or `hred`) rather than compiled from an oracle-time witness for `adversary`. To
cover the actual game inputs, `auxLen n` must bound `(f x).length` for every `n`-bit word `x`, and
`pkLen n` must bound `keys.1.length` across `(lamportScheme f hf).keyGen n`
(`length_pk_lamportKeyGen_le` bounds it by `2 * n * (2 * B + 1)`). Because pointwise transition-only
`Game.WithinTimeUpTo` budgets admit per-parameter lookup machines breaking `inversionGameOn` with
probability `1` at `3 * n + auxLen n + 3` transitions without code-size accounting (#5285), no
asymptotic `OneTimeEUFCMA` theorem is claimed from pointwise `Game.WithinTimeUpTo` premises.

Only the basic Lamport scheme of Section 14.1 is treated: [BonehShoup2023], Theorem 14.2 uses
PRF-based key generation and a containment-free encoding, and the encodings of
`CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree` and
`CslibFrontier.Crypto.Computational.OneTimeSignature.ContainmentFree` have no signature scheme or
security experiment in the library to lift.

## Main results

* `Cslib.Crypto.length_pk_lamportKeyGen_le`: public-key length bound across `lamportKeyGen f n`.
* `Cslib.Crypto.succProbability_eufOneTimeGame_lamport_le_of_reduction_le`: step helper giving the
  per-forger bound `dyadicSize (2 * n) * ε n t` from a `Game.WithinTimeUpTo` hypothesis on
  `lamportInverter f hf adversary`.
* `Cslib.Crypto.succWithin_eufOneTimeGame_lamport_of_reduction_within`: step helper via
  `Game.SuccWithin.of_reduction` transferring `(Game.WithinTimeUpTo encBits auxLen, ε)`-one-wayness
  to `(Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen)` one-time forgers, conditional
  on an explicit reduction-time transfer `hred`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.11.1
  (Definition 8.6, p. 336) and Section 14.1 (pp. 584–585).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Every public key emitted by `lamportKeyGen f n` has bit length at most `2 * n * (2 * B + 1)`
whenever every `n`-bit word maps under `f` to a word of length at most `B`. -/
theorem length_pk_lamportKeyGen_le (f : List Bool → List Bool) {n B : ℕ}
    (hfLen : ∀ x : List Bool, x.length = n → (f x).length ≤ B)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (lamportKeyGen f n)).support) :
    keys.1.length ≤ 2 * n * (2 * B + 1) := by
  simp only [lamportKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨skWords, hskWords, rfl⟩ := hkeys
  obtain ⟨hskLen, hskMem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hskWords
  rw [Turing.MultiTapeTM.length_encList]
  have hsum : ∀ l : List (List Bool),
      (∀ x ∈ l, x.length = n) →
      ((l.map f).map fun w => 2 * (encBits w).length + 1).sum ≤ l.length * (2 * B + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : (f x).length ≤ B := hfLen x (hl x List.mem_cons_self)
      have hxs := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, encBits_apply] at hxs ⊢
      nlinarith
  have hbound := hsum skWords fun x hx => by
    have hmem := hskMem x hx
    rw [BitString.eval_sampleList] at hmem
    exact BitString.length_of_mem_support_uniformList hmem
  simpa [hskLen] using hbound

/-- Step helper: per-forger conditional concrete bound for `lamportScheme f hf` ([BonehShoup2023],
Section 14.1, basic Lamport scheme). Assumes `f` is concretely
`(Game.WithinTimeUpTo encBits auxLen, ε)`-one-way on `valid` (with `auxLen n` bounding
`(f x).length` across `n`-bit inputs `x` and `valid n` covering all `n`-bit words), and directly
takes the step budget `ht` on the constructed reduction `lamportInverter f hf adversary` rather than
deriving it from a certificate on `adversary`. -/
theorem succProbability_eufOneTimeGame_lamport_le_of_reduction_le
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    {n t : ℕ} (hauxLen : ∀ x : List Bool, x.length = n → (f x).length ≤ auxLen n)
    (adversary : Forger)
    (ht : Game.WithinTimeUpTo encBits auxLen n t (lamportInverter f hf adversary)) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) * ε n t := by
  let _ := hauxLen
  exact (succProbability_eufOneTimeGame_lamport_le hf (hvalid n) adversary).trans
    (mul_le_mul_of_nonneg_left (hOW n t _ ht) zero_le)

/-- Step helper: conditional `Game.SuccWithin` reduction transfer for `lamportScheme f hf`
([BonehShoup2023], Section 14.1) via `Game.SuccWithin.of_reduction`. Transfers
`(Game.WithinTimeUpTo encBits auxLen, ε)`-one-wayness on `valid` (with `auxLen` covering `f` on
`n`-bit words and `pkLen` covering public keys emitted by `(lamportScheme f hf).keyGen`) to
`(Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen)` one-time forgers, conditional on the
explicit reduction-time transfer `hred`. -/
theorem succWithin_eufOneTimeGame_lamport_of_reduction_within
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {auxLen pkLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (hauxLen : ∀ n (x : List Bool), x.length = n → (f x).length ≤ auxLen n)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval ((lamportScheme f hf).keyGen n)).support →
      keys.1.length ≤ pkLen n)
    (redTime : ℕ → ℕ → ℕ)
    (hred : ∀ n t (A : Forger),
      Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen n t A →
      Game.WithinTimeUpTo encBits auxLen n (redTime n t) (lamportInverter f hf A)) :
    Game.SuccWithin
      (fun A n => ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n))
      (Game.WithinOracleTimeUpTo (encProd encBits encBits) pkLen)
      (fun n t => (dyadicSize (2 * n) : ℝ≥0) * ε n (redTime n t)) := by
  let _ := hauxLen
  let _ := hpkLen
  refine (hOW.of_reduction (lamportInverter f hf) redTime
    (fun n _ => (dyadicSize (2 * n) : ℝ≥0)) (fun _ _ => 0) hred
    fun n _ adversary _ => ?_).mono fun _ _ => by simp
  simpa only [add_zero] using succProbability_eufOneTimeGame_lamport_le hf (hvalid n) adversary

end Cslib.Crypto
