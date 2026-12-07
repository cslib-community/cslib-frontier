/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Asymptotic t-SDH and KZG Evaluation-Binding Security

This module formalizes the asymptotic `t`-Strong Diffie–Hellman (`TSDH`) assumption and
single-point evaluation-binding security (`EvalBindingSecure`) for word-level KZG polynomial
commitments ([KateZaveruchaGoldberg2010]) over any `P : Cslib.Crypto.PairingGroupFamily`:

* **`PairingGroupFamily.TSDH`**: asymptotic `t`-SDH assumption parameterized by a group setup law
  `setup : ℕ → PMF P.G₀.Desc` and degree schedule `deg : ℕ → ℕ`. Given `[τ ^ i]₀, [τ ^ i]₁` for
  `0 ≤ i ≤ deg n`, a uniform strict PPT adversary outputs `(z, w)` with `e(w, [τ]₁ - z • g₁) = g_T`,
  equivalent under `c = -z` to the Boneh–Boyen (EUROCRYPT 2004 / J. Cryptology 2008) /
  [KateZaveruchaGoldberg2010] §2.1 formulation `(c, (τ + c)⁻¹ • g₀)`.
* **`PairingGroupFamily.EvalBindingSecure`**: asymptotic evaluation-binding security for any SRS
  distribution `srsSetup : ℕ → PMF (KZGInstance P)`, requiring negligible probability of outputting
  a commitment `comm`, point `z`, and two verifying openings `(y₁, π₁), (y₂, π₂)` with `y₁ ≠ y₂`.
* **`PairingGroupFamily.evalBindingToTSDH` & `evalBindingSecure_of_tSDH`**: explicit certified PPT
  reduction via `extractTrapdoor_of_equivocation` and statistical closeness of `kzgSampleInstance`
  to uniform `τ : ZMod q` within `1 / 2 ^ n`.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010], Sections 2.1 and 3.2 (Theorem 1).
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Probability Protocols.KZG Turing.MultiTapeTM
open scoped ENNReal NNReal

section TSDH

/-- Public input passed to an asymptotic `t`-SDH or KZG evaluation-binding adversary: unary
security parameter `n`, group parameters `d`, unary degree bound `deg n`, and the SRS. -/
structure TSDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Public pairing-group parameters. -/
  groupParameters : P.G₀.Desc
  /-- Supported maximum degree passed in unary. -/
  degree : ℕ
  /-- Degree-`degree` structured reference string. -/
  srs : KZGSRS P groupParameters degree

/-- Framed encoding of `TSDHInput P`. -/
enc_structure encTSDHInput (P : PairingGroupFamily) : TSDHInput P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  degree : encUnary,
  srs : (encKZGSRS P groupParameters degree) using (encKZGSRS P groupParameters degree).injective

/-- Typed output of a `t`-SDH adversary: a shift scalar `point` and group element `witness`. -/
@[ext] structure TSDHOutput (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Scalar shift `z : ZMod q` targeting `(τ - z)⁻¹ • g₀`. -/
  point : ZMod (P.G₀.order d)
  /-- Witness group element in `P.G₀`. -/
  witness : P.G₀.Carrier d

/-- Raw bit-string representation of `TSDHOutput`: binary scalar followed by encoded `G₀` element.
-/
@[ext] structure TSDHOutputWord where
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Encoded group element in `P.G₀`. -/
  witness : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `TSDHOutputWord`. -/
enc_structure encTSDHOutputWord : TSDHOutputWord where
  point : encNat,
  witness : encBits

/-- Encode a typed `TSDHOutput` into `TSDHOutputWord`. -/
@[expose] def TSDHOutput.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (out : TSDHOutput P d) : TSDHOutputWord where
  point := out.point.val
  witness := P.G₀.encode d out.witness

/-- An asymptotic `t`-SDH adversary over `P`. -/
abbrev TSDHAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (TSDHOutput P d)

/-- Uniform strict-PPT efficiency predicate for `TSDHAdversary`. -/
@[expose] def TSDHAdversary.IsPPT {P : PairingGroupFamily} (adversary : P.TSDHAdversary) : Prop :=
  IsPPTOn (P.encTSDHInput) encTSDHOutputWord fun x =>
    TSDHOutput.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Asymptotic `t`-SDH experiment for group setup `setup` and degree schedule `deg`: draws `d`,
samples uniform trapdoor `τ`, gives `KZGSRS.setup P d (deg n) τ`, and accepts when
`e(out.witness, [τ]₁ - out.point • g₁) = g_T`. -/
@[expose] noncomputable def tsdhGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (adversary : P.TSDHAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let τ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let srs := KZGSRS.setup P d (deg n) τ
  let out ← ProbComp.eval (adversary n d (deg n) srs)
  return decide (P.pair d out.witness (srs.g1Tau - out.point • P.G₁.generator d) = P.GT.generator d)

/-- The asymptotic `t`-Strong Diffie–Hellman assumption (`t`-SDH) over a pairing group family
`P` for setup law `setup` and degree schedule `deg`: novel to this library, formalizing the
polynomial-degree trapdoor inversion hardness assumption used by [KateZaveruchaGoldberg2010]
(Sections 2.1 and 3.2; cf. Boneh–Boyen, EUROCRYPT 2004 / J. Cryptology 2008) in shifted form
`e(w, [τ]₁ - z • g₁) = g_T` (matching `(τ + c)⁻¹ • g₀` under `c = -z`). Every uniform strict PPT
adversary succeeds with negligible probability. This is a hypothesis, not a theorem. -/
@[expose] def TSDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) : Prop :=
  ∀ adversary : P.TSDHAdversary, adversary.IsPPT →
    Negligible fun n => (P.tsdhGame setup deg adversary n).succProbability

end TSDH

section EvalBinding

/-- Typed output of a KZG single-point evaluation-binding adversary: commitment, evaluation point,
and two candidate openings `(value₁, proof₁)` and `(value₂, proof₂)`. -/
@[ext] structure EvalEquivocation (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- Target KZG commitment in `P.G₀`. -/
  commitment : P.G₀.Carrier d
  /-- Evaluation point in `ZMod (P.G₀.order d)`. -/
  point : ZMod (P.G₀.order d)
  /-- First claimed evaluation value. -/
  value₁ : ZMod (P.G₀.order d)
  /-- First evaluation proof in `P.G₀`. -/
  proof₁ : P.G₀.Carrier d
  /-- Second claimed evaluation value. -/
  value₂ : ZMod (P.G₀.order d)
  /-- Second evaluation proof in `P.G₀`. -/
  proof₂ : P.G₀.Carrier d

/-- Raw bit-string representation of `EvalEquivocation`. -/
@[ext] structure EvalEquivocationWord where
  /-- Encoded commitment in `P.G₀`. -/
  commitment : List Bool
  /-- Binary natural representative of `point`. -/
  point : ℕ
  /-- Binary natural representative of `value₁`. -/
  value₁ : ℕ
  /-- Encoded first proof in `P.G₀`. -/
  proof₁ : List Bool
  /-- Binary natural representative of `value₂`. -/
  value₂ : ℕ
  /-- Encoded second proof in `P.G₀`. -/
  proof₂ : List Bool
  deriving DecidableEq

/-- Framed bit-string encoding of `EvalEquivocationWord`. -/
enc_structure encEvalEquivocationWord : EvalEquivocationWord where
  commitment : encBits,
  point : encNat,
  value₁ : encNat,
  proof₁ : encBits,
  value₂ : encNat,
  proof₂ : encBits

/-- Encode a typed `EvalEquivocation` into `EvalEquivocationWord`. -/
@[expose] def EvalEquivocation.encode {P : PairingGroupFamily} (d : P.G₀.Desc)
    (e : EvalEquivocation P d) : EvalEquivocationWord where
  commitment := P.G₀.encode d e.commitment
  point := e.point.val
  value₁ := e.value₁.val
  proof₁ := P.G₀.encode d e.proof₁
  value₂ := e.value₂.val
  proof₂ := P.G₀.encode d e.proof₂

/-- An evaluation-binding adversary against KZG over `P`. -/
abbrev EvalBindingAdversary (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → (deg : ℕ) → KZGSRS P d deg → ProbComp (EvalEquivocation P d)

/-- Uniform strict-PPT efficiency predicate for `EvalBindingAdversary`. -/
@[expose] def EvalBindingAdversary.IsPPT {P : PairingGroupFamily}
    (adversary : P.EvalBindingAdversary) : Prop :=
  IsPPTOn P.encTSDHInput encEvalEquivocationWord fun x =>
    EvalEquivocation.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.degree x.srs

/-- Honest PPT KZG SRS generator: draws group parameters from `setup n` and samples a degree-`deg n`
SRS using `kzgSampleInstance P n d (deg n)`. -/
@[expose] noncomputable def kzgHonestSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  ProbComp.eval (P.kzgSampleInstance n d (deg n))

/-- Ideal typed-SRS setup distribution used in security proofs: draws group parameters from
`setup n` and samples a uniform trapdoor `τ : ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def kzgIdealSetup (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (deg : ℕ → ℕ) (n : ℕ) : PMF (KZGInstance P) := do
  let d ← setup n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
    ⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩

/-- Asymptotic single-point evaluation-binding game for an SRS distribution `srsSetup`: draws a
`KZGInstance`, runs the adversary on `(n, inst.desc, inst.degree, inst.srs)`, and accepts when two
distinct values `e.value₁ ≠ e.value₂` both verify against the same commitment and point. -/
@[expose] noncomputable def evalBindingGame (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) (adversary : P.EvalBindingAdversary) (n : ℕ) : Game := do
  let inst ← srsSetup n
  let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
  return decide (e.value₁ ≠ e.value₂ ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
    kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)

/-- Asymptotic single-point evaluation-binding security for KZG polynomial commitments over `P`
under SRS setup distribution `srsSetup`: novel to this library, requiring that every uniform strict
PPT adversary produces a valid evaluation equivocation with negligible probability. This is a
security definition (hypothesis/target property), not a theorem. -/
@[expose] def EvalBindingSecure (P : PairingGroupFamily)
    (srsSetup : ℕ → PMF (KZGInstance P)) : Prop :=
  ∀ adversary : P.EvalBindingAdversary, adversary.IsPPT →
    Negligible fun n => (P.evalBindingGame srsSetup adversary n).succProbability

end EvalBinding

section Reduction

/-- Explicit `t`-SDH reduction built from any single-point evaluation-binding adversary `A`: runs
`A` to obtain `(comm, z, y₁, π₁, y₂, π₂)` and outputs `(z, kzgExtractTrapdoor y₁ π₁ y₂ π₂)`. -/
@[expose] def evalBindingToTSDH (P : PairingGroupFamily) (adversary : P.EvalBindingAdversary) :
    P.TSDHAdversary :=
  fun n d deg srs => do
    let e ← adversary n d deg srs
    return ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩

private def evalEquivocationWordExtract (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : EvalEquivocationWord) : TSDHOutputWord :=
  let q := P.G₀.order d
  let diff := (w.value₂ + q - w.value₁ % q) % q
  let invDiff := if diff % q = 0 then 0 else BinaryGcd.modInv diff q
  let negProof₂ := P.G₀.smul (d, q - 1, w.proof₂)
  let diffProof := P.G₀.add (d, w.proof₁, negProof₂)
  ⟨w.point, P.G₀.smul (d, invDiff, diffProof)⟩

private theorem evalEquivocationWordExtract_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (e : EvalEquivocation P d) :
    evalEquivocationWordExtract P d (EvalEquivocation.encode d e) =
      TSDHOutput.encode d ⟨e.point, kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂⟩ := by
  have hprime : Nat.Prime (P.G₀.order d) := P.G₀.prime_order d
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨hprime⟩
  have hq : 0 < P.G₀.order d := hprime.pos
  have hlt1 : e.value₁.val % P.G₀.order d ≤ e.value₂.val + P.G₀.order d :=
    (Nat.mod_lt _ hq).le.trans (Nat.le_add_left _ _)
  let diff := (e.value₂.val + P.G₀.order d - e.value₁.val % P.G₀.order d) % P.G₀.order d
  have hdiff : (diff : ZMod (P.G₀.order d)) = e.value₂ - e.value₁ := by
    dsimp only [diff]
    rw [ZMod.natCast_mod, Nat.cast_sub hlt1, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hinv :
      ((if diff % P.G₀.order d = 0 then 0 else BinaryGcd.modInv diff (P.G₀.order d) : ℕ) :
        ZMod (P.G₀.order d)) = (e.value₂ - e.value₁)⁻¹ := by
    rw [← hdiff]
    by_cases hx : diff % P.G₀.order d = 0
    · have hzx : (diff : ZMod (P.G₀.order d)) = 0 :=
        (ZMod.natCast_eq_zero_iff diff (P.G₀.order d)).mpr (Nat.dvd_of_mod_eq_zero hx)
      simp [hx, hzx]
    · have hcop : Nat.Coprime diff (P.G₀.order d) := (hprime.coprime_iff_not_dvd.mpr fun hdvd =>
        hx (Nat.mod_eq_zero_of_dvd hdvd)).symm
      simp only [hx, ↓reduceIte, BinaryGcd.modInv_eq_zmod_inv_val hq hcop, ZMod.natCast_zmod_val]
  have hneg1 : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
    rw [Nat.cast_sub hq, ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold evalEquivocationWordExtract
  dsimp only [EvalEquivocation.encode, TSDHOutput.encode, kzgExtractTrapdoor]
  rw [P.G₀.smul_encode, hneg1, neg_one_smul, P.G₀.add_encode, ← sub_eq_add_neg, P.G₀.smul_encode,
    hinv]

private theorem computableInPolyTime_evalEquivocationWordExtract (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.TSDHInput × EvalEquivocationWord =>
        evalEquivocationWordExtract P p.1.groupParameters p.2)
      (encProd P.encTSDHInput encEvalEquivocationWord) encTSDHOutputWord := by
  unfold evalEquivocationWordExtract
  let Q := encProd P.encTSDHInput encEvalEquivocationWord
  have hd : ComputableInPolyTime
      (fun p : P.TSDHInput × EvalEquivocationWord => p.1.groupParameters) Q P.G₀.encDesc :=
    encTSDHInput_groupParameters_polyTime P (by fun_prop)
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hv₁ : ComputableInPolyTime (fun p : P.TSDHInput × EvalEquivocationWord => p.2.value₁)
      Q encNat := by fun_prop
  have hv₂ : ComputableInPolyTime (fun p : P.TSDHInput × EvalEquivocationWord => p.2.value₂)
      Q encNat := by fun_prop
  have hdiff := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hv₂ hq)
      (ComputableInPolyTime.binary_mod' hv₁ hq)) hq
  have hinv := ComputableInPolyTime.ite_decide
    (.decide_eq' (ComputableInPolyTime.binary_mod' hdiff hq) (.const 0)) (.const 0)
    (ComputableInPolyTime.binary_modInv' hdiff hq)
  have hp₁ : ComputableInPolyTime (fun p : P.TSDHInput × EvalEquivocationWord => p.2.proof₁)
      Q encBits := by fun_prop
  have hp₂ : ComputableInPolyTime (fun p : P.TSDHInput × EvalEquivocationWord => p.2.proof₂)
      Q encBits := by fun_prop
  have hneg₂ := P.G₀.computableInPolyTime_smul.comp
    (hd.prod ((ComputableInPolyTime.binary_sub' hq (.const 1)).prod hp₂))
  have hsub := P.G₀.computableInPolyTime_add.comp (hd.prod (hp₁.prod hneg₂))
  have hw := P.G₀.computableInPolyTime_smul.comp (hd.prod (hinv.prod hsub))
  have hpt : ComputableInPolyTime (fun p : P.TSDHInput × EvalEquivocationWord => p.2.point)
      Q encNat := by fun_prop
  exact (encTSDHOutputWord_mk_polyTime hpt hw).of_enc_eq fun _ => rfl

/-- Converting an evaluation-binding adversary to a `t`-SDH adversary via `evalBindingToTSDH`
preserves uniform strict PPT. -/
theorem isPPT_evalBindingToTSDH (P : PairingGroupFamily) {adversary : P.EvalBindingAdversary}
    (hA : adversary.IsPPT) : (P.evalBindingToTSDH adversary).IsPPT := by
  have heq :
      (fun x : P.TSDHInput => TSDHOutput.encode x.groupParameters <$>
        P.evalBindingToTSDH adversary x.secParam x.groupParameters x.degree x.srs) =
      fun x : P.TSDHInput => evalEquivocationWordExtract P x.groupParameters <$>
        (EvalEquivocation.encode x.groupParameters <$>
          adversary x.secParam x.groupParameters x.degree x.srs) := by
    funext x
    simp only [evalBindingToTSDH, Functor.map_map, evalEquivocationWordExtract_encode,
      bind_pure_comp]
  rw [TSDHAdversary.IsPPT, heq]
  exact hA.map_with (computableInPolyTime_evalEquivocationWordExtract P)

theorem evalBindingGame_honest_ideal_advantage_le (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) ≤ (1 / 2 ^ n : ℝ≥0) := by
  let test : KZGInstance P → Game := fun inst => do
    let e ← ProbComp.eval (adversary n inst.desc inst.degree inst.srs)
    return decide (e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle inst.srs e.commitment e.point e.value₂ e.proof₂ = true)
  have hhon : P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n =
      (setup n).bind fun d => (ProbComp.eval (P.kzgSampleInstance n d (deg n))).bind test := by
    simp only [evalBindingGame, kzgHonestSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  have hideal : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      (setup n).bind fun d => ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ =>
        (⟨d, deg n, KZGSRS.setup P d (deg n) τ⟩ : KZGInstance P)).bind test := by
    simp only [evalBindingGame, kzgIdealSetup, test, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind]
  rw [hhon, hideal]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [Game.advantage_comm]
  exact Game.advantage_bind_le_of_closeTo (P.closeTo_kzgSampleInstance n d (deg n)) test

theorem succProbability_evalBindingGame_ideal_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability := by
  let μ : PMF (Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) :=
    (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun τ => ⟨d, τ⟩
  let run : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → PMF (P.EvalEquivocation x.1) :=
    fun x => ProbComp.eval (adversary n x.1 (deg n) (KZGSRS.setup P x.1 (deg n) x.2))
  let p : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e => e.value₁ ≠ e.value₂ ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₁ e.proof₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P x.1 (deg n) x.2)
        e.commitment e.point e.value₂ e.proof₂ = true
  let q : (x : Σ d : P.G₀.Desc, ZMod (P.G₀.order d)) → P.EvalEquivocation x.1 → Prop :=
    fun x e =>
      P.pair x.1 (kzgExtractTrapdoor e.value₁ e.proof₁ e.value₂ e.proof₂)
        ((KZGSRS.setup P x.1 (deg n) x.2).g1Tau - e.point • P.G₁.generator x.1) =
        P.GT.generator x.1
  have h1 : P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n =
      μ.bind fun x => (run x).map fun e => @decide (p x e) (Classical.propDecidable _) := by
    simp only [evalBindingGame, kzgIdealSetup, μ, run, p, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp only [← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl))))
  have h2 : P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n =
      μ.bind fun x => (run x).map fun e => @decide (q x e) (Classical.propDecidable _) := by
    simp only [tsdhGame, evalBindingToTSDH, μ, run, q, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, PMF.pure_bind]
    simp only [← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (decide_eq_decide.mpr Iff.rfl))))
  rw [h1, h2]
  refine Game.succProbability_bind_le_of_imp μ run p q fun ⟨d, τ⟩ _ e _ h => ?_
  exact (extractTrapdoor_of_equivocation (P := P) (desc := d) (d := deg n) τ e.commitment e.point
    e.value₁ e.proof₁ e.value₂ e.proof₂ h.1 h.2.1 h.2.2).2.2

theorem succProbability_evalBindingGame_le_tsdhGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (deg : ℕ → ℕ) (adversary : P.EvalBindingAdversary) (n : ℕ) :
    (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.tsdhGame setup deg (P.evalBindingToTSDH adversary) n).succProbability +
        (1 / 2 ^ n : ℝ≥0) := by
  have hadv := P.evalBindingGame_honest_ideal_advantage_le setup deg adversary n
  have hdist : (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n).succProbability ≤
      (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n).succProbability +
        Game.advantage (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
          (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) := by
    simpa only [Game.advantage_pure_false, add_comm] using
      Game.advantage_triangle
        (P.evalBindingGame (P.kzgHonestSetup setup deg) adversary n)
        (P.evalBindingGame (P.kzgIdealSetup setup deg) adversary n) (PMF.pure false)
  exact hdist.trans (add_le_add (P.succProbability_evalBindingGame_ideal_le_tsdhGame setup deg
    adversary n) hadv)

/-- Asymptotic evaluation-binding security step for word-level KZG polynomial commitments under
`TSDH` ([KateZaveruchaGoldberg2010], Theorem 1, Section 3.2): for any group setup `setup` and
degree schedule `deg`, `P.TSDH setup deg` implies
`P.EvalBindingSecure (P.kzgHonestSetup setup deg)`.
-/
theorem evalBindingSecure_of_tSDH {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {deg : ℕ → ℕ} (hTSDH : P.TSDH setup deg) :
    P.EvalBindingSecure (P.kzgHonestSetup setup deg) := by
  intro adversary hA
  have htsdhNeg := hTSDH (P.evalBindingToTSDH adversary) (P.isPPT_evalBindingToTSDH hA)
  negligible using fun n => P.succProbability_evalBindingGame_le_tsdhGame setup deg adversary n

end Reduction

end Cslib.Crypto.PairingGroupFamily
