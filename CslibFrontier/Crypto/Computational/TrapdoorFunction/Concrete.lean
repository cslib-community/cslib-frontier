/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete security for trapdoor functions and RSA anonymous key exchange

Packages the one-wayness and anonymous key-exchange equivalence from
`CslibFrontier/Crypto/Computational/TrapdoorFunction.lean` and
`CslibFrontier/Crypto/Computational/TrapdoorFunction/RSA.lean` into zero-loss concrete
`Game.SuccWithin` transfers, establishes a uniform domain-size upper bound against image-oblivious
guessers, instantiates the RSA equivalence (`rsaTrapdoor`, `rsaKeyExchange`), and certifies
concrete uniform strict-PPT inversion refutations for identity and `e = 1` trapdoors.

## Main definitions

* `Cslib.Crypto.TrapdoorFunction.encBitStringFixed`: fixed-width bitstring encoding `BitString pk ↪
  List Bool`.
* `Cslib.Crypto.TrapdoorFunction.idTrapdoorFamily`: explicit identity trapdoor function family on
  `BitString pk` at key parameter `pk = n`.
* `Cslib.Crypto.TrapdoorFunction.idInverter`: identity inverter returning the challenge word
  unchanged (`IsPPT`).
* `Cslib.Crypto.rsaIdentityInverter`: uniform strict-PPT identity RSA inverter returning the
  challenge residue modulo `N`.

## Main results

* `Cslib.Crypto.TrapdoorFunction.anonKESecureWithin_of_oneWayWithin`,
  `Cslib.Crypto.TrapdoorFunction.oneWayWithin_of_anonKESecureWithin`,
  `Cslib.Crypto.TrapdoorFunction.anonKESecureWithin_iff_oneWayWithin`,
  `Cslib.Crypto.TrapdoorFunction.anonKESecureWithin_ppt_iff_oneWayWithin_ppt`: zero-loss concrete
  `Game.SuccWithin` equivalence between `(T n).owGame` and `(keyExchange T).anonKEGame`.
* `Cslib.Crypto.TrapdoorFunction.succProbability_owGame_blind_le`,
  `Cslib.Crypto.TrapdoorFunction.succProbability_anonKEGame_blind_le`: any `y`-oblivious guesser
  has success probability at most `(q : ℝ≥0)⁻¹` whenever supported domain sizes are at least `q`.
* `Cslib.Crypto.TrapdoorFunction.not_owGame_succWithin_of_rightInverse`,
  `Cslib.Crypto.TrapdoorFunction.not_anonKEGame_succWithin_of_rightInverse`: refutations over
  arbitrary `{Within}` predicates admitting an exact right-inverse inverter below `1`.
* `Cslib.Crypto.TrapdoorFunction.not_owGame_succWithin_idTrapdoorFamily`,
  `Cslib.Crypto.TrapdoorFunction.not_anonKEGame_succWithin_idTrapdoorFamily`: certified PPT
  refutations for `idTrapdoorFamily`.
* `Cslib.Crypto.rsaKeyExchange_anonKE_succWithin_iff_rsaOneWay`,
  `Cslib.Crypto.rsaKeyExchange_anonKESecure_iff_rsaOneWay_concrete`: concrete `Game.SuccWithin`
  equivalence for `rsaKeyExchange gen` and `rsaInversionGame gen`.
* `Cslib.Crypto.not_rsaInversionGame_succWithin_of_e_eq_one`,
  `Cslib.Crypto.not_rsaKeyExchange_succWithin_of_e_eq_one`: certified PPT refutations whenever all
  supported RSA keys at `n` have public exponent `e = 1`.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TrapdoorFunction

/-! ### Mutual inverses and concrete `SuccWithin` equivalence -/

/-- `keGuesserToInverter` and `inverterToKEGuesser` are right inverses definitionally. -/
theorem keGuesserToInverter_inverterToKEGuesser {PK : Type} {X Y : PK → Type}
    (inverter : Inverter PK X Y) :
    keGuesserToInverter (inverterToKEGuesser inverter) = inverter :=
  rfl

/-- `inverterToKEGuesser` and `keGuesserToInverter` are left inverses. -/
theorem inverterToKEGuesser_keGuesserToInverter {PK : Type} {X Y : PK → Type}
    (adversary : KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey)) :
    inverterToKEGuesser (keGuesserToInverter adversary) = adversary := by
  funext n t
  rfl

/-- Zero-loss concrete forward transfer: `Game.SuccWithin` one-wayness of `T` implies
`Game.SuccWithin` anonymous key-guessing security of `keyExchange T` along any resource-budget map
preserving `keGuesserToInverter`. -/
theorem anonKESecureWithin_of_oneWayWithin {PK SK ResourceKE ResourceInv : Type}
    {X Y : PK → Type} [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    {WithinKE : ℕ → ResourceKE →
      KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey) → Prop}
    {WithinInv : ℕ → ResourceInv → Inverter PK X Y → Prop}
    {ε : ℕ → ResourceInv → ℝ≥0} (mapRes : ℕ → ResourceKE → ResourceInv)
    (hWithin : ∀ n r adversary, WithinKE n r adversary →
      WithinInv n (mapRes n r) (keGuesserToInverter adversary))
    (hOW : Game.SuccWithin (fun inverter n => (T n).owGame (inverter n)) WithinInv ε) :
    Game.SuccWithin (fun adversary n => (keyExchange T).anonKEGame adversary n) WithinKE
      (fun n r => ε n (mapRes n r)) := by
  intro n r adversary hw
  dsimp only
  rw [(hcorr n).anonKEGame_keyExchange adversary]
  exact hOW n (mapRes n r) (keGuesserToInverter adversary) (hWithin n r adversary hw)

/-- Zero-loss concrete converse transfer: `Game.SuccWithin` anonymous key-guessing security of
`keyExchange T` implies `Game.SuccWithin` one-wayness of `T` along any resource-budget map
preserving `inverterToKEGuesser`. -/
theorem oneWayWithin_of_anonKESecureWithin {PK SK ResourceKE ResourceInv : Type}
    {X Y : PK → Type} [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    {WithinKE : ℕ → ResourceKE →
      KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey) → Prop}
    {WithinInv : ℕ → ResourceInv → Inverter PK X Y → Prop}
    {ε : ℕ → ResourceKE → ℝ≥0} (mapRes : ℕ → ResourceInv → ResourceKE)
    (hWithin : ∀ n r inverter, WithinInv n r inverter →
      WithinKE n (mapRes n r) (inverterToKEGuesser inverter))
    (hKE : Game.SuccWithin (fun adversary n => (keyExchange T).anonKEGame adversary n)
      WithinKE ε) :
    Game.SuccWithin (fun inverter n => (T n).owGame (inverter n)) WithinInv
      (fun n r => ε n (mapRes n r)) := by
  intro n r inverter hw
  have hgame : (T n).owGame (inverter n) =
      (keyExchange T).anonKEGame (inverterToKEGuesser inverter) n :=
    ((hcorr n).anonKEGame_keyExchange (inverterToKEGuesser inverter)).symm
  dsimp only
  rw [hgame]
  exact hKE n (mapRes n r) (inverterToKEGuesser inverter) (hWithin n r inverter hw)

/-- Zero-loss concrete `Game.SuccWithin` equivalence between anonymous key exchange on
`keyExchange T` and one-wayness of `T` whenever resource admissibility matches under
`keGuesserToInverter` / `inverterToKEGuesser`. -/
theorem anonKESecureWithin_iff_oneWayWithin {PK SK Resource : Type}
    {X Y : PK → Type} [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    (WithinKE : ℕ → Resource →
      KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey) → Prop)
    (WithinInv : ℕ → Resource → Inverter PK X Y → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hKEInv : ∀ n r adversary, WithinKE n r adversary →
      WithinInv n r (keGuesserToInverter adversary))
    (hInvKE : ∀ n r inverter, WithinInv n r inverter →
      WithinKE n r (inverterToKEGuesser inverter)) :
    Game.SuccWithin (fun adversary n => (keyExchange T).anonKEGame adversary n) WithinKE ε ↔
      Game.SuccWithin (fun inverter n => (T n).owGame (inverter n)) WithinInv ε :=
  ⟨fun hKE => oneWayWithin_of_anonKESecureWithin hcorr (fun _ r => r) hInvKE hKE,
   fun hOW => anonKESecureWithin_of_oneWayWithin hcorr (fun _ r => r) hKEInv hOW⟩

/-- Concrete uniform strict-PPT specialization of `anonKESecureWithin_iff_oneWayWithin`. -/
theorem anonKESecureWithin_ppt_iff_oneWayWithin_ppt {PK SK Resource : Type}
    {X Y : PK → Type} [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} (hcorr : ∀ n, (T n).Correct)
    (encPK : PK ↪ List Bool) (encX : (pk : PK) → X pk ↪ List Bool)
    (encY : (pk : PK) → Y pk ↪ List Bool) (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (fun adversary n => (keyExchange T).anonKEGame adversary n)
      (fun _ _ (adversary : KeyExchange.KeyGuesser (Transcript PK Y) fun t => X t.publicKey) =>
        adversary.IsPPT (encTranscript encPK encY) (fun t => encX t.publicKey))
      ε ↔
      Game.SuccWithin (fun inverter n => (T n).owGame (inverter n))
        (fun _ _ (inverter : Inverter PK X Y) => inverter.IsPPT encPK encX encY) ε :=
  anonKESecureWithin_iff_oneWayWithin hcorr _ _ ε
    (fun _ _ _ h => isPPT_keGuesserToInverter h)
    (fun _ _ _ h => isPPT_inverterToKEGuesser h)

/-! ### Blind guessing bound and right-inverse refutations -/

/-- Any ciphertext-oblivious guesser `fun pk _ => guess pk` (ignoring `y = F(pk, x)`) wins `owGame`
with probability at most `(q : ℝ≥0)⁻¹` whenever every supported key has domain size at least
`q > 0`. -/
theorem succProbability_owGame_blind_le {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : TrapdoorFunction PK SK X Y) (guess : (pk : PK) → ProbComp (X pk)) {q : ℕ}
    (hqpos : 0 < q) (hcard : ∀ sk ∈ T.keyGen.support, q ≤ Fintype.card (X (T.publicKey sk))) :
    Game.succProbability (T.owGame fun pk _ => guess pk) ≤ (q : ℝ≥0)⁻¹ := by
  have hle : (T.owGame fun pk _ => guess pk) true ≤ ((q : ℝ≥0)⁻¹ : ℝ≥0∞) := by
    simp only [owGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.bind_apply_le_on_support _ fun sk hsk => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun x' _ => ?_
    have hc : q ≤ Fintype.card (X (T.publicKey sk)) := hcard sk hsk
    have hq_ne : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
    have hcard_pos : 0 < Fintype.card (X (T.publicKey sk)) := lt_of_lt_of_le hqpos hc
    have : Nonempty (X (T.publicKey sk)) := Fintype.card_pos_iff.mp hcard_pos
    calc
      ((PMF.uniformOfFintype (X (T.publicKey sk))).bind
          (fun x => PMF.pure (decide (x' = x)))) true
          = (PMF.uniformOfFintype (X (T.publicKey sk))) x' := by
            rw [PMF.bind_apply]
            refine (tsum_eq_single x' fun y hy => ?_).trans (by simp)
            simp [hy.symm]
      _ = (Fintype.card (X (T.publicKey sk)) : ℝ≥0∞)⁻¹ := by
            rw [PMF.uniformOfFintype_apply]
      _ ≤ (q : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hc)
  have hne : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hqpos.ne')
  simpa only [Game.succProbability, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono hne hle

/-- Blind-guessing upper bound transferred through `Correct.anonKEGame_keyExchange`: any
ciphertext-oblivious key guesser `fun t => guess t.publicKey` wins `anonKEGame` on `keyExchange T`
with probability at most `(q : ℝ≥0)⁻¹`. -/
theorem succProbability_anonKEGame_blind_le {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} {n : ℕ} (hcorr : (T n).Correct)
    (guess : (pk : PK) → ProbComp (X pk)) {q : ℕ} (hqpos : 0 < q)
    (hcard : ∀ sk ∈ (T n).keyGen.support, q ≤ Fintype.card (X ((T n).publicKey sk))) :
    Game.succProbability
        ((keyExchange T).anonKEGame (fun _ t => guess t.publicKey) n) ≤ (q : ℝ≥0)⁻¹ := by
  rw [hcorr.anonKEGame_keyExchange]
  exact succProbability_owGame_blind_le (T n) guess hqpos hcard

private theorem not_succWithin_of_succProbability_eq_one {Adversary Resource : Type}
    {game : Adversary → ℕ → Game} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} {adversary : Adversary}
    (hW : Within n r adversary) (hsucc : Game.succProbability (game adversary n) = 1)
    (hε : ε n r < 1) : ¬ Game.SuccWithin game Within ε := by
  intro hsec
  have hle := hsec n r adversary hW
  rw [hsucc] at hle
  exact absurd hle (not_le_of_gt hε)

/-- Exact inversion probability `1` in `owGame` for a deterministic right inverse `inv` of
`(T n).eval` on every supported key. -/
theorem succProbability_owGame_of_rightInverse_eq_one {PK SK : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    (T : TrapdoorFunction PK SK X Y) (inv : (pk : PK) → Y pk → X pk)
    (hinv : ∀ sk ∈ T.keyGen.support, ∀ x, inv (T.publicKey sk) (T.eval (T.publicKey sk) x) = x) :
    Game.succProbability (T.owGame fun pk y => pure (inv pk y)) = 1 := by
  have heq : T.owGame (fun pk y => pure (inv pk y)) = PMF.pure true := by
    simp only [owGame, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk hsk => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    simp [hinv sk hsk x]
  simp [Game.succProbability, heq]

/-- Any concrete `owGame` adversary class `Within` admitting a deterministic right-inverse inverter
at `(n, r)` cannot achieve `Game.SuccWithin` below `1`. -/
theorem not_owGame_succWithin_of_rightInverse {PK SK Resource : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} {Within : ℕ → Resource → Inverter PK X Y → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource} (inv : ℕ → (pk : PK) → Y pk → X pk)
    (hinv : ∀ sk ∈ (T n).keyGen.support,
      ∀ x, inv n ((T n).publicKey sk) ((T n).eval ((T n).publicKey sk) x) = x)
    (hW : Within n r fun k pk y => pure (inv k pk y)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun inverter k => (T k).owGame (inverter k)) Within ε :=
  not_succWithin_of_succProbability_eq_one hW
    (succProbability_owGame_of_rightInverse_eq_one (T n) (inv n) hinv) hε

/-- Any concrete `anonKEGame` adversary class `WithinKE` admitting the key-guessing wrapper around a
deterministic right-inverse inverter at `(n, r)` cannot achieve `Game.SuccWithin` below `1`. -/
theorem not_anonKEGame_succWithin_of_rightInverse {PK SK Resource : Type} {X Y : PK → Type}
    [∀ pk, Fintype (X pk)] [∀ pk, DecidableEq (X pk)]
    {T : ℕ → TrapdoorFunction PK SK X Y} {n : ℕ} (hcorr : (T n).Correct)
    {WithinKE : ℕ → Resource →
      KeyExchange.KeyGuesser (Transcript PK Y) (fun t => X t.publicKey) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {r : Resource} (inv : ℕ → (pk : PK) → Y pk → X pk)
    (hinv : ∀ sk ∈ (T n).keyGen.support,
      ∀ x, inv n ((T n).publicKey sk) ((T n).eval ((T n).publicKey sk) x) = x)
    (hW : WithinKE n r (inverterToKEGuesser fun k pk y => pure (inv k pk y))) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => (keyExchange T).anonKEGame adversary k) WithinKE ε := by
  refine not_succWithin_of_succProbability_eq_one hW ?_ hε
  rw [hcorr.anonKEGame_keyExchange]
  exact succProbability_owGame_of_rightInverse_eq_one (T n) (inv n) hinv

/-! ### Explicit PPT identity trapdoor family -/

/-- Fixed-width bitstring encoding `BitString pk ↪ List Bool` via `List.ofFn`. -/
def encBitStringFixed (pk : ℕ) : BitString pk ↪ List Bool :=
  ⟨List.ofFn, List.ofFn_injective⟩

/-- Trivial identity trapdoor function family on `n`-bit strings (`PK = SK = ℕ`,
`X n = BitString n`, `eval _ = id`). -/
noncomputable def idTrapdoorFamily (n : ℕ) :
    TrapdoorFunction ℕ ℕ BitString BitString where
  keyGen := PMF.pure n
  publicKey := id
  eval _ x := x
  invert _ y := y
  domain_nonempty _ := ⟨fun _ => false⟩

/-- `idTrapdoorFamily n` satisfies inversion correctness for every `n`. -/
theorem idTrapdoorFamily_correct (n : ℕ) : (idTrapdoorFamily n).Correct :=
  fun _ _ _ => rfl

/-- Certified identity inverter for `idTrapdoorFamily` returning the challenge word unchanged. -/
noncomputable def idInverter : Inverter ℕ BitString BitString :=
  fun _ _ y => pure y

/-- `idInverter` is uniformly strict PPT under
`(encUnary, encBitStringFixed, encBitStringFixed)`. -/
theorem isPPT_idInverter :
    idInverter.IsPPT encUnary encBitStringFixed encBitStringFixed := by
  have henc_out : ComputableInPolyTime
      (fun p : ℕ × Transcript ℕ BitString => encBitStringFixed p.2.publicKey p.2.ciphertext)
      (encProd encUnary (encTranscript encUnary encBitStringFixed)) encBits :=
    encTranscript_ciphertext_polyTime encUnary encBitStringFixed
      (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × Transcript ℕ BitString => p.2)
        (encProd encUnary (encTranscript encUnary encBitStringFixed))
        (encTranscript encUnary encBitStringFixed))
  simpa [Inverter.IsPPT, idInverter] using henc_out.isPPTOn

/-- The anonymous key-exchange wrapper around `idInverter` is uniformly strict PPT. -/
theorem isPPT_inverterToKEGuesser_idInverter :
    (inverterToKEGuesser idInverter).IsPPT (encTranscript encUnary encBitStringFixed)
      (fun t => encBitStringFixed t.publicKey) :=
  isPPT_inverterToKEGuesser isPPT_idInverter

/-- `idInverter` breaks `(idTrapdoorFamily n).owGame` with exact probability `1`. -/
theorem succProbability_owGame_idTrapdoorFamily_eq_one (n : ℕ) :
    Game.succProbability ((idTrapdoorFamily n).owGame (idInverter n)) = 1 :=
  succProbability_owGame_of_rightInverse_eq_one (idTrapdoorFamily n) (fun _ y => y)
    fun _ _ _ => rfl

/-- Any ciphertext-oblivious guesser wins `(idTrapdoorFamily n).owGame` with probability at most
`(2 ^ n : ℝ≥0)⁻¹`. -/
theorem succProbability_owGame_idTrapdoorFamily_blind_le (n : ℕ)
    (guess : (pk : ℕ) → ProbComp (BitString pk)) :
    Game.succProbability ((idTrapdoorFamily n).owGame fun pk _ => guess pk) ≤
      (2 ^ n : ℝ≥0)⁻¹ := by
  have hle : Game.succProbability ((idTrapdoorFamily n).owGame fun pk _ => guess pk) ≤
      ((2 ^ n : ℕ) : ℝ≥0)⁻¹ := by
    refine succProbability_owGame_blind_le (idTrapdoorFamily n) guess (q := 2 ^ n)
      (Nat.pow_pos (by decide : 0 < 2)) ?_
    intro sk hsk
    rw [idTrapdoorFamily, PMF.mem_support_pure_iff] at hsk
    subst hsk
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle

/-- Any concrete `owGame` adversary class `Within` admitting `idInverter` at `(n, r)` cannot
achieve `Game.SuccWithin` below `1`. -/
theorem not_owGame_succWithin_idTrapdoorFamily {Resource : Type}
    {Within : ℕ → Resource → Inverter ℕ BitString BitString → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : Within n r idInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun inverter k => (idTrapdoorFamily k).owGame (inverter k)) Within ε :=
  not_owGame_succWithin_of_rightInverse (T := idTrapdoorFamily) (fun _ _ y => y)
    (fun _ _ _ => rfl) hW hε

/-- Any concrete `anonKEGame` adversary class `WithinKE` admitting `inverterToKEGuesser idInverter`
at `(n, r)` cannot achieve `Game.SuccWithin` below `1`. -/
theorem not_anonKEGame_succWithin_idTrapdoorFamily {Resource : Type}
    {WithinKE : ℕ → Resource →
      KeyExchange.KeyGuesser (Transcript ℕ BitString) (fun t => BitString t.publicKey) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hW : WithinKE n r (inverterToKEGuesser idInverter)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => (keyExchange idTrapdoorFamily).anonKEGame adversary k)
      WithinKE ε :=
  not_anonKEGame_succWithin_of_rightInverse (idTrapdoorFamily_correct n) (fun _ _ y => y)
    (fun _ _ _ => rfl) hW hε

end TrapdoorFunction

/-! ### RSA instantiation and concrete `e = 1` PPT refutations -/

/-- `rsaTrapdoor (gen n)` has the exact same one-wayness experiment as `rsaInversionGame gen`. -/
theorem owGame_rsaTrapdoor_eq (gen : RSAGen) (inverter : RSAInverter) (n : ℕ) :
    (rsaTrapdoor (gen n)).owGame (fun pk x => inverter n pk x) =
      rsaInversionGame gen inverter n := by
  rw [rsaInversionGame_eq]
  simp only [TrapdoorFunction.owGame, rsaTrapdoor, RSADesc.publicKey]
  rfl

/-- `TrapdoorFunction.Inverter.IsPPT` for `(rsaTrapdoor _)` coincides with `RSAInverter.IsPPT`. -/
theorem isPPT_rsaTrapdoor_inverter_iff (inverter : RSAInverter) :
    TrapdoorFunction.Inverter.IsPPT encRSAPublicKey RSAPublicKey.encResidue
        RSAPublicKey.encResidue inverter ↔
      inverter.IsPPT := by
  constructor <;> intro h
  · have hsec : ComputableInPolyTime (fun x : RSAInput => x.secParam) encRSAInput encUnary :=
      encRSAInput_secParam_polyTime ComputableInPolyTime.id'
    have hpk : ComputableInPolyTime (fun x : RSAInput => x.publicKey)
        encRSAInput encRSAPublicKey :=
      encRSAInput_publicKey_polyTime ComputableInPolyTime.id'
    have hchal : ComputableInPolyTime
        (fun x : RSAInput => RSAPublicKey.encResidue x.publicKey x.challenge)
        encRSAInput encBits :=
      encRSAInput_challenge_polyTime ComputableInPolyTime.id'
    have hpre : ComputableInPolyTime
        (fun x : RSAInput => (x.secParam,
          TrapdoorFunction.Transcript.mk x.publicKey x.challenge))
        encRSAInput
        (encProd encUnary
          (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)) :=
      hsec.prod (TrapdoorFunction.encTranscript_mk_polyTime encRSAPublicKey
        RSAPublicKey.encResidue hpk hchal)
    refine isPPTOn_iff_encoded.mpr ((h.preprocess hpre).congr fun x => ?_)
    symm
    simp only [ProbComp.eval_map, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _)
      (funext fun r => RSAPublicKey.encResidue_apply _ r)
  · have hsec : ComputableInPolyTime
        (fun p : ℕ × TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) => p.1)
        (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue))
        encUnary := by fun_prop
    have hsnd : ComputableInPolyTime
        (fun p : ℕ × TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) => p.2)
        (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue))
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue) := by fun_prop
    have hpk := TrapdoorFunction.encTranscript_publicKey_polyTime encRSAPublicKey
      RSAPublicKey.encResidue hsnd
    have hchal := TrapdoorFunction.encTranscript_ciphertext_polyTime encRSAPublicKey
      RSAPublicKey.encResidue hsnd
    have hpre : ComputableInPolyTime
        (fun p : ℕ × TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N) =>
          RSAInput.mk p.1 p.2.publicKey p.2.ciphertext)
        (encProd encUnary (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue))
        encRSAInput :=
      encRSAInput_mk_polyTime hsec hpk hchal
    refine ((isPPTOn_iff_encoded.mp h).preprocess hpre).congr fun p => ?_
    simp only [ProbComp.eval_map, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _)
      (funext fun r => (RSAPublicKey.encResidue_apply _ r).symm)

/-- Concrete RSA transfer: concrete `rsaInversionGame` security implies concrete `anonKEGame`
security for `rsaKeyExchange gen` under any reduction-closed predicate pair `(WithinRSA, WithinKE)`.
-/
theorem rsaKeyExchange_anonKE_succWithin_of_rsaOneWay {ResourceRSA ResourceKE : Type}
    {gen : RSAGen}
    {WithinRSA : ℕ → ResourceRSA → RSAInverter → Prop}
    {WithinKE : ℕ → ResourceKE →
      KeyExchange.KeyGuesser
        (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
        (fun t => Fin t.publicKey.N) → Prop}
    {εRSA : ℕ → ResourceRSA → ℝ≥0} {εKE : ℕ → ResourceKE → ℝ≥0}
    {mapResource : ℕ → ResourceKE → ResourceRSA}
    (hred : ∀ n r adversary, WithinKE n r adversary →
      WithinRSA n (mapResource n r) (TrapdoorFunction.keGuesserToInverter adversary))
    (hε : ∀ n r, εRSA n (mapResource n r) ≤ εKE n r)
    (hsec : Game.SuccWithin (rsaInversionGame gen) WithinRSA εRSA) :
    Game.SuccWithin (fun adversary k => (rsaKeyExchange gen).anonKEGame adversary k)
      WithinKE εKE := by
  refine (TrapdoorFunction.anonKESecureWithin_of_oneWayWithin
    (T := fun n => rsaTrapdoor (gen n))
    (fun n => rsaTrapdoor_correct (gen n)) mapResource hred ?_).mono hε
  intro n r inverter hW
  simpa only [owGame_rsaTrapdoor_eq] using hsec n r inverter hW

/-- Converse concrete RSA transfer: concrete `anonKEGame` security for `rsaKeyExchange gen`
implies concrete `rsaInversionGame` security under any reduction-closed predicate pair. -/
theorem rsaOneWay_succWithin_of_rsaKeyExchange_anonKE {ResourceRSA ResourceKE : Type}
    {gen : RSAGen}
    {WithinRSA : ℕ → ResourceRSA → RSAInverter → Prop}
    {WithinKE : ℕ → ResourceKE →
      KeyExchange.KeyGuesser
        (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
        (fun t => Fin t.publicKey.N) → Prop}
    {εRSA : ℕ → ResourceRSA → ℝ≥0} {εKE : ℕ → ResourceKE → ℝ≥0}
    {mapResource : ℕ → ResourceRSA → ResourceKE}
    (hred : ∀ n r inverter, WithinRSA n r inverter →
      WithinKE n (mapResource n r) (TrapdoorFunction.inverterToKEGuesser inverter))
    (hε : ∀ n r, εKE n (mapResource n r) ≤ εRSA n r)
    (hsec : Game.SuccWithin (fun adversary k => (rsaKeyExchange gen).anonKEGame adversary k)
      WithinKE εKE) :
    Game.SuccWithin (rsaInversionGame gen) WithinRSA εRSA := by
  intro n r inverter hW
  rw [← owGame_rsaTrapdoor_eq]
  exact ((TrapdoorFunction.oneWayWithin_of_anonKESecureWithin
    (T := fun n => rsaTrapdoor (gen n))
    (fun n => rsaTrapdoor_correct (gen n)) mapResource hred hsec).mono hε) n r inverter hW

/-- Concrete `Game.SuccWithin` equivalence between `rsaKeyExchange gen` anonymous key-exchange
security and `rsaInversionGame gen` one-wayness under mutually reduction-closed resource classes.
-/
theorem rsaKeyExchange_anonKE_succWithin_iff_rsaOneWay {Resource : Type} {gen : RSAGen}
    {WithinRSA : ℕ → Resource → RSAInverter → Prop}
    {WithinKE : ℕ → Resource →
      KeyExchange.KeyGuesser
        (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
        (fun t => Fin t.publicKey.N) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hredKE : ∀ n r adversary, WithinKE n r adversary →
      WithinRSA n r (TrapdoorFunction.keGuesserToInverter adversary))
    (hredRSA : ∀ n r inverter, WithinRSA n r inverter →
      WithinKE n r (TrapdoorFunction.inverterToKEGuesser inverter)) :
    Game.SuccWithin (fun adversary k => (rsaKeyExchange gen).anonKEGame adversary k)
        WithinKE ε ↔
      Game.SuccWithin (rsaInversionGame gen) WithinRSA ε :=
  ⟨rsaOneWay_succWithin_of_rsaKeyExchange_anonKE hredRSA (fun _ _ => le_rfl),
    rsaKeyExchange_anonKE_succWithin_of_rsaOneWay hredKE (fun _ _ => le_rfl)⟩

/-- Uniform strict-PPT concrete `Game.SuccWithin` equivalence between `(rsaKeyExchange gen)` and
`rsaInversionGame gen`. -/
theorem rsaKeyExchange_anonKE_succWithin_ppt_iff_rsaOneWay {Resource : Type} (gen : RSAGen)
    (ε : ℕ → Resource → ℝ≥0) :
    Game.SuccWithin (fun adversary k => (rsaKeyExchange gen).anonKEGame adversary k)
        (fun _ _ (adversary : KeyExchange.KeyGuesser
          (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
          (fun t => Fin t.publicKey.N)) =>
          adversary.IsPPT
            (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
            (fun t => RSAPublicKey.encResidue t.publicKey)) ε ↔
      Game.SuccWithin (rsaInversionGame gen)
        (fun _ _ (inverter : RSAInverter) => inverter.IsPPT) ε := by
  refine rsaKeyExchange_anonKE_succWithin_iff_rsaOneWay ?_ ?_
  · intro _ _ adversary hA
    exact (isPPT_rsaTrapdoor_inverter_iff _).mp (TrapdoorFunction.isPPT_keGuesserToInverter hA)
  · intro _ _ inverter hI
    exact TrapdoorFunction.isPPT_inverterToKEGuesser ((isPPT_rsaTrapdoor_inverter_iff _).mpr hI)

/-- Asymptotic equivalence between `rsaKeyExchange gen` anonymous key-guessing security and
`RSAOneWay gen`, derived via concrete singleton `Game.SuccWithin` transfers. -/
theorem rsaKeyExchange_anonKESecure_iff_rsaOneWay_concrete (gen : RSAGen) :
    (rsaKeyExchange gen).AnonKESecure
        (TrapdoorFunction.encTranscript encRSAPublicKey RSAPublicKey.encResidue)
        (fun t => RSAPublicKey.encResidue t.publicKey) ↔
      RSAOneWay gen := by
  constructor
  · intro hKE inverter hI
    have hsucc : Game.SuccWithin (rsaInversionGame gen)
        (fun _ (target : RSAInverter) adv => adv = target)
        (fun n target => Game.succProbability
          ((rsaKeyExchange gen).anonKEGame (TrapdoorFunction.inverterToKEGuesser target) n)) :=
      rsaOneWay_succWithin_of_rsaKeyExchange_anonKE
        (WithinKE := fun _ target adv => adv = TrapdoorFunction.inverterToKEGuesser target)
        (mapResource := fun _ target => target)
        (fun _ _ _ h => by subst h; rfl) (fun _ _ => le_rfl)
        (fun _ _ _ h => h ▸ le_rfl)
    refine negligible_of_le
        (hKE (TrapdoorFunction.inverterToKEGuesser inverter) ?_) (fun n => ?_)
    · exact TrapdoorFunction.isPPT_inverterToKEGuesser ((isPPT_rsaTrapdoor_inverter_iff _).mpr hI)
    · exact hsucc n inverter inverter rfl
  · intro hRSA adversary hA
    have hsucc : Game.SuccWithin (fun adv k => (rsaKeyExchange gen).anonKEGame adv k)
        (fun _ (target : KeyExchange.KeyGuesser
          (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
          (fun t => Fin t.publicKey.N)) adv => adv = target)
        (fun n target => Game.succProbability
          (rsaInversionGame gen (TrapdoorFunction.keGuesserToInverter target) n)) :=
      rsaKeyExchange_anonKE_succWithin_of_rsaOneWay
        (WithinRSA := fun _ target inv => inv = TrapdoorFunction.keGuesserToInverter target)
        (mapResource := fun _ target => target)
        (fun _ _ _ h => by subst h; rfl) (fun _ _ => le_rfl)
        (fun _ _ _ h => h ▸ le_rfl)
    refine negligible_of_le
        (hRSA (TrapdoorFunction.keGuesserToInverter adversary) ?_) (fun n => ?_)
    · exact (isPPT_rsaTrapdoor_inverter_iff _).mp (TrapdoorFunction.isPPT_keGuesserToInverter hA)
    · exact hsucc n adversary adversary rfl

/-- Certified identity RSA inverter returning the challenge residue modulo `N` unchanged. -/
noncomputable def rsaIdentityInverter : RSAInverter :=
  fun _ _ y => pure y

/-- `rsaIdentityInverter` is uniformly strict PPT under `(encRSAInput, encNat)`. -/
theorem isPPT_rsaIdentityInverter : rsaIdentityInverter.IsPPT := by
  have henc : ComputableInPolyTime (fun x : RSAInput => x.challenge) encRSAInput encNat :=
    RSAInput.computableInPolyTime_challenge_val ComputableInPolyTime.id'
  simpa [RSAInverter.IsPPT, rsaIdentityInverter] using henc.isPPTOn

/-- When every supported RSA modulus at parameter `n` uses public exponent `e = 1`,
`rsaIdentityInverter` wins `rsaInversionGame gen` with exact probability `1`. -/
theorem succProbability_rsaInversionGame_identity_of_e_eq_one {gen : RSAGen} {n : ℕ}
    (he : ∀ desc ∈ (gen n).support, desc.e = 1) :
    Game.succProbability (rsaInversionGame gen rsaIdentityInverter n) = 1 := by
  have heq : rsaInversionGame gen rsaIdentityInverter n = PMF.pure true := by
    rw [rsaInversionGame_eq]
    simp only [rsaIdentityInverter, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun desc hdesc => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x _ => ?_).trans
      (PMF.bind_const _ _)
    have hval : rsaEval desc.modulus desc.e x.val = x.val := by
      simp [rsaEval, he desc hdesc, Nat.mod_eq_of_lt x.isLt]
    simp [Fin.ext_iff, hval]
  simp [Game.succProbability, heq]

/-- Any concrete `rsaInversionGame` adversary class `Within` admitting `rsaIdentityInverter` at
`(n, r)` fails `Game.SuccWithin` below `1` whenever all supported keys at `n` have `e = 1`. -/
theorem not_rsaInversionGame_succWithin_of_e_eq_one {Resource : Type} {gen : RSAGen}
    {Within : ℕ → Resource → RSAInverter → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (he : ∀ desc ∈ (gen n).support, desc.e = 1)
    (hW : Within n r rsaIdentityInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (rsaInversionGame gen) Within ε :=
  TrapdoorFunction.not_succWithin_of_succProbability_eq_one hW
    (succProbability_rsaInversionGame_identity_of_e_eq_one he) hε

/-- Any concrete `rsaKeyExchange` adversary class `WithinKE` admitting the key-guessing wrapper
around `rsaIdentityInverter` at `(n, r)` fails `Game.SuccWithin` below `1` whenever all
supported keys at `n` have `e = 1`. -/
theorem not_rsaKeyExchange_succWithin_of_e_eq_one {Resource : Type} {gen : RSAGen}
    {WithinKE : ℕ → Resource →
      KeyExchange.KeyGuesser
        (TrapdoorFunction.Transcript RSAPublicKey (fun pk => Fin pk.N))
        (fun t => Fin t.publicKey.N) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (he : ∀ desc ∈ (gen n).support, desc.e = 1)
    (hW : WithinKE n r (TrapdoorFunction.inverterToKEGuesser rsaIdentityInverter))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k => (rsaKeyExchange gen).anonKEGame adversary k)
      WithinKE ε := by
  refine TrapdoorFunction.not_succWithin_of_succProbability_eq_one hW ?_ hε
  have heq : (rsaKeyExchange gen).anonKEGame
      (TrapdoorFunction.inverterToKEGuesser rsaIdentityInverter) n =
      rsaInversionGame gen rsaIdentityInverter n := by
    rw [← owGame_rsaTrapdoor_eq]
    exact (rsaTrapdoor_correct (gen n)).anonKEGame_keyExchange
      (T := fun k => rsaTrapdoor (gen k)) _
  rw [heq]
  exact succProbability_rsaInversionGame_identity_of_e_eq_one he

end Cslib.Crypto
