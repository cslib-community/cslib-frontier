/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRF.ToPRG
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.PPT

/-!
# Additive Hierarchical Deterministic Key Derivation

Additive hierarchical deterministic (HD) key derivation in the style of BIP-32 (background context:
Wuille, 2012; Gutoski and Stebila, FC 2015 — neither primary source consulted directly), over
both an abstract `ZMod q`-module `G` and a `PrimeOrderGroupFamily`:

1. **Algebraic core and mixed paths:** `ExtPrivKey q C`, `ExtPubKey G C`, and `TweakOut q C`, with
   single-step unhardened (`ckdPriv`, `ckdPub`), hardened (`ckdPrivHardened`), and mixed
   (`KeyHop`, `ckdPrivStep`, `List.foldl`-based `derivePrivPath`, `derivePubPath`,
   `deriveMixedPath`) derivation, public-private homomorphism (`toExtPubKey_ckdPriv`,
   `toExtPubKey_derivePrivPath` via `List.foldl_hom`), and extended-key recovery
   (`recoverParentXprv`, `recoverRootXprv`, `recoverSuffixXprv_deriveMixedPath`).
2. **Query-model hardened unpredictability:** In the finite random-oracle model (`ProbOracleComp`),
   given the full extended public key `toExtPubKey g xprv` (including `xprv.chainCode`) — and even
   a leaked sibling hardened child `ckdPrivHardened H xprv i` — any adversary predicting a distinct
   child `toExtPubKey g (ckdPrivHardened H xprv j)` succeeds with probability at most the
   oracle-hit probability on `(xprv.sk, xprv.chainCode, j)` plus `1 / q`
   (`succProbability_hardenedPredict_le_hit`, `succProbability_hardenedSiblingPredict_le_hit`).
3. **PRF-based multi-child unhardened unlinkability:** Over a `PrimeOrderGroupFamily`, keeping the
   root chain code `cc` secret and deriving `ℓ n` unhardened children via `ckdPub` with a
   `PseudorandomFunctionOver` (`hdPRFTweak`) yields a distribution computationally indistinguishable
   from independent uniform `(u_i • g, randCC_i)` pairs (`advantage_hdMultiChild_le`,
   `hdRealChildren_indistinguishable`).

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.ExtPrivKey`, `Cslib.Crypto.Protocols.HDWallet.ExtPubKey`,
  `Cslib.Crypto.Protocols.HDWallet.TweakOut`, `Cslib.Crypto.Protocols.HDWallet.KeyHop`: key pairs,
  tweak outputs, and normal/hardened path hops.
* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey`, `Cslib.Crypto.Protocols.HDWallet.ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPub`, `Cslib.Crypto.Protocols.HDWallet.ckdPrivHardened`,
  `Cslib.Crypto.Protocols.HDWallet.ckdPrivStep`: key projection and single-step derivations.
* `Cslib.Crypto.Protocols.HDWallet.derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.derivePubPath`,
  `Cslib.Crypto.Protocols.HDWallet.deriveMixedPath`: `List.foldl` path derivations.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv`: unhardened parent and root extended-key
  recovery.
* `Cslib.Crypto.Protocols.HDWallet.HardQuery`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedPredictHitGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictGame`,
  `Cslib.Crypto.Protocols.HDWallet.hardenedSiblingPredictHitGame`: query-model hardened
  unpredictability and hit-event games.
* `Cslib.Crypto.Protocols.HDWallet.HDChildWord`, `Cslib.Crypto.Protocols.HDWallet.encHDChildWord`,
  `Cslib.Crypto.Protocols.HDWallet.HDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.encHDMultiChildSample`,
  `Cslib.Crypto.Protocols.HDWallet.hdPRFInput`, `Cslib.Crypto.Protocols.HDWallet.hdPRFTweak`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdIdealChildren`,
  `Cslib.Crypto.Protocols.HDWallet.hdToPRFDistinguisher`: PRF-backed unhardened multi-child
  derivation ensembles and reduction.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.deriveMixedPath_map_normal`: algebraic commutation and
  normal-path agreement.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentXprv_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootXprv_derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.recoverSuffixXprv_deriveMixedPath`: unhardened key recovery and
  mixed-path containment past hardened hops.
* `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedPredict_le_hit`,
  `Cslib.Crypto.Protocols.HDWallet.succProbability_hardenedSiblingPredict_le_hit`: ROM bounds for
  hardened child public-key prediction.
* `Cslib.Crypto.Protocols.HDWallet.advantage_hdMultiChild_le`,
  `Cslib.Crypto.Protocols.HDWallet.hdRealChildren_indistinguishable`: concrete and asymptotic
  multi-child unhardened unlinkability under `PseudorandomFunctionOver`.

## Scope

This module models algebraic HD derivation, ROM query-model bounds for `ckdPrivHardened` (treating
the oracle-hit bound abstractly; an explicit `PrimeOrderGroupFamily.DiscreteLog` reduction is out of
scope here), and computational multi-child unlinkability when the parent chain code is kept secret
under a `PseudorandomFunctionOver`. Concrete HMAC-SHA512 instantiation, ECDSA/Schnorr related-key
signatures, byte serialization, and primary-source BIP-32/Gutoski–Stebila locators are not
formalized or claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 3.11 (p. 84), Attack Game 4.2 and Definition 4.2 (Section 4.4, pp. 132–133), and
  Definition 10.9 (Section 10.5.2, p. 413).
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986]
  (pseudorandom function background).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable {q : ℕ} {G C Idx : Type*}

/-! ### Extended Keys, Single-Step Derivation, and Paths -/

section Algebraic

/-- Extended private key pairing a scalar in `ZMod q` with a chain code. -/
structure ExtPrivKey (q : ℕ) (C : Type*) where
  /-- Secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Chain code used to domain-separate child tweaks. -/
  chainCode : C
  deriving DecidableEq

/-- Extended public key pairing a group element in `G` with a chain code. -/
structure ExtPubKey (G C : Type*) where
  /-- Public group element `sk • g`. -/
  pk : G
  /-- Chain code forwarded from the corresponding extended private key. -/
  chainCode : C
  deriving DecidableEq

/-- Output of a child tweak oracle: scalar offset `delta` and child chain code. -/
structure TweakOut (q : ℕ) (C : Type*) where
  /-- Additive scalar tweak modulo `q`. -/
  delta : ZMod q
  /-- Derived child chain code. -/
  chainCode : C
  deriving DecidableEq

/-- Derivation hop along a hierarchical path: either unhardened (`normal`) or `hardened`. -/
inductive KeyHop (Idx : Type*) where
  /-- Unhardened hop deriving from public `(pk, chainCode, idx)`. -/
  | normal (idx : Idx)
  /-- Hardened hop deriving from secret `(sk, chainCode, idx)`. -/
  | hardened (idx : Idx)
  deriving DecidableEq

/-- Project an extended private key to its extended public key with respect to generator `g`. -/
def toExtPubKey [SMul (ZMod q) G] (g : G) (xprv : ExtPrivKey q C) : ExtPubKey G C :=
  ⟨xprv.sk • g, xprv.chainCode⟩

/-- Single-step unhardened private child key derivation from `(xprv.sk • g, xprv.chainCode, idx)`.
-/
def ckdPriv [Add (ZMod q)] [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  let out := H (xprv.sk • g) xprv.chainCode idx
  ⟨xprv.sk + out.delta, out.chainCode⟩

/-- Single-step unhardened public child key derivation from `(xpub.pk, xpub.chainCode, idx)`. -/
def ckdPub [Add G] [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) : ExtPubKey G C :=
  let out := H xpub.pk xpub.chainCode idx
  ⟨xpub.pk + out.delta • g, out.chainCode⟩

/-- Single-step hardened private child derivation keyed by `(xprv.sk, xprv.chainCode, idx)`. -/
def ckdPrivHardened [Add (ZMod q)] (H : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  let out := H xprv.sk xprv.chainCode idx
  ⟨xprv.sk + out.delta, out.chainCode⟩

/-- Single private-key derivation step along either a `normal` or `hardened` hop. -/
def ckdPrivStep [Add (ZMod q)] [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) : KeyHop Idx → ExtPrivKey q C
  | .normal idx => ckdPriv g pubH xprv idx
  | .hardened idx => ckdPrivHardened hardH xprv idx

/-- Multi-step unhardened private key derivation along `path` via `List.foldl`. -/
def derivePrivPath [Add (ZMod q)] [SMul (ZMod q) G] (g : G)
    (H : G → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx) :
    ExtPrivKey q C :=
  path.foldl (ckdPriv g H) xprv

/-- Multi-step unhardened public key derivation along `path` via `List.foldl`. -/
def derivePubPath [Add G] [SMul (ZMod q) G] (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) : ExtPubKey G C :=
  path.foldl (ckdPub g H) xpub

/-- Multi-step mixed private key derivation along `path` via `List.foldl`. -/
def deriveMixedPath [Add (ZMod q)] [SMul (ZMod q) G] (g : G)
    (pubH : G → C → Idx → TweakOut q C) (hardH : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List (KeyHop Idx)) : ExtPrivKey q C :=
  path.foldl (ckdPrivStep g pubH hardH) xprv

section ModuleOps

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Unhardened private and public child derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    toExtPubKey g (ckdPriv g H xprv idx) = ckdPub g H (toExtPubKey g xprv) idx := by
  simp only [toExtPubKey, ckdPriv, ckdPub, add_smul]

/-- Multi-step unhardened private and public path derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    toExtPubKey g (derivePrivPath g H xprv path) =
      derivePubPath g H (toExtPubKey g xprv) path :=
  (List.foldl_hom (toExtPubKey g) fun x idx => (toExtPubKey_ckdPriv g H x idx).symm).symm

/-- Mixed path derivation restricted to `.normal` hops agrees with `derivePrivPath`. -/
theorem deriveMixedPath_map_normal (g : G) (pubH : G → C → Idx → TweakOut q C)
    (hardH : ZMod q → C → Idx → TweakOut q C) (xprv : ExtPrivKey q C) (path : List Idx) :
    deriveMixedPath g pubH hardH xprv (path.map KeyHop.normal) =
      derivePrivPath g pubH xprv path := by
  simp only [deriveMixedPath, derivePrivPath, List.foldl_map]
  rfl

/-- Recover the parent extended private key from the parent extended public key and one leaked
unhardened child private scalar `childSk` at index `idx`. -/
def recoverParentXprv (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) (childSk : ZMod q) : ExtPrivKey q C :=
  ⟨childSk - (H xpub.pk xpub.chainCode idx).delta, xpub.chainCode⟩

/-- Recover the root extended private key from the root extended public key, the unhardened
derivation path, and the leaked leaf private scalar. -/
def recoverRootXprv (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) (leafSk : ZMod q) : ExtPrivKey q C :=
  match path with
  | [] => ⟨leafSk, xpub.chainCode⟩
  | idx :: rest =>
    recoverParentXprv H xpub idx (recoverRootXprv g H (ckdPub g H xpub idx) rest leafSk).sk

/-- Leaking any single unhardened child scalar together with `toExtPubKey g xprv` recovers the
full parent extended private key `xprv`. -/
theorem recoverParentXprv_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    recoverParentXprv H (toExtPubKey g xprv) idx (ckdPriv g H xprv idx).sk = xprv := by
  simp only [recoverParentXprv, toExtPubKey, ckdPriv, add_sub_cancel_right]

/-- Leaking any unhardened descendant scalar along `path` together with the root extended public
key recovers the full root extended private key `xprv`. -/
theorem recoverRootXprv_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    recoverRootXprv g H (toExtPubKey g xprv) path (derivePrivPath g H xprv path).sk = xprv := by
  induction path generalizing xprv with
  | nil => rfl
  | cons idx rest ih =>
    simp only [derivePrivPath, List.foldl_cons] at ih ⊢
    simp only [recoverRootXprv, ← toExtPubKey_ckdPriv]
    rw [ih (ckdPriv g H xprv idx)]
    exact recoverParentXprv_ckdPriv g H xprv idx

/-- Along a mixed path `prefixHops ++ [.hardened hIdx] ++ suffixNorms.map .normal`, unhardened
recovery from the post-hardened public key recovers the post-hardened key `midXprv`, stopping at
the hardened boundary. -/
theorem recoverSuffixXprv_deriveMixedPath (g : G) (pubH : G → C → Idx → TweakOut q C)
    (hardH : ZMod q → C → Idx → TweakOut q C) (rootXprv : ExtPrivKey q C)
    (prefixHops : List (KeyHop Idx)) (hIdx : Idx) (suffixNorms : List Idx) :
    let midXprv :=
      deriveMixedPath g pubH hardH rootXprv (prefixHops ++ [.hardened hIdx])
    let fullPath := prefixHops ++ [.hardened hIdx] ++ suffixNorms.map KeyHop.normal
    recoverRootXprv g pubH (toExtPubKey g midXprv) suffixNorms
      (deriveMixedPath g pubH hardH rootXprv fullPath).sk = midXprv := by
  intro midXprv fullPath
  have hsplit :
      deriveMixedPath g pubH hardH rootXprv fullPath =
        derivePrivPath g pubH midXprv suffixNorms := by
    simp only [fullPath, midXprv, deriveMixedPath, List.foldl_append]
    exact deriveMixedPath_map_normal g pubH hardH _ suffixNorms
  rw [hsplit]
  exact recoverRootXprv_derivePrivPath g pubH midXprv suffixNorms

end ModuleOps

end Algebraic

/-! ### Query-Model Hardened Child-Key Unpredictability -/

section HardenedROM

/-- Query input for the hardened tweak random oracle: `(sk, chainCode, idx)`. -/
abbrev HardQuery (q : ℕ) (C Idx : Type*) := ZMod q × C × Idx

/-- Equivalence between `TweakOut q C` and `ZMod q × C`. -/
def tweakEquiv (q : ℕ) (C : Type*) : TweakOut q C ≃ ZMod q × C where
  toFun v := (v.delta, v.chainCode)
  invFun p := ⟨p.fst, p.snd⟩
  left_inv v := by cases v; rfl
  right_inv p := by cases p; rfl

instance (q : ℕ) [NeZero q] (C : Type*) [Fintype C] : Fintype (TweakOut q C) :=
  Fintype.ofEquiv (ZMod q × C) (tweakEquiv q C).symm

instance (q : ℕ) (C : Type*) [Nonempty C] : Nonempty (TweakOut q C) :=
  ⟨⟨0, Classical.arbitrary C⟩⟩

private noncomputable def hardUpdate {α β : Type*} (f : α → β) (a : α) (b : β) : α → β :=
  @Function.update α (fun _ => β) (Classical.decEq α) f a b

private theorem hardUpdate_self {α β : Type*} (f : α → β) (a : α) (b : β) :
    hardUpdate f a b a = b := by
  classical
  simp [hardUpdate]

private theorem hardUpdate_of_ne {α β : Type*} {f : α → β} {a r : α} (b : β) (hr : r ≠ a) :
    hardUpdate f a b r = f r := by
  classical
  simp [hardUpdate, hr]

section
variable {q : ℕ} {G C Idx : Type} [Fact q.Prime]
  [AddCommGroup G] [Module (ZMod q) G]
  [Fintype C] [Nonempty C]

private theorem tweak_guess_prob_le (g : G) (hg : g ≠ 0) (sk : ZMod q)
    (guess : ExtPubKey G C) :
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).map
      fun v => decide (guess = toExtPubKey g ⟨sk + v.delta, v.chainCode⟩)) true ≤
      (q : ℝ≥0∞)⁻¹ := by
  classical
  have hmap :
      ((PMF.uniformOfFintype (TweakOut q C)).map
        fun v => decide (guess = toExtPubKey g ⟨sk + v.delta, v.chainCode⟩)) =
      (PMF.uniformOfFintype (ZMod q × C)).bind fun v =>
        PMF.pure (decide (guess = ⟨(sk + v.fst) • g, v.snd⟩)) := by
    rw [← PMF.uniformOfFintype_map_equiv (tweakEquiv q C).symm, PMF.map_comp, PMF.map]
    rfl
  rw [hmap]
  have hinj :
      {a : ZMod q × C | decide (guess = ⟨(sk + a.fst) • g, a.snd⟩) = true}.Subsingleton := by
    intro a ha b hb
    have hEq := (of_decide_eq_true ha).symm.trans (of_decide_eq_true hb)
    have hsc := smul_left_injective (ZMod q) hg (congrArg ExtPubKey.pk hEq)
    exact Prod.ext (add_left_cancel hsc) (congrArg ExtPubKey.chainCode hEq)
  refine (PMF.uniformOfFintype_bind_pure_apply_true_le hinj).trans ?_
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hpos : (1 : ℝ≥0∞) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  exact ENNReal.inv_le_inv.mpr
    (by calc (q : ℝ≥0∞) = (q : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ q * Fintype.card C := mul_le_mul_of_nonneg_left hpos zero_le)

private theorem runLog_update_le_hit_add (H₀ : HardQuery q C Idx → TweakOut q C)
    (g : G) (hg : g ≠ 0) (xprv : ExtPrivKey q C) (i : Idx)
    (M : ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    let q₀ : HardQuery q C Idx := (xprv.sk, xprv.chainCode, i)
    open Classical in
    ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
      (ProbComp.eval (M.runLog fun r => pure (hardUpdate H₀ q₀ v r))).bind fun z =>
        PMF.pure (decide (z.fst = toExtPubKey g ⟨xprv.sk + v.delta, v.chainCode⟩))) true ≤
      ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        (ProbComp.eval (M.runLog fun r => pure (hardUpdate H₀ q₀ v r))).bind fun z =>
          PMF.pure (decide (q₀ ∈ z.snd.map Prod.fst))) true + (q : ℝ≥0∞)⁻¹ := by
  classical
  intro q₀
  let μ₀ := ProbComp.eval (M.runLog fun r => pure (H₀ r))
  let pV := PMF.uniformOfFintype (TweakOut q C)
  let hit (z : ExtPubKey G C × List (HardQuery q C Idx × TweakOut q C)) : Bool :=
    decide (q₀ ∈ z.snd.map Prod.fst)
  let win (v : TweakOut q C) (z : ExtPubKey G C × List (HardQuery q C Idx × TweakOut q C)) :
      Bool :=
    decide (z.fst = toExtPubKey g ⟨xprv.sk + v.delta, v.chainCode⟩)
  let μ (v : TweakOut q C) :=
    ProbComp.eval (M.runLog fun r => pure (hardUpdate H₀ q₀ v r))
  have hpoint (v : TweakOut q C) :
      ((μ v).bind fun z => PMF.pure (win v z)) true ≤
        ((μ v).bind fun z => PMF.pure (hit z)) true +
          (μ₀.bind fun z => PMF.pure (win v z)) true := by
    simp only [PMF.bind_apply, PMF.pure_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun z => ?_
    by_cases hhit : hit z = true
    · cases hwin : win v z <;> simp [hhit]
    · have hno : ∀ p ∈ z.snd, p.fst ≠ q₀ := fun p hp hpeq =>
        hhit (decide_eq_true (List.mem_map.mpr ⟨p, hp, hpeq⟩))
      have hμ : μ v z = μ₀ z := ProbOracleComp.eval_runLog_apply_eq_of_agree
        (fun r (hr : r ≠ q₀) => by rw [hardUpdate_of_ne v hr])
        M hno
      simp [hhit, hμ]
  have hsum : (∑' v, pV v * ((μ v).bind fun z => PMF.pure (win v z)) true) ≤
      (∑' v, pV v * ((μ v).bind fun z => PMF.pure (hit z)) true) +
        (∑' v, pV v * (μ₀.bind fun z => PMF.pure (win v z)) true) := by
    rw [← tsum_add]
    refine tsum_le_tsum fun v => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpoint v) zero_le
  have hsecond : (∑' v, pV v * (μ₀.bind fun z => PMF.pure (win v z)) true) ≤ (q : ℝ≥0∞)⁻¹ := by
    have hcomm : (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) =
        μ₀.bind fun z => pV.map fun v => win v z := by
      rw [PMF.bind_comm]
      rfl
    change (pV.bind fun v => μ₀.bind fun z => PMF.pure (win v z)) true ≤ (q : ℝ≥0∞)⁻¹
    rw [hcomm, PMF.bind_apply]
    calc (∑' z, μ₀ z * (pV.map fun v => win v z) true)
        ≤ ∑' z, μ₀ z * (q : ℝ≥0∞)⁻¹ :=
          tsum_le_tsum fun z =>
            mul_le_mul_of_nonneg_left (tweak_guess_prob_le g hg xprv.sk z.fst) zero_le
      _ = (∑' z, μ₀ z) * (q : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
      _ = (q : ℝ≥0∞)⁻¹ := by rw [μ₀.tsum_coe, one_mul]
  simpa only [PMF.bind_apply] using hsum.trans (add_le_add le_rfl hsecond)
end

variable {q : ℕ} {G C Idx : Type} [Fact q.Prime]
  [AddCommGroup G] [Module (ZMod q) G]
  [Finite C] [Nonempty C] [Finite Idx]

/-- Parameterized hardened ROM prediction experiment used by `hardenedPredictGame` and
`hardenedSiblingPredictGame`. -/
noncomputable def hardROMPredict {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C))
    (g : G) (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (guess, _) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide (guess = toExtPubKey g (ckdPrivHardened (fun s c k => H (s, c, k)) xprv i))

/-- Parameterized hardened ROM oracle-hit experiment paired with `hardROMPredict`. -/
noncomputable def hardROMHit {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C))
    (xprv : ExtPrivKey q C) (i : Idx) : ProbComp Bool :=
  open Classical in
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype Idx := Fintype.ofFinite Idx
  do
    let H ← ProbComp.uniform (HardQuery q C Idx → TweakOut q C)
    let (_, log) ← (adv (auxFn H)).runLog fun r => pure (H r)
    return decide ((xprv.sk, xprv.chainCode, i) ∈ log.map Prod.fst)

private theorem hardROM_bind_update {C Idx : Type} [Fintype C] [Nonempty C] [Finite Idx]
    (f₁ f₂ : Fintype (HardQuery q C Idx → TweakOut q C))
    (n₁ n₂ : Nonempty (HardQuery q C Idx → TweakOut q C))
    (q₀ : HardQuery q C Idx) (f : (HardQuery q C Idx → TweakOut q C) → PMF Bool) :
    (@PMF.uniformOfFintype _ f₁ n₁).bind f =
      (@PMF.uniformOfFintype _ f₂ n₂).bind fun H₀ =>
        (PMF.uniformOfFintype (TweakOut q C)).bind fun v => f (hardUpdate H₀ q₀ v) := by
  classical
  let _ : Fintype Idx := Fintype.ofFinite Idx
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim n₁ n₂
  dsimp only [hardUpdate]
  convert (@PMF.uniformOfFintype_bind_bind_adaptiveUpdate Bool
    (HardQuery q C Idx) (TweakOut q C) _ (Classical.decEq _) _ _
    (fun _ => q₀) (fun _ _ => rfl) f).symm

private theorem succProbability_romPredict_le_hit {Aux : Type}
    (auxFn : (HardQuery q C Idx → TweakOut q C) → Aux)
    (adv : Aux → ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C))
    (g : G) (hg : g ≠ 0) (xprv : ExtPrivKey q C) (i : Idx)
    (haux : ∀ H v, auxFn (hardUpdate H (xprv.sk, xprv.chainCode, i) v) = auxFn H) :
    Game.succProbability (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) ≤
      Game.succProbability (ProbComp.eval (hardROMHit auxFn adv xprv i)) + 1 / q := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype Idx := Fintype.ofFinite Idx
  let q₀ : HardQuery q C Idx := (xprv.sk, xprv.chainCode, i)
  let pH := PMF.uniformOfFintype (HardQuery q C Idx → TweakOut q C)
  let fWin (H : HardQuery q C Idx → TweakOut q C) : PMF Bool :=
    (ProbComp.eval ((adv (auxFn H)).runLog fun r => pure (H r))).bind fun z =>
      PMF.pure (decide (z.fst = toExtPubKey g (ckdPrivHardened (fun s c k => H (s, c, k)) xprv i)))
  let fHit (H : HardQuery q C Idx → TweakOut q C) : PMF Bool :=
    (ProbComp.eval ((adv (auxFn H)).runLog fun r => pure (H r))).bind fun z =>
      PMF.pure (decide (q₀ ∈ z.snd.map Prod.fst))
  have hW : ProbComp.eval (hardROMPredict auxFn adv g xprv i) =
      pH.bind fun H₀ => (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        fWin (hardUpdate H₀ q₀ v) := by
    simp only [hardROMPredict, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    exact hardROM_bind_update _ _ _ _ q₀ fWin
  have hH : ProbComp.eval (hardROMHit auxFn adv xprv i) =
      pH.bind fun H₀ => (PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
        fHit (hardUpdate H₀ q₀ v) := by
    simp only [hardROMHit, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    exact hardROM_bind_update _ _ _ _ q₀ fHit
  have hev : (ProbComp.eval (hardROMPredict auxFn adv g xprv i)) true ≤
      (ProbComp.eval (hardROMHit auxFn adv xprv i)) true + (q : ℝ≥0∞)⁻¹ := by
    rw [hW, hH, PMF.bind_apply, PMF.bind_apply]
    have hstep (H₀ : HardQuery q C Idx → TweakOut q C) :
        ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
          fWin (hardUpdate H₀ q₀ v)) true ≤
        ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
          fHit (hardUpdate H₀ q₀ v)) true + (q : ℝ≥0∞)⁻¹ := by
      have hcore := runLog_update_le_hit_add H₀ g hg xprv i (adv (auxFn H₀))
      simpa only [fWin, fHit, ckdPrivHardened, q₀, hardUpdate_self, haux H₀] using hcore
    calc (∑' H₀, pH H₀ * ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
            fWin (hardUpdate H₀ q₀ v)) true)
        ≤ ∑' H₀, pH H₀ * (((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
            fHit (hardUpdate H₀ q₀ v)) true + (q : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left (hstep H₀) zero_le
      _ = (∑' H₀, pH H₀ * ((PMF.uniformOfFintype (TweakOut q C)).bind fun v =>
            fHit (hardUpdate H₀ q₀ v)) true) + (q : ℝ≥0∞)⁻¹ := by
          simp only [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right, pH.tsum_coe, one_mul]
  have hqtop : (q : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  rw [← NNReal.coe_le_coe]
  push_cast
  simpa only [Game.coe_succProbability, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hqtop⟩) hev).trans_eq
      (ENNReal.toReal_add (PMF.apply_ne_top _ _) hqtop)

/-- Query-model hardened child-key prediction game: given `(toExtPubKey g xprv, i)` and query
access to a uniform random hardened tweak table `H`, the adversary tries to predict the hardened
child public key `toExtPubKey g (ckdPrivHardened H xprv i)`. -/
noncomputable def hardenedPredictGame (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    ProbComp Bool :=
  hardROMPredict (fun _ => toExtPubKey g xprv) (fun x => adv x i) g xprv i

/-- Hit-event game for `hardenedPredictGame`: outputs `true` when the adversary queries `H` at
`(xprv.sk, xprv.chainCode, i)`. -/
noncomputable def hardenedPredictHitGame (g : G) (xprv : ExtPrivKey q C) (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    ProbComp Bool :=
  hardROMHit (fun _ => toExtPubKey g xprv) (fun x => adv x i) xprv i

/-- Even with `toExtPubKey g xprv` (including `chainCode`) public, any ROM adversary predicting
`toExtPubKey g (ckdPrivHardened H xprv i)` succeeds with probability at most the oracle-hit
probability on `(xprv.sk, xprv.chainCode, i)` plus `1 / q`. -/
theorem succProbability_hardenedPredict_le_hit (g : G) (hg : g ≠ 0) (xprv : ExtPrivKey q C)
    (i : Idx)
    (adv : ExtPubKey G C → Idx →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    Game.succProbability (ProbComp.eval (hardenedPredictGame g xprv i adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedPredictHitGame g xprv i adv)) + 1 / q :=
  succProbability_romPredict_le_hit (fun _ => toExtPubKey g xprv) (fun x => adv x i) g hg xprv i
    fun _ _ => rfl

/-- Query-model hardened sibling-key prediction game: given `(toExtPubKey g xprv, i, j)` and the
leaked hardened child private key `ckdPrivHardened H xprv i`, the adversary tries to predict a
distinct hardened sibling public key `toExtPubKey g (ckdPrivHardened H xprv j)`. -/
noncomputable def hardenedSiblingPredictGame (g : G) (xprv : ExtPrivKey q C)
    (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    ProbComp Bool :=
  hardROMPredict (fun H => ckdPrivHardened (fun s c k => H (s, c, k)) xprv i)
    (fun childI => adv (toExtPubKey g xprv) i j childI) g xprv j

/-- Hit-event game for `hardenedSiblingPredictGame`: outputs `true` when the adversary queries
`H` at `(xprv.sk, xprv.chainCode, j)`. -/
noncomputable def hardenedSiblingPredictHitGame (g : G) (xprv : ExtPrivKey q C)
    (i j : Idx)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    ProbComp Bool :=
  hardROMHit (fun H => ckdPrivHardened (fun s c k => H (s, c, k)) xprv i)
    (fun childI => adv (toExtPubKey g xprv) i j childI) xprv j

/-- Even when `(pk, chainCode)` and a leaked hardened sibling `ckdPrivHardened H xprv i` are
given to the adversary, predicting a distinct hardened sibling (`i ≠ j`) succeeds with probability
at most the oracle-hit probability on `(xprv.sk, xprv.chainCode, j)` plus `1 / q`. -/
theorem succProbability_hardenedSiblingPredict_le_hit (g : G) (hg : g ≠ 0)
    (xprv : ExtPrivKey q C) {i j : Idx} (hne : i ≠ j)
    (adv : ExtPubKey G C → Idx → Idx → ExtPrivKey q C →
      ProbOracleComp (fun _ : HardQuery q C Idx => TweakOut q C) (ExtPubKey G C)) :
    Game.succProbability (ProbComp.eval (hardenedSiblingPredictGame g xprv i j adv)) ≤
      Game.succProbability (ProbComp.eval (hardenedSiblingPredictHitGame g xprv i j adv)) +
        1 / q :=
  succProbability_romPredict_le_hit (fun H => ckdPrivHardened (fun s c k => H (s, c, k)) xprv i)
    (fun childI => adv (toExtPubKey g xprv) i j childI) g hg xprv j fun H v => by
    simp [ckdPrivHardened, hardUpdate, hne]

end HardenedROM

/-! ### PRF-Based Multi-Child Unhardened Unlinkability -/

section MultiChildPRF

/-- Encoded child extended public key `(pkWord, chainCode)`. -/
structure HDChildWord where
  /-- Bit-string encoding of the child public group element. -/
  pkWord : List Bool
  /-- Child chain code bits. -/
  chainCode : List Bool
  deriving DecidableEq

/-- Canonical encoding of `HDChildWord`. -/
enc_structure encHDChildWord : HDChildWord where
  pkWord : encBits,
  chainCode : encBits

/-- Encoded multi-child HD wallet output: root public key word and derived child words. -/
structure HDMultiChildSample where
  /-- Bit-string encoding of the parent public group element. -/
  parentPk : List Bool
  /-- Derived child extended public keys. -/
  children : List HDChildWord
  deriving DecidableEq

/-- Canonical encoding of `HDMultiChildSample`. -/
enc_structure encHDMultiChildSample : HDMultiChildSample where
  parentPk : encBits,
  children : (encList encHDChildWord)

/-- Parent sampling state pairing the security parameter and encoded parent public key word. -/
structure HDParentState where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded parent public key word. -/
  pkWord : List Bool

/-- Canonical encoding of `HDParentState`. -/
enc_structure encHDParentState : HDParentState where
  secParam : encUnary,
  pkWord : encBits

/-- Fixed-length PRF query input built by self-delimiting padding of `pkWord` to `b` bits
followed by `idxWord`. -/
def hdPRFInput (b : ℕ) (pkWord idxWord : List Bool) : List Bool :=
  Cslib.BitString.padWord b pkWord ++ idxWord

private theorem hdPRFInput_inj {b : ℕ} {pk₁ pk₂ idx₁ idx₂ : List Bool}
    (hpk₁ : pk₁.length ≤ b) (hpk₂ : pk₂.length ≤ b)
    (h : hdPRFInput b pk₁ idx₁ = hdPRFInput b pk₂ idx₂) :
    pk₁ = pk₂ ∧ idx₁ = idx₂ := by
  have hlen : (Cslib.BitString.padWord b pk₁).length =
      (Cslib.BitString.padWord b pk₂).length := by
    rw [Cslib.BitString.length_padWord hpk₁, Cslib.BitString.length_padWord hpk₂]
  obtain ⟨hp, hi⟩ := List.append_inj h hlen
  exact ⟨Cslib.BitString.word_eq_of_padWord_eq hp, hi⟩

/-- PRF-backed unhardened tweak function: evaluates `family cc (hdPRFInput b (F.encode d pk) idx)`
and splits the reply into a scalar tweak modulo `F.order d` and the child chain code. -/
def hdPRFTweak (F : PrimeOrderGroupFamily) (b tweakLen : ℕ)
    (family : List Bool → List Bool → List Bool) (d : F.Desc) (pk : F.Carrier d)
    (cc idxWord : List Bool) : TweakOut (F.order d) (List Bool) :=
  let raw := family cc (hdPRFInput b (F.encode d pk) idxWord)
  ⟨(Cslib.BitString.binaryValue (raw.take tweakLen) : ZMod (F.order d)), raw.drop tweakLen⟩

/-- Real multi-child unhardened HD wallet ensemble using `F.sampleExp`, secret chain code
`cc ← BitString.sampleList n`, and `ckdPub` with `hdPRFTweak`. -/
noncomputable def hdRealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let d := desc n
    let skNat ← F.sampleExp n d
    let cc ← BitString.sampleList n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    let xpub : ExtPubKey (F.Carrier d) (List Bool) := ⟨pk, cc⟩
    let children := List.ofFn fun i : Fin (ℓ n) =>
      let ch := ckdPub (F.generator d) (hdPRFTweak F (bound n) (tweakLen n) family d) xpub
        (List.ofFn (indices n i))
      HDChildWord.mk (F.encode d ch.pk) ch.chainCode
    return encHDMultiChildSample ⟨F.encode d pk, children⟩

/-- Ideal multi-child ensemble pairing the same parent public key with `ℓ n` independent uniform
group elements `u_i • g` and `ccLen n`-bit child chain codes. -/
noncomputable def hdIdealChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList (ccLen n)).map fun randCC =>
          HDChildWord.mk (F.encode d (u • F.generator d)) randCC) (ℓ n)).map fun children =>
      encHDMultiChildSample ⟨F.encode d pk, List.ofFn children⟩

/-- Sample the parent state `(n, pkWord)` for the PRF-to-HD-child reduction. -/
noncomputable def hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (n : ℕ) : ProbComp HDParentState := do
  let skNat ← F.sampleExp n (desc n)
  let pkWord := F.smul (desc n, skNat, F.encode (desc n) (F.generator (desc n)))
  return ⟨n, pkWord⟩

/-- Query the PRF oracle on the `ℓ st.secParam` padded `(pkWord, idx)` child inputs. -/
noncomputable def hdQueryChildren (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (st : HDParentState) :
    WordOracleComp Unit (List (List Bool)) :=
  (List.ofFn fun i : Fin (ℓ st.secParam) =>
    hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i))).mapM fun q =>
      List.take (tweakLen st.secParam + ccLen st.secParam) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)

/-- Assemble the encoded `HDMultiChildSample` from `st` and the PRF oracle replies. -/
def hdBuildChildrenWord (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen : ℕ → ℕ) (st : HDParentState) (replies : List (List Bool)) : List Bool :=
  let d := desc st.secParam
  let genWord := F.encode d (F.generator d)
  let children := replies.map fun raw =>
    let deltaNat := Cslib.BitString.binaryValue (raw.take (tweakLen st.secParam))
    let deltaWord := F.smul (d, deltaNat, genWord)
    HDChildWord.mk (F.add (d, st.pkWord, deltaWord)) (raw.drop (tweakLen st.secParam))
  encHDMultiChildSample ⟨st.pkWord, children⟩

/-- Explicit PRF distinguisher bridging `hdRealChildren` and the uniform-table intermediate. -/
noncomputable def hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) :
    OracleDistinguisher := fun n _ => do
  let st ← ProbOracleComp.sample (hdSampleParent F desc n)
  let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
  ProbOracleComp.sample (A st.secParam (hdBuildChildrenWord F desc tweakLen st replies))

private theorem isPPTOn_hdSampleParent (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    IsPPTOn encUnary encHDParentState (hdSampleParent F desc) := by
  ppt [hdSampleParent]

private theorem computableInPolyTime_hdBuildChildrenWord {α : Type} {input : α ↪ List Bool}
    (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc) (tweakLen : ℕ → ℕ)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    {st : α → HDParentState} {replies : α → List (List Bool)}
    (hst : ComputableInPolyTime st input encHDParentState)
    (hrep : ComputableInPolyTime replies input (encList encBits)) :
    ComputableInPolyTime (fun a => hdBuildChildrenWord F desc tweakLen (st a) (replies a))
      input encBits := by
  have hstQ := hst.comp (ComputableInPolyTime.fst input encBits)
  have hsecQ := encHDParentState_secParam_polyTime hstQ
  have hpkQ := encHDParentState_pkWord_polyTime hstQ
  have hrawQ := ComputableInPolyTime.snd input encBits
  have hdQ := hdesc.comp hsecQ
  have htwQ := htweak.comp hsecQ
  have hgenQ := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hdQ
  have hdeltaNatQ := ComputableInPolyTime.bitsBinaryValue.comp
    (ComputableInPolyTime.bitsTakeWithInput hrawQ htwQ)
  have hdeltaQ := F.computableInPolyTime_smul.comp (hdQ.prod (hdeltaNatQ.prod hgenQ))
  have hpkChildQ := F.computableInPolyTime_add.comp (hdQ.prod (hpkQ.prod hdeltaQ))
  have hccChildQ := ComputableInPolyTime.bitsDropWithInput hrawQ htwQ
  have hstep : ComputableInPolyTime
      (fun q : α × List Bool =>
        let d := desc (st q.fst).secParam
        let genWord := F.encode d (F.generator d)
        let deltaNat := Cslib.BitString.binaryValue (q.snd.take (tweakLen (st q.fst).secParam))
        let deltaWord := F.smul (d, deltaNat, genWord)
        HDChildWord.mk (F.add (d, (st q.fst).pkWord, deltaWord))
          (q.snd.drop (tweakLen (st q.fst).secParam)))
      _ encHDChildWord :=
    encHDChildWord_mk_polyTime hpkChildQ hccChildQ
  have hchildren := ComputableInPolyTime.mapWithInput
    (f := fun (a : α) (raw : List Bool) =>
      let d := desc (st a).secParam
      let genWord := F.encode d (F.generator d)
      let deltaNat := Cslib.BitString.binaryValue (raw.take (tweakLen (st a).secParam))
      let deltaWord := F.smul (d, deltaNat, genWord)
      HDChildWord.mk (F.add (d, (st a).pkWord, deltaWord))
        (raw.drop (tweakLen (st a).secParam)))
    hrep hstep
  have hsample := encHDMultiChildSample_mk_polyTime
    (encHDParentState_pkWord_polyTime hst) hchildren
  exact (ComputableInPolyTime.of_eq (f := encHDMultiChildSample) (encOut := encBits)
    fun _ => rfl).comp hsample

private theorem isOraclePPT_hdToPRFDistinguisher (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher)
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (htweak : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hA : IsPPT encBool A) :
    IsOraclePPT encBool (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) := by
  have hidxSt : ComputableInPolyTime
      (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
        List.ofFn (indices st.secParam i)) encHDParentState (encList encBits) :=
    hidx.comp (encHDParentState_secParam_polyTime ComputableInPolyTime.id')
  have hst1 := ComputableInPolyTime.fst encHDParentState encBits
  have hpad : ComputableInPolyTime
      (fun q : HDParentState × List Bool =>
        Cslib.BitString.padWord (bound q.fst.secParam) q.fst.pkWord)
      _ encBits :=
    ComputableInPolyTime.bitsPadWord
      (hbound.comp (encHDParentState_secParam_polyTime hst1))
      (encHDParentState_pkWord_polyTime hst1)
  have hstep : ComputableInPolyTime
      (fun q : HDParentState × List Bool =>
        hdPRFInput (bound q.fst.secParam) q.fst.pkWord q.snd)
      _ encBits :=
    ComputableInPolyTime.bitsAppend hpad (ComputableInPolyTime.snd encHDParentState encBits)
  have hqList : ComputableInPolyTime
      (fun st : HDParentState => List.ofFn fun i : Fin (ℓ st.secParam) =>
        hdPRFInput (bound st.secParam) st.pkWord (List.ofFn (indices st.secParam i)))
      encHDParentState (encList encBits) := by
    simpa only [List.map_ofFn, Function.comp_def] using hidxSt.mapWithInput hstep
  have hlen : ComputableInPolyTime
      (fun st : HDParentState => tweakLen st.secParam + ccLen st.secParam)
      encHDParentState encUnary :=
    ComputableInPolyTime.unary_add'
      (htweak.comp (encHDParentState_secParam_polyTime ComputableInPolyTime.id'))
      (hcc.comp (encHDParentState_secParam_polyTime ComputableInPolyTime.id'))
  have hQuery : IsOraclePPTOn (Operation := Unit) encHDParentState (encList encBits)
      (hdQueryChildren bound tweakLen ccLen idxLen ℓ indices) := by
    unfold hdQueryChildren
    exact IsOraclePPTOn.mapM_query_take () hqList hlen
  have hBuild : IsOraclePPTOn (Operation := Unit) encHDParentState encBool
      (fun st => do
        let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
        ProbOracleComp.sample (A st.secParam (hdBuildChildrenWord F desc tweakLen st replies))) :=
    hQuery.bind_with (hA.on.isOraclePPTOn.preprocess
      ((encHDParentState_secParam_polyTime
        (ComputableInPolyTime.fst encHDParentState (encList encBits))).prod
        (computableInPolyTime_hdBuildChildrenWord F desc tweakLen hdesc htweak
          (ComputableInPolyTime.fst encHDParentState (encList encBits))
          (ComputableInPolyTime.snd encHDParentState (encList encBits)))))
  have hFull : IsOraclePPTOn (Operation := Unit) encUnary encBool
      (fun n => do
        let st ← ProbOracleComp.sample (hdSampleParent F desc n)
        let replies ← hdQueryChildren bound tweakLen ccLen idxLen ℓ indices st
        ProbOracleComp.sample (A st.secParam (hdBuildChildrenWord F desc tweakLen st replies))) :=
    (isPPTOn_hdSampleParent F desc hdesc).isOraclePPTOn.bind_with
      (hBuild.preprocess (ComputableInPolyTime.snd encUnary encHDParentState))
  unfold hdToPRFDistinguisher
  exact (hFull.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPT

private theorem run_mapM_query (xs : List (List Bool)) (k : ℕ) (O : List Bool → List Bool) :
    ((xs.mapM fun q => List.take k <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)).run
        fun req => pure (O req.snd)) =
      pure (xs.map fun q => (O q).take k) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query, ih]

private theorem eval_prfRealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query,
      query.length = (2 * bound key.length + 1) + idxLen key.length →
      (family key query).length = tweakLen key.length + ccLen key.length) :
    ProbComp.eval
        (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n) := by
  simp only [prfRealGame, hdToPRFDistinguisher, hdRealChildren, hdSampleParent, hdQueryChildren,
    hdBuildChildrenWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun skNat => ?_)
  refine PMF.bind_congr_on_support _ _ _ fun cc hcc => ?_
  have hcc_len : cc.length = n := BitString.length_of_mem_support_uniformList hcc
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hpk : F.smul (d, skNat, F.encode d (F.generator d)) = F.encode d pk :=
    F.smul_encode d skNat (F.generator d)
  rw [hpk, run_mapM_query]
  simp only [ProbComp.eval_pure, PMF.pure_bind, prfOracle, List.map_ofFn, Function.comp_def]
  refine congrArg (fun l => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, l⟩)))
    (congrArg List.ofFn (funext fun i => ?_))
  have hqlen : (hdPRFInput (bound n) (F.encode d pk) (List.ofFn (indices n i))).length =
      (2 * bound n + 1) + idxLen n := by
    simp only [hdPRFInput, List.length_append, Cslib.BitString.length_padWord (hbound pk),
      List.length_ofFn]
  have hrlen : (family cc (hdPRFInput (bound n) (F.encode d pk)
      (List.ofFn (indices n i)))).length = tweakLen n + ccLen n := by
    simpa only [hcc_len] using hlen cc _ (by simpa only [hcc_len] using hqlen)
  simp only [hqlen, List.take_of_length_le hrlen.le, ite_true, ckdPub, hdPRFTweak,
    F.smul_encode, F.add_encode]

private theorem hdSampleOne_eq_split (tLen cLen : ℕ) :
    (BitString.uniformList (tLen + cLen)).map (fun w => (w.take tLen, w.drop tLen)) =
      (BitString.uniformList tLen).bind fun l => (BitString.uniformList cLen).map (l, ·) := by
  rw [BitString.uniformList_add tLen cLen, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun l hl => ?_
  have hl_len : l.length = tLen := BitString.length_of_mem_support_uniformList hl
  rw [PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun r _ => ?_
  simp [hl_len]

private noncomputable def hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen cLen : ℕ) : PMF HDChildWord :=
  (BitString.uniformList (tLen + cLen)).map fun raw =>
    let u := (Cslib.BitString.binaryValue (raw.take tLen) : ZMod (F.order d))
    HDChildWord.mk (F.encode d (pk + u • F.generator d)) (raw.drop tLen)

private noncomputable def hdIdealPRFChildren (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n (desc n))).bind fun skNat =>
    let d := desc n
    let pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
    (PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n)).map fun children =>
      encHDMultiChildSample ⟨F.encode d pk, List.ofFn children⟩

private theorem length_hdPRFInput {b idxLen : ℕ} {pkWord : List Bool}
    (hpklen : pkWord.length ≤ b) (idx : BitString idxLen) :
    (hdPRFInput b pkWord (List.ofFn idx)).length = (2 * b + 1) + idxLen := by
  simp [hdPRFInput, Cslib.BitString.length_padWord hpklen]

private def hdPRFQEmb {b idxLen k : ℕ} (pkWord : List Bool) (indices : Fin k ↪ BitString idxLen)
    (hpklen : pkWord.length ≤ b) : Fin k ↪ BitString ((2 * b + 1) + idxLen) where
  toFun i := BitString.ofList _ (hdPRFInput b pkWord (List.ofFn (indices i)))
  inj' i j hij := by
    dsimp only at hij
    have heq := congrArg List.ofFn hij
    rw [BitString.ofFn_ofList (length_hdPRFInput hpklen (indices i)),
      BitString.ofFn_ofList (length_hdPRFInput hpklen (indices j))] at heq
    have hinj := (hdPRFInput_inj hpklen hpklen heq).right
    exact indices.injective (by
      simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList idxLen) hinj)

private theorem eval_prfIdealGame_hdToPRF (F : PrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n) :
    ProbComp.eval
        (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n) =
      distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n) := by
  classical
  simp only [prfIdealGame, hdToPRFDistinguisher, hdIdealPRFChildren, hdSampleParent,
    hdQueryChildren, hdBuildChildrenWord, distinguishingGame_eq_bind, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun skNat => ?_)
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  set pkWord := F.encode d pk
  rw [F.smul_encode d skNat (F.generator d)]
  simp_rw [run_mapM_query]
  simp only [ProbComp.eval_pure, PMF.pure_bind, List.map_ofFn]
  have hpklen : pkWord.length ≤ bound n := hbound pk
  let step : BitString (tweakLen n + ccLen n) → HDChildWord := fun b =>
    let raw := List.ofFn b
    let u := (Cslib.BitString.binaryValue (raw.take (tweakLen n)) : ZMod (F.order d))
    HDChildWord.mk (F.encode d (pk + u • F.generator d)) (raw.drop (tweakLen n))
  let toChildren : (Fin (ℓ n) → BitString (tweakLen n + ccLen n)) → (Fin (ℓ n) → HDChildWord) :=
    fun vals i => step (vals i)
  have hpullEq := congrArg (PMF.map toChildren)
    (PMF.uniformOfFintype_pi_map_comp_embedding (α := BitString (tweakLen n + ccLen n))
      (hdPRFQEmb pkWord (indices n) hpklen))
  rw [PMF.map_comp] at hpullEq
  have hiid : (PMF.uniformOfFintype (Fin (ℓ n) → BitString (tweakLen n + ccLen n))).map
        toChildren = PMF.iid (hdIdealOne F d pk (tweakLen n) (ccLen n)) (ℓ n) := by
    dsimp only [toChildren]
    rw [← PMF.iid_uniformOfFintype, ← PMF.iid_map]
    congr 1
    rw [hdIdealOne, show BitString.uniformList (tweakLen n + ccLen n) =
      (PMF.uniformOfFintype (BitString (tweakLen n + ccLen n))).map List.ofFn from rfl,
      PMF.map_comp]
    rfl
  rw [hiid] at hpullEq
  rw [PMF.bind_map, ← hpullEq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  refine congrArg (fun c => ProbComp.eval (A n (encHDMultiChildSample ⟨pkWord, c⟩))) ?_
  simp only [toChildren, step, Function.comp_def, hdPRFQEmb]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [show F.encode d ((skNat : ZMod (F.order d)) • F.generator d) = pkWord from rfl]
  simp only [randomFunctionOracle, length_hdPRFInput hpklen (indices n i), ite_true,
    List.take_of_length_le List.length_ofFn.le, F.smul_encode]
  dsimp only [pkWord]
  rw [F.add_encode]
  rfl

private theorem closeTo_hdIdealOne (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : F.Carrier d)
    (tLen cLen : ℕ) :
    CloseTo (hdIdealOne F d pk tLen cLen)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          HDChildWord.mk (F.encode d (u • F.generator d)) randCC)
      ((F.order d : ℝ≥0) / 2 ^ tLen : ℝ≥0∞) := by
  have hleft :
      hdIdealOne F d pk tLen cLen =
      ((ProbComp.eval (ProbComp.sampleModNat tLen (F.order d))).map
          (Nat.cast : ℕ → ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          HDChildWord.mk (F.encode d (pk + u • F.generator d)) randCC := by
    have hcomp := congrArg (PMF.map fun p : List Bool × List Bool =>
        let u := (Cslib.BitString.binaryValue p.fst : ZMod (F.order d))
        HDChildWord.mk (F.encode d (pk + u • F.generator d)) p.snd)
      (hdSampleOne_eq_split tLen cLen)
    rw [PMF.map_comp] at hcomp
    refine hcomp.trans ?_
    simp only [ProbComp.sampleModNat, ProbComp.sampleBinaryNat, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      ZMod.natCast_mod]
  have hright :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          HDChildWord.mk (F.encode d (pk + u • F.generator d)) randCC) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (BitString.uniformList cLen).map fun randCC =>
          HDChildWord.mk (F.encode d (u • F.generator d)) randCC := by
    simpa only [add_comm pk] using
      F.uniform_smul_generator_add d pk (fun x =>
        (BitString.uniformList cLen).map fun randCC => HDChildWord.mk (F.encode d x) randCC)
  have hmod :
      CloseTo
        ((ProbComp.eval (ProbComp.sampleModNat tLen (F.order d))).map
          (Nat.cast : ℕ → ZMod (F.order d)))
        (PMF.uniformOfFintype (ZMod (F.order d)))
        ((F.order d : ℝ≥0) / 2 ^ tLen : ℝ≥0) := by
    refine Game.closeTo_of_advantage_decide_le fun E => ?_
    rw [← NNReal.coe_le_coe, Game.advantage_eq_nndist, coe_nndist]
    exact (Cslib.Probability.PMF.dist_map_le _ _ _).trans (by
      simpa using ProbComp.dist_map_natCast_eval_sampleModNat_le tLen (F.order d))
  rw [hleft, ← hright]
  simpa only [ENNReal.coe_div (pow_ne_zero tLen two_ne_zero), ENNReal.coe_pow,
    ENNReal.coe_ofNat] using hmod.bind_left _

private theorem distinguishingGame_bind_iid_map {α : Type} (μ : PMF α)
    (step : α → PMF HDChildWord) (word : α → List Bool) (k : ℕ) (D : List Bool → ProbComp Bool) :
    distinguishingGame
        (μ.bind fun a => (PMF.iid (step a) k).map fun ch =>
          encHDMultiChildSample ⟨word a, List.ofFn ch⟩) D =
      μ.bind fun a => (PMF.iid (step a) k).bind fun ch =>
        ProbComp.eval (D (encHDMultiChildSample ⟨word a, List.ofFn ch⟩)) := by
  rw [distinguishingGame_eq_bind]
  exact (PMF.bind_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_map _ _ _))

private theorem advantage_hdIdealPRF_ideal_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (tweakLen ccLen ℓ : ℕ → ℕ) (A : Crypto.Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n))
        (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) ≤
      (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n) := by
  rw [hdIdealPRFChildren, hdIdealChildren,
    distinguishingGame_bind_iid_map _ _ _ (ℓ n) (A n),
    distinguishingGame_bind_iid_map _ _ _ (ℓ n) (A n)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun skNat => ?_
  set d := desc n
  set pk : F.Carrier d := (skNat : ZMod (F.order d)) • F.generator d
  have hclose := CloseTo.piFin (k := ℓ n) fun _ =>
    closeTo_hdIdealOne F d pk (tweakLen n) (ccLen n)
  rw [PMF.piFin_const, PMF.piFin_const] at hclose
  have hcoe := Game.coe_advantage_bind_le_of_closeTo hclose
    (fun ch => ProbComp.eval (A n (encHDMultiChildSample ⟨F.encode d pk, List.ofFn ch⟩)))
  have hnorm :
      ((ℓ n : ℝ≥0∞) * (((F.order d : ℝ≥0) : ℝ≥0∞) / 2 ^ tweakLen n)) =
      (((ℓ n : ℝ≥0) * ((F.order d : ℝ≥0) / 2 ^ tweakLen n) : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  rw [hnorm] at hcoe
  exact ENNReal.coe_le_coe.mp hcoe

/-- Concrete multi-child unhardened unlinkability bound: the distinguishing advantage of any
`A` between `hdRealChildren` and `hdIdealChildren` is at most `hdToPRFDistinguisher`'s PRF
advantage plus `ℓ n * (F.order (desc n) / 2 ^ tweakLen n)`. -/
theorem advantage_hdMultiChild_le (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n)) (A : Crypto.Distinguisher) (n : ℕ)
    (hbound : ∀ x : F.Carrier (desc n), (F.encode (desc n) x).length ≤ bound n)
    (hlen : ∀ key query,
      query.length = (2 * bound key.length + 1) + idxLen key.length →
      (family key query).length = tweakLen key.length + ccLen key.length) :
    (Game.advantage
      (distinguishingGame
        (hdRealChildren F desc bound tweakLen idxLen ℓ family indices n) (A n))
      (distinguishingGame (hdIdealChildren F desc ccLen ℓ n) (A n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (prfRealGame (fun m => (2 * bound m + 1) + idxLen m) family
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n))
        (ProbComp.eval (prfIdealGame (fun m => (2 * bound m + 1) + idxLen m)
          (fun m => tweakLen m + ccLen m)
          (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A) n)) : ℝ) +
      ℓ n * ((F.order (desc n) : ℝ) / 2 ^ tweakLen n) := by
  refine (NNReal.coe_le_coe.mpr (Game.advantage_triangle _
    (distinguishingGame (hdIdealPRFChildren F desc tweakLen ccLen ℓ n) (A n)) _)).trans ?_
  rw [NNReal.coe_add, eval_prfRealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ family
      indices A n hbound hlen,
    eval_prfIdealGame_hdToPRF F desc bound tweakLen ccLen idxLen ℓ indices A n hbound]
  refine add_le_add le_rfl ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr
      (advantage_hdIdealPRF_ideal_le F desc tweakLen ccLen ℓ A n)

/-- Multi-child unhardened unlinkability: when `family` is a `PseudorandomFunctionOver` and the
per-step modular rounding error `ℓ n * F.order (desc n) / 2 ^ tweakLen n` is negligible,
`hdRealChildren` and `hdIdealChildren` are computationally indistinguishable. -/
theorem hdRealChildren_indistinguishable (F : PrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    (bound tweakLen ccLen idxLen ℓ : ℕ → ℕ) (family : List Bool → List Bool → List Bool)
    (indices : ∀ n, Fin (ℓ n) ↪ BitString (idxLen n))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    (hbound_pt : ComputableInPolyTime bound encUnary encUnary)
    (htweak_pt : ComputableInPolyTime tweakLen encUnary encUnary)
    (hcc_pt : ComputableInPolyTime ccLen encUnary encUnary)
    (hidx_pt : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (indices n i)) encUnary (encList encBits))
    (hbound : ∀ n (x : F.Carrier (desc n)), (F.encode (desc n) x).length ≤ bound n)
    (hfamily : PseudorandomFunctionOver
      (fun m => (2 * bound m + 1) + idxLen m) (fun m => tweakLen m + ccLen m) family)
    (hneg : Negligible fun n => (ℓ n : ℝ≥0) * ((F.order (desc n) : ℝ≥0) / 2 ^ tweakLen n)) :
    ComputationallyIndistinguishable
      (hdRealChildren F desc bound tweakLen idxLen ℓ family indices)
      (hdIdealChildren F desc ccLen ℓ) := by
  intro A hA
  have hprf := hfamily.secure
    (hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A)
    (isOraclePPT_hdToPRFDistinguisher F desc bound tweakLen ccLen idxLen ℓ indices A
      hdesc hbound_pt htweak_pt hcc_pt hidx_pt hA)
  refine negligible_of_le (hprf.add_fun hneg) fun n => ?_
  have hle := advantage_hdMultiChild_le F desc bound tweakLen ccLen idxLen ℓ family indices A n
    (hbound n) fun key query hq => hfamily.length_eq key query hq
  exact_mod_cast hle

end MultiChildPRF

end Cslib.Crypto.Protocols.HDWallet
