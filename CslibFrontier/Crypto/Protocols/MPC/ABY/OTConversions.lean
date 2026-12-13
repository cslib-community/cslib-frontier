/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY zero-communication and OT-based share conversions (`Y2B`, `B2Y`, `B2A`, `Y2A`)

Formalizes the three non-garbled-circuit conversions of the ABY framework
[DemmlerSchneiderZohner2015] (NDSS 2015, Section IV, pp. 7–8), together with ABY's preferred
interactive `Y2A = B2A ∘ Y2B` protocol:

1. **Yao-to-Boolean (`Y2B`, Section IV-A, p. 7):** zero-communication colour-bit extraction
   (`y2b`, `y2b_correct`, `y2b_decodeWord_eq` bridging to
   `Cslib.Crypto.Garbling.PointPermute.decodeWord`, `y2b_share_uniform`, and `y2bProtocol` /
   `y2bProtocol_correct` / `perfectSemiHonestPrivate_y2b` in `noOracleWorld`).
2. **Boolean-to-Yao (`B2Y`, Section IV-B, p. 7):** `k` parallel 1-out-of-2 OTs in
   `batchOTWorld k (L × Bool)` where `P₀` offers `(g.label j (b₀ j), g.label j (!(b₀ j)))` and
   `P₁` selects with `b₁ j` (`b2yBitOffer`, `b2y`, `b2y_correct`, `b2yProtocol`,
   `b2yProtocol_correct`, `perfectSemiHonestPrivate_b2y`).
3. **Boolean-to-Arithmetic (`B2A`, Section IV-E, p. 7):** `k` parallel 1-out-of-2 OTs in
   `batchOTWorld k (ZMod (2 ^ k))` where `P₀` draws masks `r : Fin k → ZMod (2 ^ k)` and offers
   `s_{j,c} = (b₀ j ⊕ c) · 2^j - r j`, `P₁` selects with `b₁ j`, and parties output
   `(∑ j, r j, ∑ j, s_{j, b₁ j})` (`b2aBitOffer`, `b2a`, `b2a_correct`, `b2aProtocol`,
   `b2aProtocol_correct`, `perfectSemiHonestPrivate_b2a`, proved for all `k : ℕ`).
   *Source note:* [DemmlerSchneiderZohner2015] Section IV-E (p. 7) swaps the `s_{i,0}` and `s_{i,1}`
   formulas in prose, whereas its own receiver equation on the following line requires
   `s_{i,c} = (⟨x⟩₀^B[i] ⊕ c) · 2^i - r_i (mod 2^k)`, which `b2aBitOffer` implements.
4. **ABY's preferred Yao-to-Arithmetic (`Y2A = B2A ∘ Y2B`, Section IV-F, p. 8):** algebraic
   composition `y2aViaB2A` (`y2aViaB2A_correct`) and the interactive OT-hybrid protocol
   `y2aViaB2AProtocol := (b2aProtocol k).mapInput (y2bLocalMap k L)` in
   `batchOTWorld k (ZMod (2 ^ k))` (`y2aViaB2AProtocol_correct`,
   `perfectSemiHonestPrivate_y2aViaB2A`).

## Scope

Protocol privacy theorems prove exact (`PerfectSemiHonestPrivate`) semi-honest joint-distribution
simulation in the ideal batched-OT hybrid `batchOTWorld` (or `noOracleWorld` for local `Y2B`) with
unrestricted simulators (no efficiency certificates and no concrete OT instantiation).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.y2b`, `Cslib.Crypto.Protocols.MPC.ABY.y2bLocalMap`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol`, `Cslib.Crypto.Protocols.MPC.ABY.y2bFunctionality`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2bSim`: zero-communication `Y2B` conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.b2yBitOffer`, `Cslib.Crypto.Protocols.MPC.ABY.b2y`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2ySchedule`, `Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.b2ySim`:
  OT-hybrid `B2Y` conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.b2aBitOffer`, `Cslib.Crypto.Protocols.MPC.ABY.b2a`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aSchedule`, `Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.b2aSim`:
  OT-hybrid `B2A` conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AFunctionality`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2ASim`: ABY's preferred `Y2A = B2A ∘ Y2B` conversion.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.y2b_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2b_decodeWord_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2b_share_uniform`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2b`: `Y2B` correctness,
  `PointPermute.decodeWord` compatibility, share uniformity, and semi-honest privacy.
* `Cslib.Crypto.Protocols.MPC.ABY.b2y_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2y`: `B2Y` correctness and exact
  semi-honest privacy in `batchOTWorld`.
* `Cslib.Crypto.Protocols.MPC.ABY.b2a_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2a`: `B2A` correctness and exact
  semi-honest privacy in `batchOTWorld` for all `k : ℕ`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2AProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2aViaB2A`: `Y2A = B2A ∘ Y2B`
  correctness and exact semi-honest privacy in `batchOTWorld` for all `k : ℕ`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Section IV (pp. 7–8).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.3.2 (Eq. 7.20, p. 640).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Section 1: Yao-to-Boolean (`Y2B`, Section IV-A) -/

/-- Zero-communication ABY `Y2B` conversion ([DemmlerSchneiderZohner2015], Section IV-A, p. 7):
`P₀` outputs its permutation bits `y.garbler.perm` and `P₁` outputs its active colour bits
`fun j => (y.active j).2`. -/
@[expose] def y2b {k : ℕ} {L : Type} (y : YShare k L) : BShare k where
  share0 := y.garbler.perm
  share1 := fun j => (y.active j).2

/-- **ABY `Y2B` Correctness**: on any valid `YShare k L` encoding `x`, the extracted Boolean
shares XOR to `x`. -/
theorem y2b_correct {k : ℕ} {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) : (y2b y).secret = x := by
  ext j
  have h := congrFun (y.secret_of_valid hv) j
  simpa [BShare.secret, y2b, YShare.secret, Garbling.decode, add_comm] using h

/-- Point-and-permute garbling compatibility: on word-encoded `(κ + 2)`-bit labels
(`BitString (κ + 1) × Bool`), `PointPermute.decodeWord` decodes `y2b`'s active labels under `P₀`'s
permutation bits to the exact Boolean secret `(y2b y).secret`. -/
theorem y2b_decodeWord_eq {k κ : ℕ} (y : YShare k (BitString (κ + 1))) :
    PointPermute.decodeWord (List.ofFn y.garbler.perm)
        (List.ofFn fun j => labelBits (y.active j)).flatten =
      some (List.ofFn (y2b y).secret) := by
  rw [PointPermute.decodeWord_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  simp [Garbling.decode, BShare.secret, y2b, add_comm]

/-- Local per-party `Y2B` colour-bit extraction map on `YaoPartyType k L`: `P₀` extracts `g.perm`
and `P₁` extracts `fun j => (act j).2`. Shared by `y2bProtocol`, `y2bFunctionality`, and
`y2aViaB2AProtocol`. -/
@[expose] def y2bLocalMap (k : ℕ) (L : Type) (i : Fin 2) (xi : YaoPartyType k L i) :
    BitString k :=
  Fin.cases (motive := fun i => YaoPartyType k L i → BitString k)
    (fun g => g.perm) (fun _ act j => (act j).2) i xi

/-- Zero-communication ABY `Y2B` protocol (`noOracleSpec`, empty schedule `[]`). -/
@[expose] def y2bProtocol (k : ℕ) (L : Type) :
    Protocol 2 noOracleSpec [] (YaoPartyType k L) (fun _ => Unit) (fun _ => BitString k) where
  sampleCoins _ := pure ()
  steps := .done fun i st => y2bLocalMap k L i st.1

/-- Deterministic ideal functionality of `y2bProtocol`: applies `y2bLocalMap` locally to each
party's Yao share component. -/
@[expose] def y2bFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (YaoPartyType k L) (fun _ => BitString k) :=
  Functionality.ofDeterministic fun x i => y2bLocalMap k L i (x i)

/-- Static coalition simulator for the zero-communication `y2bProtocol`. -/
def y2bSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (spec := noOracleSpec) ([] : Schedule 2 noOracleSpec)
      (YaoPartyType k L) (fun _ => Unit) (fun _ => BitString k) I :=
  fun xI _ => pure fun i => ⟨xI i, (), ()⟩

/-- Every execution of `y2bProtocol` on a valid `YShare k L` outputs Boolean shares XORing to `x`.
-/
theorem y2bProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : BitString k)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k L) (fun _ => Unit)
      ([] : Schedule 2 noOracleSpec) i) × (Fin 2 → BitString k)}
    (hres : res ∈ ((y2bProtocol k L).evalWith noOracleWorld
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = x := by
  rw [Protocol.evalWith_eq] at hres
  supp_cases hres [y2bProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt] with
    ⟨r, -, -, rfl⟩
  exact y2b_correct hv

/-- **Perfect Semi-Honest Privacy of ABY `Y2B`** (zero communication, `noOracleWorld`):
`y2bProtocol k L` realizes `y2bFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_y2b (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (y2bProtocol k L) noOracleWorld
      (y2bFunctionality k L) (y2bSim k L) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [Protocol.evalWith_eq]
    simp only [y2bSim, y2bProtocol, Steps.evalWith_done, ProbComp.eval_pi_pure, pmf_norm]
    rfl
  · intro x res hres
    rw [Protocol.evalWith_eq] at hres
    supp_cases hres [y2bProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt] with
      ⟨r, -, -, rfl⟩
    rfl

/-- On a uniform valid `YShare k L` encoding `x : BitString k`, both Boolean shares output by
`y2b` are individually uniformly distributed on `BitString k` and independent of `x`. -/
theorem y2b_share_uniform {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (x : BitString k) :
    (PMF.uniformOfFintype (YGarblerShare k L)).map
        (fun g => (y2b ⟨g, fun j => g.label j (x j)⟩).share0) =
      PMF.uniformOfFintype (BitString k) ∧
    (PMF.uniformOfFintype (YGarblerShare k L)).map
        (fun g => (y2b ⟨g, fun j => g.label j (x j)⟩).share1) =
      PMF.uniformOfFintype (BitString k) := by
  constructor
  · let e : YGarblerShare k L ≃ (Fin k → Bool → L) × BitString k :=
      { toFun g := (g.key, g.perm), invFun p := ⟨p.1, p.2⟩,
        left_inv _ := rfl, right_inv _ := rfl }
    have hcomp : (fun g : YGarblerShare k L => (y2b ⟨g, fun j => g.label j (x j)⟩).share0) =
        Prod.snd ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_snd]
  · let e₂ : (Fin k → L × Bool) ≃ (Fin k → L) × BitString k :=
      { toFun f := (fun j => (f j).1, fun j => (f j).2),
        invFun p j := (p.1 j, p.2 j), left_inv _ := rfl, right_inv _ := rfl }
    have hcomp : (fun g : YGarblerShare k L => (y2b ⟨g, fun j => g.label j (x j)⟩).share1) =
        Prod.snd ∘ e₂ ∘ (fun g j => g.label j (x j)) := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, activeLabels_uniform x,
      PMF.uniformOfFintype_map_equiv e₂, PMF.uniformOfFintype_prod_map_snd]

/-! ### Section 2: Boolean-to-Yao (`B2Y`, Section IV-B) -/

/-- `P₀`'s 1-out-of-2 OT offer pair on wire `j` for `B2Y` ([DemmlerSchneiderZohner2015],
Section IV-B, p. 7): on choice bit `c`, returns `g.label j (b0j + c)`. -/
@[expose] def b2yBitOffer {k : ℕ} {L : Type} (g : YGarblerShare k L) (j : Fin k)
    (b0j c : Bool) : L × Bool :=
  if c then g.label j (!b0j) else g.label j b0j

private theorem b2yBitOffer_apply {k : ℕ} {L : Type} (g : YGarblerShare k L) (j : Fin k)
    (b0j b1j : Bool) : b2yBitOffer g j b0j b1j = g.label j (b0j + b1j) := by
  cases b0j <;> cases b1j <;> rfl

/-- Algebraic ABY `B2Y` conversion ([DemmlerSchneiderZohner2015], Section IV-B, p. 7): given
Boolean shares `b` and garbler material `g`, returns the `YShare k L` produced by `k` parallel
1-out-of-2 OTs with sender offers `b2yBitOffer g j (b.share0 j)` and choice bits `b.share1`. -/
@[expose] def b2y {k : ℕ} {L : Type} (b : BShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active := batchOTAnswer (k := k) (L := L × Bool)
    (Fin.cases (fun j c => b2yBitOffer g j (b.share0 j) c) (fun _ => b.share1)) 1

/-- **ABY `B2Y` Correctness**: `b2y b g` is a valid `YShare k L` encoding `b.secret`. -/
theorem b2y_correct {k : ℕ} {L : Type} (b : BShare k) (g : YGarblerShare k L) :
    (b2y b g).Valid b.secret := fun j => b2yBitOffer_apply g j (b.share0 j) (b.share1 j)

/-- One-round `batchOTSpec k (L × Bool)` schedule for `b2yProtocol`. -/
@[expose, reducible] def b2ySchedule (k : ℕ) (L : Type) :
    Schedule 2 (batchOTSpec k (L × Bool)) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Interactive two-party ABY `B2Y` protocol in `batchOTWorld k (L × Bool)`: `P₀` samples a fresh
uniform `YGarblerShare k L` and offers `b2yBitOffer g j (b₀ j)`, while `P₁` selects with `b₁`. -/
@[expose] noncomputable def b2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Protocol 2 (batchOTSpec k (L × Bool)) (b2ySchedule k L)
      (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) where
  sampleCoins := sampleTwoPartyCoins (YGarblerShare k L)
  steps := .oracle
    (fun s st => Fin.cases
      (motive := fun s => BitString k × TwoPartyCoins (YGarblerShare k L) s →
        (batchOTSpec k (L × Bool)).Query () s)
      (fun (st : BitString k × YGarblerShare k L) j c => b2yBitOffer st.2 j (st.1 j) c)
      (fun _ st => st.1) s st)
    (.done fun i st => Fin.cases
      (motive := fun i => (BitString k × TwoPartyCoins (YGarblerShare k L) i) ×
        (Round.oracle (spec := batchOTSpec k (L × Bool)) ()
          (Function.Embedding.refl (Fin 2))).Received i → YaoPartyType k L i)
      (fun ((_, g), _) => g)
      (fun j (_, recv) => recv j.succ rfl) i st)

/-- Ideal randomized two-party `B2Y` functionality: samples a fresh uniform `YGarblerShare k L`
and delivers `(g, fun j => g.label j ((x 0 + x 1) j))`. -/
@[expose] noncomputable def b2yFunctionality (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Functionality 2 (fun _ => BitString k) (YaoPartyType k L) := fun x => do
  let g ← ProbComp.uniform (YGarblerShare k L)
  return Fin.cases g (fun _ j => g.label j ((x 0 + x 1) j))

private def b2yViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : BitString k) (yi : YaoPartyType k L i) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L))
      (b2ySchedule k L) i :=
  match i, yi with
  | 0, g =>
      { input := xi
        coins := g
        received := (Round.receivedOracleRefl (spec := batchOTSpec k (L × Bool)) (op := ()) 0 (),
          ()) }
  | 1, act =>
      { input := xi
        coins := ()
        received := (Round.receivedOracleRefl (spec := batchOTSpec k (L × Bool)) (op := ()) 1 act,
          ()) }

/-- Static coalition simulator for `b2yProtocol`: each corrupted party deterministically
reconstructs its view from its own input and output. -/
def b2ySim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (b2ySchedule k L)
      (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) I :=
  fun xI yI => pure fun i => b2yViewOfInOut k L i.val (xI i) (yI i)

private theorem evalWith_b2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → BitString k) :
    (b2yProtocol k L).evalWith (batchOTWorld k (L × Bool)) x =
      (ProbComp.eval (b2yFunctionality k L x)).map fun y =>
        (fun i => b2yViewOfInOut k L i (x i) (y i), y) := by
  rw [Protocol.evalWith_eq, b2yProtocol, eval_pi_sampleTwoPartyCoins, b2yFunctionality]
  simp only [pmf_norm, batchOTWorld, Steps.evalWith_oracle, Steps.evalWith_done,
    ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (YGarblerShare k L)).map _ =
    (PMF.uniformOfFintype (YGarblerShare k L)).map _
  refine congrArg (PMF.map · _) (funext fun g => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · match i with
    | 0 => exact PartyView.ext rfl rfl (Prod.ext (Round.deliverOracle_refl_eq _ 0) rfl)
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ((Round.deliverOracle_refl_eq _ 1).trans ?_) rfl)
      change Round.receivedOracleRefl (spec := batchOTSpec k (L × Bool)) (op := ()) 1
          (fun j => b2yBitOffer g j (x 0 j) (x 1 j)) = _
      exact congrArg (Round.receivedOracleRefl (spec := batchOTSpec k (L × Bool)) (op := ()) 1)
        (funext fun j => b2yBitOffer_apply g j (x 0 j) (x 1 j))
  · match i with
    | 0 => rfl
    | 1 => exact funext fun j => b2yBitOffer_apply g j (x 0 j) (x 1 j)

/-- Every execution of `b2yProtocol` in `batchOTWorld` outputs a valid `YShare k L` encoding
`x 0 + x 1`. -/
theorem b2yProtocol_correct (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → BitString k)
    {res : ((i : Fin 2) → PartyView (fun _ => BitString k)
      (TwoPartyCoins (YGarblerShare k L)) (b2ySchedule k L) i) ×
      ((i : Fin 2) → YaoPartyType k L i)}
    (hres : res ∈ ((b2yProtocol k L).evalWith (batchOTWorld k (L × Bool)) x).support) :
    YShare.Valid ⟨res.2 0, res.2 1⟩ (x 0 + x 1) := by
  rw [evalWith_b2yProtocol, b2yFunctionality] at hres
  supp_cases hres [ProbComp.eval_uniform] with ⟨_, ⟨g, -, rfl⟩, rfl⟩
  exact fun _ => rfl

/-- **Perfect Semi-Honest Privacy of ABY `B2Y`** in `batchOTWorld k (L × Bool)`:
`b2yProtocol k L` realizes `b2yFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_b2y (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    PerfectSemiHonestPrivate (b2yProtocol k L) (batchOTWorld k (L × Bool))
      (b2yFunctionality k L) (b2ySim k L) := by
  intro I x
  rw [Protocol.realJoint, evalWith_b2yProtocol, eval_idealJoint]
  simp only [b2ySim, pmf_norm]
  rfl

/-! ### Section 3: Boolean-to-Arithmetic (`B2A`, Section IV-E) -/

/-- `P₀`'s 1-out-of-2 OT offer on bit `j` for `B2A` ([DemmlerSchneiderZohner2015], Section IV-E,
p. 7): on choice bit `c`, returns `(b0j ⊕ c) · 2^j - rj` in `ZMod (2 ^ k)`. -/
@[expose] def b2aBitOffer (k : ℕ) (j : Fin k) (b0j : Bool) (rj : ZMod (2 ^ k))
    (c : Bool) : ZMod (2 ^ k) :=
  (if xor b0j c then (2 ^ j.val : ZMod (2 ^ k)) else 0) - rj

private theorem b2aBitOffer_apply (k : ℕ) (j : Fin k) (b0j b1j : Bool) (rj : ZMod (2 ^ k)) :
    b2aBitOffer k j b0j rj b1j =
      (if b0j + b1j then (2 ^ j.val : ZMod (2 ^ k)) else 0) - rj := by
  cases b0j <;> cases b1j <;> rfl

/-- Algebraic ABY `B2A` conversion ([DemmlerSchneiderZohner2015], Section IV-E, p. 7):
`P₀` outputs `∑ j, r j` and `P₁` outputs `∑ j, s_{j, b₁ j}` where `s_{j,c} = b2aBitOffer`. -/
@[expose] def b2a (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) : AShare k where
  share0 := ∑ j : Fin k, r j
  share1 := ∑ j : Fin k, batchOTAnswer (k := k) (L := ZMod (2 ^ k))
    (Fin.cases (fun m c => b2aBitOffer k m (b.share0 m) (r m) c) (fun _ => b.share1)) 1 j

/-- **ABY `B2A` Correctness**: for every `k : ℕ`, Boolean share `b : BShare k`, and mask vector
`r : Fin k → ZMod (2 ^ k)`, `(b2a k b r).secret = BitString.equivZModPow2 k b.secret`. -/
theorem b2a_correct (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) :
    (b2a k b r).secret = BitString.equivZModPow2 k b.secret := by
  change ∑ j : Fin k, r j + ∑ j : Fin k, b2aBitOffer k j (b.share0 j) (r j) (b.share1 j) = _
  simp only [b2aBitOffer_apply, Finset.sum_sub_distrib, add_sub_cancel,
    BitString.equivZModPow2_eq_sum, BShare.secret, Pi.add_apply]

/-- One-round `batchOTSpec k (ZMod (2 ^ k))` schedule for `b2aProtocol`. -/
@[expose, reducible] def b2aSchedule (k : ℕ) : Schedule 2 (batchOTSpec k (ZMod (2 ^ k))) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

/-- Interactive two-party ABY `B2A` protocol in `batchOTWorld k (ZMod (2 ^ k))`: `P₀` samples
uniform per-bit masks `r : Fin k → ZMod (2 ^ k)` and offers `b2aBitOffer k j (b₀ j) (r j)`, `P₁`
selects with `b₁`, and the parties output `(∑ j, r j, ∑ j, t j)`. -/
@[expose] noncomputable def b2aProtocol (k : ℕ) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (b2aSchedule k)
      (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) where
  sampleCoins := sampleTwoPartyCoins (Fin k → ZMod (2 ^ k))
  steps := .oracle
    (fun s st => Fin.cases
      (motive := fun s => BitString k × TwoPartyCoins (Fin k → ZMod (2 ^ k)) s →
        (batchOTSpec k (ZMod (2 ^ k))).Query () s)
      (fun (st : BitString k × (Fin k → ZMod (2 ^ k))) j c =>
        b2aBitOffer k j (st.1 j) (st.2 j) c)
      (fun _ st => st.1) s st)
    (.done fun i st => Fin.cases
      (motive := fun i => (BitString k × TwoPartyCoins (Fin k → ZMod (2 ^ k)) i) ×
        (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
          (Function.Embedding.refl (Fin 2))).Received i → ZMod (2 ^ k))
      (fun ((_, r), _) => ∑ j : Fin k, r j)
      (fun j (_, recv) => ∑ m : Fin k, recv j.succ rfl m) i st)

/-- Ideal randomized two-party `B2A` functionality: outputs fresh uniform two-party additive shares
of `BitString.equivZModPow2 k (x 0 + x 1)` in `ZMod (2 ^ k)`. -/
@[expose] noncomputable def b2aFunctionality (k : ℕ) :
    Functionality 2 (fun _ => BitString k) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (BitString.equivZModPow2 k (x 0 + x 1))

private def b2aView0 (k : ℕ) (b0 : BitString k) (r : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) 0 where
  input := b0
  coins := r
  received := (Round.receivedOracleRefl (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ()) 0 (), ())

private def b2aView1 (k : ℕ) (b1 : BitString k) (t : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) 1 where
  input := b1
  coins := ()
  received := (Round.receivedOracleRefl (spec := batchOTSpec k (ZMod (2 ^ k))) (op := ()) 1 t, ())

private def b2aRealView (k : ℕ) (x : Fin 2 → BitString k)
    (r : Fin k → ZMod (2 ^ k)) (i : Fin 2) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i :=
  match i with
  | 0 => b2aView0 k (x 0) r
  | 1 => b2aView1 k (x 1) (fun j => b2aBitOffer k j (x 0 j) (r j) (x 1 j))

private def b2aRealOut (k : ℕ) (x : Fin 2 → BitString k) (r : Fin k → ZMod (2 ^ k)) :
    Fin 2 → ZMod (2 ^ k) :=
  Fin.cases (∑ j : Fin k, r j)
    (fun _ => ∑ j : Fin k, b2aBitOffer k j (x 0 j) (r j) (x 1 j))

private theorem evalWith_b2aProtocol (k : ℕ) (x : Fin 2 → BitString k) :
    (b2aProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x =
      (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map fun r =>
        (b2aRealView k x r, b2aRealOut k x r) := by
  rw [Protocol.evalWith_eq, b2aProtocol, eval_pi_sampleTwoPartyCoins]
  simp only [pmf_norm, batchOTWorld, Steps.evalWith_oracle, Steps.evalWith_done]
  change (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map _ =
    (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map _
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · match i with
    | 0 => exact PartyView.ext rfl rfl (Prod.ext (Round.deliverOracle_refl_eq _ 0) rfl)
    | 1 => exact PartyView.ext rfl rfl (Prod.ext (Round.deliverOracle_refl_eq _ 1) rfl)
  · match i with | 0 => rfl | 1 => rfl

/-- Every execution of `b2aProtocol k` in `batchOTWorld k (ZMod (2 ^ k))` outputs additive shares
summing to `BitString.equivZModPow2 k (x 0 + x 1)`. -/
theorem b2aProtocol_correct (k : ℕ) (x : Fin 2 → BitString k)
    {res : ((i : Fin 2) → PartyView (fun _ => BitString k)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i) × (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((b2aProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x).support) :
    res.2 0 + res.2 1 = BitString.equivZModPow2 k (x 0 + x 1) := by
  rw [evalWith_b2aProtocol] at hres
  supp_cases hres with ⟨r, -, rfl⟩
  exact b2a_correct k ⟨x 0, x 1⟩ r

/-- Static coalition simulator for `b2aProtocol k`:
- If `k = 0`, all shares and transcripts are unique (`Fin 0` / `ZMod 1`).
- If `0 ∈ I` (covering `{0}` and `{0, 1}`), samples uniform `r : Fin k → ZMod (2 ^ k)` summing to
  `y₀` via `ProbComp.sampleAdditiveShares k y₀`, reconstructing `P₀`'s coins and (when `1 ∈ I`)
  `P₁`'s OT outputs from `b₀, b₁, r`.
- If `I = {1}`, samples uniform `t : Fin k → ZMod (2 ^ k)` summing to `y₁` via
  `ProbComp.sampleAdditiveShares k y₁`. -/
noncomputable def b2aSim (k : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (b2aSchedule k)
      (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I :=
  fun xI yI =>
    if hk : k = 0 then
      pure fun i =>
        match i.val with
        | 0 => b2aView0 k (xI i) (fun j => (hk ▸ j).elim0)
        | 1 => b2aView1 k (xI i) (fun j => (hk ▸ j).elim0)
    else
      have : NeZero k := ⟨hk⟩
      if h0 : (0 : Fin 2) ∈ I then do
        let r ← ProbComp.sampleAdditiveShares k (yI ⟨0, h0⟩)
        return fun i =>
          match hi : i.val with
          | 0 => b2aView0 k (xI ⟨0, h0⟩) r
          | 1 =>
            have h1 : (1 : Fin 2) ∈ I := hi ▸ i.property
            b2aView1 k (xI ⟨1, h1⟩)
              (fun j => b2aBitOffer k j (xI ⟨0, h0⟩ j) (r j) (xI ⟨1, h1⟩ j))
      else if h1 : (1 : Fin 2) ∈ I then do
        let t ← ProbComp.sampleAdditiveShares k (yI ⟨1, h1⟩)
        return fun i =>
          match hi : i.val with
          | 0 => (h0 (hi ▸ i.property)).elim
          | 1 => b2aView1 k (xI ⟨1, h1⟩) t
      else
        pure fun i =>
          match hi : i.val with
          | 0 => (h0 (hi ▸ i.property)).elim
          | 1 => (h1 (hi ▸ i.property)).elim

private theorem b2aRealOut_eq_finCases (k : ℕ) (x : Fin 2 → BitString k)
    (r : Fin k → ZMod (2 ^ k)) :
    b2aRealOut k x r =
      Fin.cases (∑ j : Fin k, r j)
        (fun _ => BitString.equivZModPow2 k (x 0 + x 1) - ∑ j : Fin k, r j) := by
  have hsum : b2aRealOut k x r 0 + b2aRealOut k x r 1 = BitString.equivZModPow2 k (x 0 + x 1) :=
    b2a_correct k ⟨x 0, x 1⟩ r
  ext i
  fin_cases i
  · rfl
  · change b2aRealOut k x r 1 = BitString.equivZModPow2 k (x 0 + x 1) - ∑ j : Fin k, r j
    have h0 : b2aRealOut k x r 0 = ∑ j : Fin k, r j := rfl
    rw [← h0, ← hsum, add_sub_cancel_left]

private theorem bind_sampleAdditiveShares_pure {k : ℕ} [NeZero k] {α : Type*}
    (f : (Fin k → ZMod (2 ^ k)) → ZMod (2 ^ k) → α) :
    ((PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k u)).bind fun r => PMF.pure (f r u)) =
    (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map fun r => f r (∑ j : Fin k, r j) := by
  have hpi := ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares k (G := ZMod (2 ^ k))
  simp only [ProbComp.eval_uniform] at hpi
  have h := congrArg (PMF.map fun p => f p.1 p.2) hpi
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  exact h.symm

/-- **Perfect Semi-Honest Privacy of ABY `B2A`** in `batchOTWorld k (ZMod (2 ^ k))`:
for every `k : ℕ`, `b2aProtocol k` realizes `b2aFunctionality k` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_b2a (k : ℕ) :
    PerfectSemiHonestPrivate (b2aProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (b2aFunctionality k) (b2aSim k) := by
  intro I x
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (2 ^ 0)) := show Subsingleton (ZMod 1) from inferInstance
    have : Subsingleton (((i : I) → PartyView (fun _ => BitString 0)
        (TwoPartyCoins (Fin 0 → ZMod (2 ^ 0))) (b2aSchedule 0) i.val) ×
        (Fin 2 → ZMod (2 ^ 0))) := ⟨fun p q => Prod.ext (funext fun ⟨i, _⟩ => match i with
      | 0 => PartyView.ext (funext fun j => j.elim0) (funext fun j => j.elim0)
          (Prod.ext (Round.received_oracle_ext fun s hs => match s with
            | 0 => rfl | 1 => by simp at hs) rfl)
      | 1 => PartyView.ext (funext fun j => j.elim0) rfl
          (Prod.ext (Round.received_oracle_ext fun s hs => match s with
            | 0 => by simp at hs | 1 => funext fun j => j.elim0) rfl))
      (funext fun _ => Subsingleton.elim _ _)⟩
    exact Cslib.Probability.PMF.eq_of_subsingleton _ _
  have : NeZero k := ⟨hk⟩
  set target : ZMod (2 ^ k) := BitString.equivZModPow2 k (x 0 + x 1)
  set d : Fin k → ZMod (2 ^ k) := fun j =>
    if (x 0 + x 1) j then (2 ^ j.val : ZMod (2 ^ k)) else 0
  let outOf : ZMod (2 ^ k) → Fin 2 → ZMod (2 ^ k) := fun u => Fin.cases u (fun _ => target - u)
  rw [Protocol.realJoint, evalWith_b2aProtocol, PMF.map_comp, eval_idealJoint,
    b2aFunctionality, ProbComp.eval_sampleAdditiveShares_two target, PMF.bind_map]
  by_cases h0 : (0 : Fin 2) ∈ I
  · simp only [b2aSim, dite_eq_right hk, dite_eq_left h0, pmf_norm]
    refine (Eq.trans ?_ (bind_sampleAdditiveShares_pure
      (fun r u => (I.restrict (b2aRealView k x r), outOf u)))).trans
      (congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (b2aRealOut_eq_finCases k x r).symm))
    exact congrArg _ (funext fun u₀ => congrArg _ (funext fun r => congrArg PMF.pure
      (Prod.ext (funext fun ⟨i, _⟩ => match i with | 0 => rfl | 1 => rfl) rfl)))
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [b2aSim, dite_eq_right hk, dite_eq_right h0, dite_eq_left h1, pmf_norm]
      let view1 : (Fin k → ZMod (2 ^ k)) → (i : I) → PartyView (fun _ => BitString k)
          (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i.val :=
        fun t i => match hi : i.val with
          | 0 => (h0 (hi ▸ i.property)).elim | 1 => b2aView1 k (x 1) t
      trans (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map
          (fun t => (view1 t, outOf (target - ∑ j : Fin k, t j)))
      · rw [← bind_sampleAdditiveShares_pure (fun t v => (view1 t, outOf (target - v)))]
        relabel_uniform (Equiv.subLeft target) with v
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
        rfl
      relabel_uniform (Equiv.subLeft d) with r
      refine Prod.ext (funext fun ⟨i, hi⟩ => match i with
        | 0 => (h0 hi).elim
        | 1 => congrArg (b2aView1 k (x 1)) (funext fun j => by
            simp only [b2aBitOffer_apply, Equiv.subLeft_apply, Pi.sub_apply, d, Pi.add_apply,
              sub_sub_cancel])) ?_
      rw [b2aRealOut_eq_finCases]
      simp only [outOf, Prod.map, id_eq, Equiv.subLeft_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, d, ← BitString.equivZModPow2_eq_sum, target, sub_sub_cancel]
    · simp only [b2aSim, dite_eq_right hk, dite_eq_right h0, dite_eq_right h1, pmf_norm]
      have hempty : ∀ i : I, False := fun ⟨i, hi⟩ => match i with | 0 => h0 hi | 1 => h1 hi
      have hconst := bind_sampleAdditiveShares_pure (k := k)
        (fun _ u => (I.restrict (b2aRealView k x (fun _ => 0)), outOf u))
      simp only [PMF.bind_const] at hconst
      refine (Eq.trans ?_ hconst).trans (congrArg (PMF.map · _) (funext fun r =>
        Prod.ext (funext fun i => (hempty i).elim) (b2aRealOut_eq_finCases k x r).symm))
      exact congrArg _ (funext fun u₀ => congrArg PMF.pure
        (Prod.ext (funext fun i => (hempty i).elim) rfl))

/-! ### Section 4: ABY's Preferred Yao-to-Arithmetic (`Y2A = B2A ∘ Y2B`, Section IV-F) -/

/-- ABY's preferred Yao-to-Arithmetic conversion ([DemmlerSchneiderZohner2015], Section IV-F,
p. 8): zero-communication `y2b` followed by OT-based `b2a`. -/
@[expose] def y2aViaB2A (k : ℕ) {L : Type} (y : YShare k L) (r : Fin k → ZMod (2 ^ k)) :
    AShare k :=
  b2a k (y2b y) r

/-- **ABY `Y2A` (`B2A ∘ Y2B`) Correctness**: on any valid `YShare k L` encoding `x`,
`(y2aViaB2A k y r).secret = BitString.equivZModPow2 k x`. -/
theorem y2aViaB2A_correct (k : ℕ) {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) (r : Fin k → ZMod (2 ^ k)) :
    (y2aViaB2A k y r).secret = BitString.equivZModPow2 k x := by
  rw [y2aViaB2A, b2a_correct, y2b_correct hv]

/-- Interactive ABY `Y2A = B2A ∘ Y2B` protocol in `batchOTWorld k (ZMod (2 ^ k))`
([DemmlerSchneiderZohner2015], Section IV-F, p. 8): each party locally extracts its Boolean share
via `y2bLocalMap k L` and executes `b2aProtocol k`. -/
@[expose] noncomputable def y2aViaB2AProtocol (k : ℕ) (L : Type) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (b2aSchedule k)
      (YaoPartyType k L) (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) :=
  (b2aProtocol k).mapInput (y2bLocalMap k L)

/-- Ideal randomized `Y2A = B2A ∘ Y2B` functionality: outputs fresh uniform two-party additive
shares of `BitString.equivZModPow2 k (y2bLocalMap k L 0 (x 0) + y2bLocalMap k L 1 (x 1))`
(which equals `BitString.equivZModPow2 k s` on any valid `YShare` encoding `s`). -/
@[expose] noncomputable def y2aViaB2AFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (YaoPartyType k L) (fun _ => ZMod (2 ^ k)) :=
  fun x => b2aFunctionality k (fun i => y2bLocalMap k L i (x i))

/-- Static coalition simulator for `y2aViaB2AProtocol`. -/
noncomputable def y2aViaB2ASim (k : ℕ) (L : Type) :
    (I : Finset (Fin 2)) →
      CoalitionSimulator (b2aSchedule k) (YaoPartyType k L)
        (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I :=
  mapInputSim (y2bLocalMap k L) (b2aSim k)

/-- **Perfect Semi-Honest Privacy of ABY `Y2A = B2A ∘ Y2B`** in `batchOTWorld k (ZMod (2 ^ k))`:
for every `k : ℕ`, `y2aViaB2AProtocol k L` realizes `y2aViaB2AFunctionality k L` with exact
distribution equality against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_y2aViaB2A (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (y2aViaB2AProtocol k L) (batchOTWorld k (ZMod (2 ^ k)))
      (y2aViaB2AFunctionality k L) (y2aViaB2ASim k L) :=
  (perfectSemiHonestPrivate_b2a k).mapInput (enc := y2bLocalMap k L)

/-- Every execution of `y2aViaB2AProtocol k L` on a valid `YShare k L` encoding `x` outputs
additive shares summing to `BitString.equivZModPow2 k x`. -/
theorem y2aViaB2AProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : BitString k)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k L)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i) × (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((y2aViaB2AProtocol k L).evalWith (batchOTWorld k (ZMod (2 ^ k)))
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = BitString.equivZModPow2 k x := by
  rcases res with ⟨views, out⟩
  have hpriv := perfectSemiHonestPrivate_y2aViaB2A k L ∅ (Fin.cases y.garbler (fun _ => y.active))
  have hmem : out ∈ (((y2aViaB2AProtocol k L).realJoint (batchOTWorld k (ZMod (2 ^ k))) ∅
      (Fin.cases y.garbler (fun _ => y.active))).map Prod.snd).support := by
    rw [Protocol.realJoint, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(views, out), hres, rfl⟩
  rw [← hpriv, eval_idealJoint, PMF.map_bind] at hmem
  supp_cases hmem [y2aViaB2AFunctionality, b2aFunctionality,
    ProbComp.eval_sampleAdditiveShares_two, pmf_norm] with ⟨u, -, _, -, rfl⟩
  change u + (BitString.equivZModPow2 k (y2b y).secret - u) = BitString.equivZModPow2 k x
  rw [add_sub_cancel, y2b_correct hv]

end Cslib.Crypto.Protocols.MPC.ABY
