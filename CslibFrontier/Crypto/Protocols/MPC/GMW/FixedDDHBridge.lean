/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap

/-!
# Exact Disintegration Bridge Between Fixed-Group and Fair-Coin DDH-GMW Reductions

Connects the three fixed-group `ZMod q`-coin DDH-OT composition reductions in
`CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH` (`roundEnvToFixedDDHDistinguisher`,
`fixedDDHOTRoundEnvProg`, and `fixedDDHOTHybridDistinguisher`; tracked under #1212 and #5293) to
their certified uniform strict-PPT fair-coin counterparts in
`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb` and
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH`
(`PrimeOrderGroupFamily.roundEnvToDDHDistinguisher`, `ddhOTProbRoundEnvProg`, and
`ddhOTProbHybridDistinguisher`).

Instantiating each fixed-group reduction's `sampleExp` parameter with the `PrimeOrderGroupFamily`
residue law `(Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d` and disintegrating every
visible `ZMod (F.order d)` coin back to raw `(n + |encNat (F.order d)|)`-bit strings via
`F.condSampleExpBits` (`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Family`) yields exact pointwise
PMF equalities across every DDH triple `(u, v, w)` (hence across both `ddhRealGame` and
`ddhRandomGame`), and an exact dyadic-index scaling identity between `ddhOTProbHybridDistinguisher`
and `fixedDDHOTHybridDistinguisher`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.toFixedDDHOTRoundEnv`: lifts a fair-coin DDH-OT round environment to
  a `ZMod (F.order d)`-coin round environment by conditionally sampling raw bit-string coins on
  each challenge's guessing stage.
* `Cslib.Crypto.Protocols.MPC.liftDDHOTComposedDistinguisher`: lifts a fair-coin composed
  distinguisher to a `ZMod (F.order d)`-coin composed distinguisher by conditionally sampling raw
  bit-string subcoins on every OT round.

## Main results

* `Cslib.Crypto.Protocols.MPC.eval_roundEnvToDDHDistinguisher_eq_fixed`: pointwise PMF equality
  between `F.roundEnvToDDHDistinguisher` and `roundEnvToFixedDDHDistinguisher`.
* `Cslib.Crypto.Protocols.MPC.eval_roundEnvToDDHDistinguisher_ddhOTProbRoundEnvProg_eq_fixed`:
  pointwise PMF equality between `F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg …)` and
  `roundEnvToFixedDDHDistinguisher (fixedDDHOTRoundEnvProg …)`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition

/-! ### Conditional bit-string lifting on DDH-OT coins and subcoins -/

/-- Lift a five-exponent `ZMod (F.order d)` sender coin tuple to five raw fair-coin bit strings by
drawing each coordinate conditionally from `F.condSampleExpBits n d`. -/
private noncomputable def liftDDHOTSenderCoins (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (c₀ : DDHOTSenderCoins (F.order d)) : ProbComp DDHOTSenderBitCoins := do
  let exp ← F.condSampleExpBits n d c₀.exponent
  let r₀ ← F.condSampleExpBits n d c₀.coinR₀
  let s₀ ← F.condSampleExpBits n d c₀.coinS₀
  let r₁ ← F.condSampleExpBits n d c₀.coinR₁
  let s₁ ← F.condSampleExpBits n d c₀.coinS₁
  return ⟨exp, r₀, s₀, r₁, s₁⟩

/-- Lift a coalition `J ⊆ Fin 2` of `ZMod (F.order d)` DDH-OT coins to raw bit-string coins. -/
private noncomputable def liftDDHOTCoalitionCoins (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) (c : (s : J) → DDHOTCoins (F.order d) s.val) :
    ProbComp ((s : J) → TwoPartyFamily DDHOTSenderBitCoins (List Bool) s.val) := do
  let c0 : (h0 : (0 : Fin 2) ∈ J) → DDHOTSenderBitCoins ←
    if h0 : (0 : Fin 2) ∈ J then
      (fun v _ => v) <$> liftDDHOTSenderCoins F n d (c ⟨0, h0⟩)
    else pure fun h' => (h0 h').elim
  let c1 : (h1 : (1 : Fin 2) ∈ J) → List Bool ←
    if h1 : (1 : Fin 2) ∈ J then
      (fun v _ => v) <$> F.condSampleExpBits n d (c ⟨1, h1⟩)
    else pure fun h' => (h1 h').elim
  return fun s => match s with
    | ⟨⟨0, _⟩, hs⟩ => c0 hs
    | ⟨⟨1, _⟩, hs⟩ => c1 hs

/-- Lift a coalition's DDH-OT views and outputs from `ZMod (F.order d)` coins to raw bit-string
coins, leaving all inputs, transcripts, and outputs unchanged. -/
private noncomputable def liftDDHOTJoint (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2))
    (r : ((s : J) → PartyView (OTIn (F.Carrier d)) (DDHOTCoins (F.order d))
        (ddhOTSchedule (F.Carrier d)) s) × ((s : Fin 2) → OTOut (F.Carrier d) s)) :
    ProbComp (((s : J) → PartyView (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s)) :=
  (fun lifted => (fun s => ⟨(r.1 s).input, lifted s, (r.1 s).received⟩, r.2)) <$>
    liftDDHOTCoalitionCoins F n d J (fun s => (r.1 s).coins)

/-- Lift a fair-coin DDH-OT round environment to a `ZMod (F.order d)`-coin round environment by
wrapping each challenge's guessing stage with conditional bit-string coin lifting. -/
noncomputable def toFixedDDHOTRoundEnv (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)))) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoins (F.order d))) :=
  Sum.map id (fun c =>
    { op := c.op
      coalition := c.coalition
      query := c.query
      guess := fun r => liftDDHOTJoint F n d c.coalition r >>= c.guess }) <$> E

/-- Lift the `ZMod (F.order d)` subcoins of a single embedded OT round to raw bit-string
subcoins. -/
private noncomputable def liftDDHOTRoundCoins (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (parties : Fin 2 ↪ Fin m) (I : Finset (Fin m))
    (rc : (i : I) → (s : Fin 2) → (parties s = i.val) → DDHOTCoins (F.order d) s) :
    ProbComp ((i : I) → (s : Fin 2) → (parties s = i.val) →
      TwoPartyFamily DDHOTSenderBitCoins (List Bool) s) :=
  pushTupleRestrict parties I <$>
    liftDDHOTCoalitionCoins F n d (subCoalition parties I)
      (fun s => rc ⟨parties s.val, mem_subCoalition.mp s.property⟩ s.val rfl)

/-- Lift all OT-round `ZMod (F.order d)` subcoins of coalition `I` across schedule `sc₁` to raw
bit-string subcoins. -/
private noncomputable def liftDDHOTSubCoins (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (I : Finset (Fin m)) :
    (sc₁ : Schedule m (otSpec (F.Carrier d))) →
    ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoins (F.order d)) sc₁ i.val) →
    ProbComp ((i : I) → Schedule.SubCoins
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)) sc₁ i.val)
  | [], _ => pure fun _ => ()
  | .message _ _ _ :: rest, sc => liftDDHOTSubCoins F n d I rest sc
  | .oracle _ parties :: rest, sc => do
    let head ← liftDDHOTRoundCoins F n d parties I (fun i => (sc i).1)
    let tail ← liftDDHOTSubCoins F n d I rest (fun i => (sc i).2)
    return fun i => (head i, tail i)

/-- Pull back a subcoin-level fair-coin distinguisher along `liftDDHOTSubCoins`. -/
private noncomputable def pullbackSubDist (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) {Out : Fin m → Type} (sc₁ : Schedule m (otSpec (F.Carrier d)))
    (D : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          sc₁ i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoins (F.order d)) sc₁ i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool :=
  fun res => do
    let sc' ← liftDDHOTSubCoins F n d I sc₁ (fun i => (res.1 i).1)
    D (fun i => (sc' i, (res.1 i).2), res.2)

/-- Lift a fair-coin composed distinguisher `D` to a `ZMod (F.order d)`-coin composed distinguisher
by conditionally sampling raw bit-string subcoins on every OT round of `sc₁`. -/
noncomputable def liftDDHOTComposedDistinguisher (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (sc₁ : Schedule m (otSpec (F.Carrier d))) {In Coins₁ Out : Fin m → Type}
    (I : Finset (Fin m))
    (D : ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins (F.order d)) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool :=
  fun res => do
    let sc' ← liftDDHOTSubCoins F n d I sc₁ (fun i => (res.1 i).coins.2)
    D (fun i => ⟨(res.1 i).input, ((res.1 i).coins.1, sc' i), (res.1 i).received⟩, res.2)

/-! ### Exact single-round disintegration lemmas -/

private theorem eval_expSample_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) =
      (ProbComp.eval (F.sampleExpBits n d)).map
        (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) := by
  rw [ProbComp.eval_map, F.eval_map_binaryValue_sampleExpBits n d]

private theorem bind_expS_condSampleExpBits (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {δ : Type} (g : List Bool → ZMod (F.order d) → PMF δ) :
    (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)).bind
      (fun a => (ProbComp.eval (F.condSampleExpBits n d a)).bind fun bs => g bs a) =
    (ProbComp.eval (F.sampleExpBits n d)).bind fun bs =>
      g bs (BitString.binaryValue bs : ZMod (F.order d)) := by
  simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_apply] using
    F.bind_sampleExp_condSampleExpBits n d g

private theorem bind_sampleDDHOTSenderCoinsWith_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {γ : Type} (f : DDHOTSenderCoins (F.order d) → PMF γ) :
    (ProbComp.eval (sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind f =
      (ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun bs =>
        f (bs.toSenderCoins (F.order d)) := by
  simp only [sampleDDHOTSenderCoinsWith, PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins,
    DDHOTSenderBitCoins.toSenderCoins, ProbComp.eval_bind, eval_expSample_eq, PMF.bind_map,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, Function.comp_apply]

private theorem bind_sampleExp_liftDDHOTSenderCoins (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {γ : Type}
    (f : DDHOTSenderBitCoins → DDHOTSenderCoins (F.order d) → PMF γ) :
    (ProbComp.eval (sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind (fun c₀ =>
      (ProbComp.eval (liftDDHOTSenderCoins F n d c₀)).bind fun bs => f bs c₀) =
    (ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun bs =>
      f bs (bs.toSenderCoins (F.order d)) := by
  let expS : ProbComp (ZMod (F.order d)) := (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d
  change (ProbComp.eval (sampleDDHOTSenderCoinsWith expS)).bind (fun c₀ =>
      (ProbComp.eval (liftDDHOTSenderCoins F n d c₀)).bind fun bs => f bs c₀) = _
  simp only [sampleDDHOTSenderCoinsWith, liftDDHOTSenderCoins,
    PrimeOrderGroupFamily.sampleDDHOTSenderBitCoins, DDHOTSenderBitCoins.toSenderCoins,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  have hswap : ∀ a : ZMod (F.order d),
      ((ProbComp.eval expS).bind fun a₁ =>
        (ProbComp.eval expS).bind fun a₂ =>
          (ProbComp.eval expS).bind fun a₃ =>
            (ProbComp.eval expS).bind fun a₄ =>
              (ProbComp.eval (F.condSampleExpBits n d a)).bind fun exp =>
                (ProbComp.eval (F.condSampleExpBits n d a₁)).bind fun r₀ =>
                  (ProbComp.eval (F.condSampleExpBits n d a₂)).bind fun s₀ =>
                    (ProbComp.eval (F.condSampleExpBits n d a₃)).bind fun r₁ =>
                      (ProbComp.eval (F.condSampleExpBits n d a₄)).bind fun s₁ =>
                        f ⟨exp, r₀, s₀, r₁, s₁⟩ ⟨a, a₁, a₂, a₃, a₄⟩) =
      (ProbComp.eval (F.condSampleExpBits n d a)).bind fun exp =>
        (ProbComp.eval expS).bind fun a₁ =>
          (ProbComp.eval (F.condSampleExpBits n d a₁)).bind fun r₀ =>
            (ProbComp.eval expS).bind fun a₂ =>
              (ProbComp.eval (F.condSampleExpBits n d a₂)).bind fun s₀ =>
                (ProbComp.eval expS).bind fun a₃ =>
                  (ProbComp.eval (F.condSampleExpBits n d a₃)).bind fun r₁ =>
                    (ProbComp.eval expS).bind fun a₄ =>
                      (ProbComp.eval (F.condSampleExpBits n d a₄)).bind fun s₁ =>
                        f ⟨exp, r₀, s₀, r₁, s₁⟩ ⟨a, a₁, a₂, a₃, a₄⟩ := fun a => by
    pmf_swap
  simp only [hswap]
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun exp => ?_)
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun s₀ => ?_)
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun r₁ => ?_)
  rw [bind_expS_condSampleExpBits]

private theorem eval_liftDDHOTJoint_empty (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (r : ((s : (∅ : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d)) (DDHOTCoins (F.order d))
        (ddhOTSchedule (F.Carrier d)) s) × ((s : Fin 2) → OTOut (F.Carrier d) s)) :
    ProbComp.eval (liftDDHOTJoint F n d ∅ r) =
      PMF.pure (fun s : (∅ : Finset (Fin 2)) => False.elim (Finset.notMem_empty s.val s.property),
        r.2) := by
  simp only [liftDDHOTJoint, liftDDHOTCoalitionCoins, Finset.notMem_empty, ↓reduceDIte, pmf_norm]
  congr 1
  exact Prod.ext (funext fun s => False.elim (Finset.notMem_empty s.val s.property)) rfl

private theorem eval_liftDDHOTJoint_sender (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (r : ((s : ({0} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d)) (DDHOTCoins (F.order d))
        (ddhOTSchedule (F.Carrier d)) s) × ((s : Fin 2) → OTOut (F.Carrier d) s)) :
    ProbComp.eval (liftDDHOTJoint F n d {0} r) =
      (ProbComp.eval (liftDDHOTSenderCoins F n d (r.1 ⟨0, Finset.mem_singleton_self 0⟩).coins)).bind
        fun c₀ =>
          PMF.pure (singletonView ⟨(r.1 ⟨0, Finset.mem_singleton_self 0⟩).input, c₀,
            (r.1 ⟨0, Finset.mem_singleton_self 0⟩).received⟩, r.2) := by
  simp only [liftDDHOTJoint, liftDDHOTCoalitionCoins, Finset.mem_singleton, ↓reduceDIte,
    show (1 : Fin 2) ≠ 0 by decide, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₀ => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun ⟨s, hs⟩ => ?_) rfl
  obtain rfl : s = 0 := Finset.mem_singleton.mp hs
  rfl

private theorem eval_liftDDHOTJoint_receiver (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (r : ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d)) (DDHOTCoins (F.order d))
        (ddhOTSchedule (F.Carrier d)) s) × ((s : Fin 2) → OTOut (F.Carrier d) s)) :
    ProbComp.eval (liftDDHOTJoint F n d {1} r) =
      (ProbComp.eval (F.condSampleExpBits n d (r.1 ⟨1, Finset.mem_singleton_self 1⟩).coins)).bind
        fun bBits =>
          PMF.pure (singletonView ⟨(r.1 ⟨1, Finset.mem_singleton_self 1⟩).input, bBits,
            (r.1 ⟨1, Finset.mem_singleton_self 1⟩).received⟩, r.2) := by
  simp only [liftDDHOTJoint, liftDDHOTCoalitionCoins, Finset.mem_singleton, ↓reduceDIte,
    show (0 : Fin 2) ≠ 1 by decide, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun bBits => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun ⟨s, hs⟩ => ?_) rfl
  obtain rfl : s = 1 := Finset.mem_singleton.mp hs
  rfl

private theorem eval_liftDDHOTJoint_univ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (r : ((s : (Finset.univ : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
        (DDHOTCoins (F.order d)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s)) :
    ProbComp.eval (liftDDHOTJoint F n d Finset.univ r) =
      (ProbComp.eval (liftDDHOTSenderCoins F n d (r.1 ⟨0, Finset.mem_univ 0⟩).coins)).bind
        fun c₀ =>
          (ProbComp.eval (F.condSampleExpBits n d (r.1 ⟨1, Finset.mem_univ 1⟩).coins)).bind
            fun bBits =>
              PMF.pure (fun s : (Finset.univ : Finset (Fin 2)) => match s with
                | ⟨⟨0, _⟩, hs⟩ => ⟨(r.1 ⟨0, hs⟩).input, c₀, (r.1 ⟨0, hs⟩).received⟩
                | ⟨⟨1, _⟩, hs⟩ => ⟨(r.1 ⟨1, hs⟩).input, bBits, (r.1 ⟨1, hs⟩).received⟩, r.2) := by
  simp only [liftDDHOTJoint, liftDDHOTCoalitionCoins, Finset.mem_univ, ↓reduceDIte, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₀ => congrArg (PMF.bind _) (funext fun bBits =>
    congrArg PMF.pure ?_))
  refine Prod.ext (funext fun ⟨s, hs⟩ => ?_) rfl
  fin_cases s <;> rfl

private theorem eval_ddhOTReduction_liftDDHOTJoint (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (q : (s : Fin 2) → OTIn (F.Carrier d) s)
    (D : ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s) → ProbComp Bool)
    (u v w : F.Carrier d) :
    ProbComp.eval (ddhOTReduction (F.generator d) (F.order d) q
        (fun r => liftDDHOTJoint F n d {1} r >>= D)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) =
      ProbComp.eval (F.ddhOTProbReduction n d q D u v w) := by
  let expS : ProbComp (ZMod (F.order d)) := (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d
  change ProbComp.eval (ddhOTReduction (F.generator d) (F.order d) q
      (fun r => liftDDHOTJoint F n d {1} r >>= D) expS u v w) = _
  simp only [ddhOTReduction, ddhOTReductionOf, ddhOTReductionWithCoinsOf,
    PrimeOrderGroupFamily.ddhOTProbReduction, ProbComp.eval_bind, eval_liftDDHOTJoint_receiver,
    PMF.bind_bind, PMF.pure_bind, singletonView, ddhOTReceiverViewWith]
  conv_lhs =>
    arg 2; ext b
    arg 2; ext r
    rw [PMF.bind_comm]
  conv_lhs =>
    arg 2; ext b
    rw [PMF.bind_comm]
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun bBits => ?_)
  simp only [expS, eval_expSample_eq, PMF.bind_map]
  rfl

private theorem ddhOTViewsWith_coins_zero {G C₀ C₁ : Type} [AddCommGroup G] {q : ℕ}
    [Module (ZMod q) G] (g : G) (f₀ : C₀ → DDHOTSenderCoins q) (f₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) (c₀ : C₀) (c₁ : C₁) :
    (ddhOTViewsWith g f₀ f₁ x c₀ c₁ 0).coins = c₀ := rfl

private theorem ddhOTViewsWith_coins_one {G C₀ C₁ : Type} [AddCommGroup G] {q : ℕ}
    [Module (ZMod q) G] (g : G) (f₀ : C₀ → DDHOTSenderCoins q) (f₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) (c₀ : C₀) (c₁ : C₁) :
    (ddhOTViewsWith g f₀ f₁ x c₀ c₁ 1).coins = c₁ := rfl

private theorem bind_sampleDDHOTJoint_univ_lift (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (q : (s : Fin 2) → OTIn (F.Carrier d) s) :
    (ProbComp.eval (sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))).bind (fun c₀ =>
      (ProbComp.eval ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)).bind fun b =>
        (ProbComp.eval (liftDDHOTSenderCoins F n d c₀)).bind fun raw₀ =>
          (ProbComp.eval (F.condSampleExpBits n d b)).bind fun bBits =>
            PMF.pure (fun s : (Finset.univ : Finset (Fin 2)) => match s with
              | ⟨⟨0, _⟩, _⟩ => ⟨(ddhOTViewsWith (F.generator d) id id q c₀ b 0).input, raw₀,
                  (ddhOTViewsWith (F.generator d) id id q c₀ b 0).received⟩
              | ⟨⟨1, _⟩, _⟩ => ⟨(ddhOTViewsWith (F.generator d) id id q c₀ b 1).input, bBits,
                  (ddhOTViewsWith (F.generator d) id id q c₀ b 1).received⟩,
              otOutputs q)) =
    (ProbComp.eval (F.sampleDDHOTSenderBitCoins n d)).bind fun raw₀ =>
      (ProbComp.eval (F.sampleExpBits n d)).bind fun bBits =>
        PMF.pure (fun s : (Finset.univ : Finset (Fin 2)) =>
          ddhOTViewsWith (F.generator d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
            (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) q raw₀ bBits s.val,
          otOutputs q) := by
  conv_lhs =>
    arg 2; ext c₀
    rw [PMF.bind_comm]
  rw [bind_sampleExp_liftDDHOTSenderCoins]
  refine congrArg (PMF.bind _) (funext fun raw₀ => ?_)
  rw [bind_expS_condSampleExpBits]
  refine congrArg (PMF.bind _) (funext fun bBits => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun ⟨s, hs⟩ => ?_) rfl
  fin_cases s <;> rfl

private theorem eval_liftDDHOTJoint_real (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn (F.Carrier d) s) :
    (ProbComp.eval ((ddhOTProtocolWith (F.generator d) (F.order d)
        (sampleDDHOTSenderCoinsWith ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) id id).realJointProg
        noOracleWorld J q)).bind (fun r => ProbComp.eval (liftDDHOTJoint F n d J r)) =
      ProbComp.eval ((F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q) := by
  let expS : ProbComp (ZMod (F.order d)) := (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d
  change (ProbComp.eval ((ddhOTProtocolWith (F.generator d) (F.order d)
        (sampleDDHOTSenderCoinsWith expS) expS id id).realJointProg noOracleWorld J q)).bind
      (fun r => ProbComp.eval (liftDDHOTJoint F n d J r)) = _
  rw [Protocol.eval_realJointProg, Protocol.eval_realJointProg, Protocol.realJoint,
    Protocol.realJoint, PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith,
    evalWith_ddhOTProtocolWith]
  have hcases : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
    revert J; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [pmf_norm, Prod.map, id, eval_liftDDHOTJoint_empty, PMF.bind_const]
    have hconst : ∀ (a : DDHOTSenderBitCoins) (b : List Bool),
        (Finset.restrict (∅ : Finset (Fin 2))
          (ddhOTViewsWith (F.generator d) (DDHOTSenderBitCoins.toSenderCoins (F.order d))
            (fun bs => (BitString.binaryValue bs : ZMod (F.order d))) q a b), otOutputs q) =
        (fun s : (∅ : Finset (Fin 2)) => False.elim (Finset.notMem_empty s.val s.property),
          otOutputs q) := fun _ _ =>
      Prod.ext (funext fun s => False.elim (Finset.notMem_empty s.val s.property)) rfl
    simp only [hconst, PMF.bind_const]
  · simp only [pmf_norm, Prod.map, id, restrict_singleton, eval_liftDDHOTJoint_sender,
      singletonView, ddhOTViewsWith, Fin.cases_zero, ddhOTSenderViewWith]
    conv_lhs =>
      arg 2; ext c₀
      rw [PMF.bind_comm]
    rw [show sampleDDHOTSenderCoinsWith expS = sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) from rfl,
      bind_sampleExp_liftDDHOTSenderCoins]
    refine congrArg (PMF.bind _) (funext fun raw₀ => ?_)
    simp only [expS, eval_expSample_eq, PMF.bind_map]
    rfl
  · simp only [pmf_norm, Prod.map, id, restrict_singleton, eval_liftDDHOTJoint_receiver,
      singletonView, ddhOTViewsWith, ddhOTReceiverViewWith]
    rw [show sampleDDHOTSenderCoinsWith expS = sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) from rfl,
      bind_sampleDDHOTSenderCoinsWith_eq]
    refine congrArg (PMF.bind _) (funext fun raw₀ => ?_)
    exact bind_expS_condSampleExpBits F n d _
  · simp only [pmf_norm, Prod.map, id, eval_liftDDHOTJoint_univ, Finset.restrict,
      ddhOTViewsWith_coins_zero, ddhOTViewsWith_coins_one]
    exact bind_sampleDDHOTJoint_univ_lift F n d q

private theorem eval_liftDDHOTJoint_ideal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (op : (otSpec (F.Carrier d)).Op) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn (F.Carrier d) s) :
    (ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J
        (ddhOTSimAllWith (F.generator d) (F.order d)
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) J) q)).bind
        (fun r => ProbComp.eval (liftDDHOTJoint F n d J r)) =
      ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll n d J) q) := by
  let expS : ProbComp (ZMod (F.order d)) := (Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d
  change (ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J
        (ddhOTSimAllWith (F.generator d) (F.order d) expS J) q)).bind
      (fun r => ProbComp.eval (liftDDHOTJoint F n d J r)) = _
  rw [eval_idealJoint, eval_idealJoint]
  have hcases : J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
    revert J; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [ddhOTSimAllWith_empty, PrimeOrderGroupFamily.ddhOTProbSimAll_empty,
      SimulatorFamily.empty, otWorld, otFunctionality, Functionality.ofDeterministic, pmf_norm,
      eval_liftDDHOTJoint_empty]
    congr 1
  · simp only [ddhOTSimAllWith_sender, PrimeOrderGroupFamily.ddhOTProbSimAll_sender,
      PrimeOrderGroupFamily.ddhOTSenderSimProb, ddhOTSenderSimWithCoins,
      ddhOTSenderSimWithCoinsOf, otWorld, otFunctionality, Functionality.ofDeterministic, pmf_norm,
      eval_liftDDHOTJoint_sender, singletonView, ddhOTSenderViewWith]
    conv_lhs =>
      arg 2; ext c₀
      rw [PMF.bind_comm]
    rw [show sampleDDHOTSenderCoinsWith expS = sampleDDHOTSenderCoinsWith
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) from rfl,
      bind_sampleExp_liftDDHOTSenderCoins]
    refine congrArg (PMF.bind _) (funext fun raw₀ => ?_)
    simp only [expS, eval_expSample_eq, PMF.bind_map]
    rfl
  · simp only [ddhOTSimAllWith_receiver, PrimeOrderGroupFamily.ddhOTProbSimAll_receiver,
      PrimeOrderGroupFamily.ddhOTReceiverSimProb, ddhOTReceiverSimWithCoins,
      ddhOTReceiverSimWithCoinsOf, otWorld, otFunctionality, Functionality.ofDeterministic,
      pmf_norm, eval_liftDDHOTJoint_receiver, singletonView, ddhOTReceiverViewWith]
    conv_lhs =>
      arg 1
      rw [show ProbComp.eval expS = (ProbComp.eval (F.sampleExpBits n d)).map
          (fun bs : List Bool => (BitString.binaryValue bs : ZMod (F.order d))) from
        eval_expSample_eq F n d]
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun aBits => ?_)
    dsimp only [Function.comp_apply]
    conv_lhs =>
      arg 2; ext b
      arg 2; ext r
      arg 2; ext s
      arg 2; ext k
      rw [PMF.bind_comm]
    conv_lhs =>
      arg 2; ext b
      arg 2; ext r
      arg 2; ext s
      rw [PMF.bind_comm]
    conv_lhs =>
      arg 2; ext b
      arg 2; ext r
      rw [PMF.bind_comm]
    conv_lhs =>
      arg 2; ext b
      rw [PMF.bind_comm]
    rw [bind_expS_condSampleExpBits]
    refine congrArg (PMF.bind _) (funext fun bBits => ?_)
    simp only [expS, eval_expSample_eq, PMF.bind_map]
    rfl
  · simp only [ddhOTSimAllWith_univ, PrimeOrderGroupFamily.ddhOTProbSimAll_univ,
      PrimeOrderGroupFamily.ddhOTFullSimProb, otWorld, otFunctionality,
      Functionality.ofDeterministic, pmf_norm, eval_liftDDHOTJoint_univ, Finset.restrict,
      ddhOTViewsWith_coins_zero, ddhOTViewsWith_coins_one]
    exact bind_sampleDDHOTJoint_univ_lift F n d q

/-! ### Exact equality for `roundEnvToFixedDDHDistinguisher` -/

/-- Pointwise PMF equality equating `F.roundEnvToDDHDistinguisher E` with
`roundEnvToFixedDDHDistinguisher` on the lifted environment `toFixedDDHOTRoundEnv F n d (E n d)`
with exponent law `(Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d`, at every DDH triple
`(u, v, w)` (covering both `ddhRealGame` and `ddhRandomGame`). -/
theorem eval_roundEnvToDDHDistinguisher_eq_fixed (F : PrimeOrderGroupFamily)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))))
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher E n d u v w) =
      ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
        (toFixedDDHOTRoundEnv F n d (E n d))
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, roundEnvToFixedDDHDistinguisher,
    toFixedDDHOTRoundEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => rfl
  | inr c =>
    rcases c with ⟨op, J, query, guess⟩
    simp only [Sum.map_inr]
    by_cases hJ : J = {1}
    · subst hJ
      simp only [↓reduceDIte]
      exact (eval_ddhOTReduction_liftDDHOTJoint F n d query guess u v w).symm
    · simp only [hJ, ↓reduceDIte]

/-! ### Exact kernel and round-environment propagation across `Steps` -/

private theorem eval_kernelProg_ideal_pullback (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec (F.Carrier d))}
    (I : Finset (Fin m)) (steps : Steps State Out sc₁) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          sc₁ i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    ProbComp.eval (kernelProg
        (fun op J q => idealJoint (otWorld (F.Carrier d) op) J
          (ddhOTSimAllWith (F.generator d) (F.order d)
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) J) q)
        I steps st >>= pullbackSubDist F n d I sc₁ D) =
      ProbComp.eval (kernelProg
        (fun op J q => idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll n d J) q)
        I steps st >>= D) := by
  induction steps with
  | done _ =>
    simp only [kernelProg, pullbackSubDist, liftDDHOTSubCoins, pmf_norm]
  | message send next ih =>
    simpa only [kernelProg, pullbackSubDist, liftDDHOTSubCoins, pmf_norm] using
      ih (fun i => (st i, Round.deliverMessage (send (st _)) i))
        (fun res => D (fun i => ((res.1 i).1,
          (Round.deliverMessage (spec := noOracleSpec) (send (st _)) i.val, (res.1 i).2)), res.2))
  | @oracle _ _ op parties rest query next ih =>
    simp only [kernelProg, pullbackSubDist, liftDDHOTSubCoins, liftDDHOTRoundCoins, pmf_norm]
    rw [← eval_liftDDHOTJoint_ideal F n d op (subCoalition parties I)
      (fun s => query s (st (parties s))), PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [PMF.bind_comm]
    simp only [liftDDHOTJoint, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun head => ?_)
    simpa only [pullbackSubDist, pmf_norm] using
      ih (fun i => (st i, Round.deliverOracle parties r.2 i))
        (fun res => D (fun i => ((pushTupleRestrict parties I head i, (res.1 i).1),
          Schedule.Received.append
            (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
              (fun s => (r.1 s).received) i)
            (res.1 i).2), res.2))

private theorem eval_ddhOTReduction_congr {G : Type} [AddCommGroup G] (g : G)
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (x : (i : Fin 2) → OTIn G i)
    {D₁ D₂ : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn G) (DDHOTCoins q)
        (ddhOTSchedule G) i) × ((i : Fin 2) → OTOut G i) → ProbComp Bool}
    (hD : ∀ r, ProbComp.eval (D₁ r) = ProbComp.eval (D₂ r))
    (sampleExp : ProbComp (ZMod q)) (u v w : G) :
    ProbComp.eval (ddhOTReduction g q x D₁ sampleExp u v w) =
      ProbComp.eval (ddhOTReduction g q x D₂ sampleExp u v w) := by
  simp only [ddhOTReduction, ddhOTReductionOf, ddhOTReductionWithCoinsOf, ProbComp.eval_bind, hD]

private theorem eval_roundEnvToFixed_roundEnvProg_bind {G : Type} [AddCommGroup G]
    (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q))
    {m : ℕ} {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec G)}
    (S₂ : (op : (otSpec G).Op) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) J)
    (ν : (op : (otSpec G).Op) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn G s) →
      ProbComp (((s : J) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) s) ×
        ((s : Fin 2) → OTOut G s)))
    (I : Finset (Fin m)) (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    {α : Type} (p : ProbComp α)
    (D : α → ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoins q) sc₁ i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    (u v w : G) :
    (ProbComp.eval p).bind (fun a =>
      ProbComp.eval (roundEnvToFixedDDHDistinguisher g q
        (roundEnvProg (otWorld G) S₂ ν I steps j st (D a)) sampleExp u v w)) =
    ProbComp.eval (roundEnvToFixedDDHDistinguisher g q
      (roundEnvProg (otWorld G) S₂ ν I steps j st (fun res => p >>= fun a => D a res))
      sampleExp u v w) := by
  induction steps generalizing j with
  | done _ =>
    simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, pmf_norm]
  | message _ _ ih =>
    simpa only [roundEnvProg] using ih j _ _
  | @oracle _ _ op parties rest query next ih =>
    cases j with
    | zero =>
      simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, pmf_norm]
      by_cases hJ : subCoalition parties I = {1}
      · simp only [hJ, ↓reduceDIte, ddhOTReduction, ddhOTReductionOf, ddhOTReductionWithCoinsOf,
          roundDistinguisher, ProbComp.eval_bind]
        pmf_swap
      · simp only [hJ, ↓reduceDIte, ProbComp.eval_pure, PMF.bind_const]
    | succ j' =>
      simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, ProbComp.eval_bind, PMF.bind_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hih := ih j' (fun i => (st i, Round.deliverOracle parties r.2 i))
        (fun a res => D a (fun i => ((pushTupleRestrict parties I (fun s => (r.1 s).coins) i,
          (res.1 i).1),
          Schedule.Received.append
            (pushScheduleReceivedRestrict parties I (ddhOTSchedule G)
              (fun s => (r.1 s).received) i)
            (res.1 i).2), res.2))
      simpa only [roundEnvToFixedDDHDistinguisher, ProbComp.eval_bind] using hih

private theorem eval_roundEnvProg_pullback (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec (F.Carrier d))}
    (I : Finset (Fin m)) (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          sc₁ i.val ×
        Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    (u v w : F.Carrier d) :
    (ProbComp.eval (roundEnvProg (otWorld (F.Carrier d)) (fun _ => F.ddhOTProbSimAll n d)
        (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q) I steps j st
        D)).bind
        (fun e => ProbComp.eval (match e with
          | .inl b => pure b
          | .inr c => if h : c.coalition = {1} then
              F.ddhOTProbReduction n d c.query
                (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2)) u v w
            else pure false)) =
      ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
        (roundEnvProg (otWorld (F.Carrier d))
          (fun _ => ddhOTSimAllWith (F.generator d) (F.order d)
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
          (fun _ J q => (ddhOTProtocolWith (F.generator d) (F.order d)
            (sampleDDHOTSenderCoinsWith ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) id id).realJointProg
            noOracleWorld J q)
          I steps j st (pullbackSubDist F n d I sc₁ D))
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) := by
  induction steps generalizing j with
  | done _ =>
    simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, pullbackSubDist, liftDDHOTSubCoins,
      pmf_norm]
  | message send next ih =>
    exact ih j (fun i => (st i, Round.deliverMessage (send (st _)) i))
      (fun res => D (fun i => ((res.1 i).1,
        (Round.deliverMessage (spec := noOracleSpec) (send (st _)) i.val, (res.1 i).2)), res.2))
  | @oracle _ _ op parties rest query next ih =>
    cases j with
    | zero =>
      simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, pmf_norm]
      by_cases hJ : subCoalition parties I = {1}
      · simp only [hJ, ↓reduceDIte]
        rw [← eval_ddhOTReduction_liftDDHOTJoint F n d]
        refine eval_ddhOTReduction_congr (F.generator d) (F.order d) _ (fun r => ?_) _ u v w
        simp only [roundDistinguisher, pullbackSubDist, liftDDHOTSubCoins, liftDDHOTRoundCoins,
          liftDDHOTJoint, pushTupleRestrict, pmf_norm]
        have hlift_eq :
            ProbComp.eval (liftDDHOTCoalitionCoins F n d (subCoalition parties I)
              (fun s => (r.1 ⟨s.val, hJ ▸ s.property⟩).coins)) =
            (ProbComp.eval (liftDDHOTCoalitionCoins F n d {1} (fun s => (r.1 s).coins))).map
              (fun c (s : subCoalition parties I) => c ⟨s.val, hJ ▸ s.property⟩) := by
          generalize subCoalition parties I = K at hJ ⊢
          subst hJ
          exact (PMF.map_id _).symm
        conv_rhs =>
          rw [PMF.bind_comm]
          rw [hlift_eq, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun head => ?_)
        have hk := eval_kernelProg_ideal_pullback F n d I next
          (fun i => (st i, Round.deliverOracle parties r.2 i))
          (fun res => D (fun i => ((pushTupleRestrict parties I
              (fun s => head ⟨s.val, hJ ▸ s.property⟩) i, (res.1 i).1),
            Schedule.Received.append
              (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
                (fun s => (r.1 ⟨s.val, hJ ▸ s.property⟩).received) i)
              (res.1 i).2), res.2))
        simpa only [pullbackSubDist, pmf_norm, Function.comp_apply] using hk.symm
      · simp only [hJ, ↓reduceDIte]
    | succ j' =>
      simp only [roundEnvToFixedDDHDistinguisher, roundEnvProg, pmf_norm]
      rw [← eval_liftDDHOTJoint_real F n d (subCoalition parties I)
        (fun s => query s (st (parties s))), PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      simp only [liftDDHOTJoint, pmf_norm]
      have hstep : ∀ head : (s : subCoalition parties I) →
          TwoPartyFamily DDHOTSenderBitCoins (List Bool) s.val,
          (ProbComp.eval (roundEnvProg (otWorld (F.Carrier d)) (fun _ => F.ddhOTProbSimAll n d)
            (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q) I next j'
            (fun i => (st i, Round.deliverOracle parties r.2 i))
            fun res => D (fun i => ((pushTupleRestrict parties I head i, (res.1 i).1),
              Schedule.Received.append
                (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
                  (fun s => (r.1 s).received) i)
                (res.1 i).2), res.2))).bind
            (fun e => ProbComp.eval (match e with
              | .inl b => pure b
              | .inr c => if h : c.coalition = {1} then
                  F.ddhOTProbReduction n d c.query
                    (fun res => c.guess (fun s => res.1 ⟨s.val, h ▸ s.property⟩, res.2)) u v w
                else pure false)) =
          ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
            (roundEnvProg (otWorld (F.Carrier d))
              (fun _ => ddhOTSimAllWith (F.generator d) (F.order d)
                ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
              (fun _ J q => (ddhOTProtocolWith (F.generator d) (F.order d)
                (sampleDDHOTSenderCoinsWith
                  ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
                ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) id id).realJointProg
                noOracleWorld J q)
              I next j' (fun i => (st i, Round.deliverOracle parties r.2 i))
              (pullbackSubDist F n d I rest fun res => D (fun i =>
                ((pushTupleRestrict parties I head i, (res.1 i).1),
                  Schedule.Received.append
                    (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
                      (fun s => (r.1 s).received) i)
                    (res.1 i).2), res.2)))
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) := fun head =>
        ih j' (fun i => (st i, Round.deliverOracle parties r.2 i))
          (fun res => D (fun i => ((pushTupleRestrict parties I head i, (res.1 i).1),
            Schedule.Received.append
              (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
                (fun s => (r.1 s).received) i)
              (res.1 i).2), res.2))
      simp only [hstep]
      have hpull := eval_roundEnvToFixed_roundEnvProg_bind (F.generator d) (F.order d)
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)
        (fun _ => ddhOTSimAllWith (F.generator d) (F.order d)
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
        (fun _ J q => (ddhOTProtocolWith (F.generator d) (F.order d)
          (sampleDDHOTSenderCoinsWith ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) id id).realJointProg
          noOracleWorld J q)
        I next j' (fun i => (st i, Round.deliverOracle parties r.2 i))
        (liftDDHOTCoalitionCoins F n d (subCoalition parties I) (fun s => (r.1 s).coins))
        (fun head => pullbackSubDist F n d I rest fun res => D (fun i =>
          ((pushTupleRestrict parties I head i, (res.1 i).1),
            Schedule.Received.append
              (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
                (fun s => (r.1 s).received) i)
              (res.1 i).2), res.2))
        u v w
      refine hpull.trans ?_
      simp only [roundEnvToFixedDDHDistinguisher, pullbackSubDist, liftDDHOTSubCoins,
        liftDDHOTRoundCoins, ProbComp.eval_bind, bind_assoc, map_eq_pure_bind]
      rfl

/-! ### Exact equalities for `fixedDDHOTRoundEnvProg` and `fixedDDHOTHybridDistinguisher` -/

/-- Pointwise PMF equality equating `F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x
D j)` with `roundEnvToFixedDDHDistinguisher` applied to `fixedDDHOTRoundEnvProg` on the lifted
distinguisher `liftDDHOTComposedDistinguisher` and exponent law
`(Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d`, at every DDH triple `(u, v, w)` (covering
both `ddhRealGame` and `ddhRandomGame`). -/
theorem eval_roundEnvToDDHDistinguisher_ddhOTProbRoundEnvProg_eq_fixed
    (F : PrimeOrderGroupFamily) {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool)
    (j n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w) =
      ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
        (fixedDDHOTRoundEnvProg (F.generator d) (F.order d) (P d) I (x n d)
          (liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d)) j
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
        ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, roundEnvToFixedDDHDistinguisher,
    ddhOTProbRoundEnvProg, fixedDDHOTRoundEnvProg, composeRoundEnvProg, ProbComp.eval_bind,
    PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r₁ => ?_)
  have hfun : (fun res => liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d)
        (fun i => ⟨x n d i.val, (r₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2)) =
      pullbackSubDist F n d I (sc₁ d)
        (fun res => D n d (fun i => ⟨x n d i.val, (r₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2)) :=
    rfl
  rw [hfun]
  have hpull := eval_roundEnvProg_pullback F n d I (P d).steps j (fun i => (x n d i, r₁ i))
    (fun res => D n d (fun i => ⟨x n d i.val, (r₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))
    u v w
  simp only [roundEnvToFixedDDHDistinguisher, ProbComp.eval_bind] at hpull
  convert hpull using 1
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  cases e with
  | inl b => rfl
  | inr c => by_cases h : c.coalition = {1} <;> simp [h]

/-- Exact dyadic-index scaling identity equating the acceptance probability of the certified
single-distinguisher hybrid reduction `ddhOTProbHybridDistinguisher` with that of
`fixedDDHOTHybridDistinguisher` on the lifted distinguisher `liftDDHOTComposedDistinguisher` and
exponent law `(Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d`, at every DDH triple
`(u, v, w)` (covering both `ddhRealGame` and `ddhRandomGame`, including `oracleRounds = 0`). -/
private theorem succProbability_ddhOTProbHybridDistinguisher_eq_fixed
    (F : PrimeOrderGroupFamily) {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool)
    (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) :
    (dyadicSize (sc₁ d).oracleRounds : ℝ) *
        (Game.succProbability (ProbComp.eval
          (ddhOTProbHybridDistinguisher F (sc₁ d).oracleRounds P I x D n d u v w)) : ℝ) =
      ((sc₁ d).oracleRounds : ℝ) *
        (Game.succProbability (ProbComp.eval
          (fixedDDHOTHybridDistinguisher (F.generator d) (F.order d) (P d) I (x n d)
            (liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d))
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w)) : ℝ) := by
  let R := (sc₁ d).oracleRounds
  have hDpos : (dyadicSize R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dyadicSize_pos R).ne'
  have hLHS :
      (dyadicSize R : ℝ) *
          (Game.succProbability (ProbComp.eval
            (ddhOTProbHybridDistinguisher F R P I x D n d u v w)) : ℝ) =
        ∑ j ∈ Finset.range R,
          (Game.succProbability (ProbComp.eval
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w)) : ℝ) := by
    have hApply :
        ProbComp.eval (ddhOTProbHybridDistinguisher F R P I x D n d u v w) true =
          (dyadicSize R : ENNReal)⁻¹ *
            ∑ j ∈ Finset.range R,
              ProbComp.eval
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w)
                true := by
      simp only [ddhOTProbHybridDistinguisher, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex,
        PMF.bind_map, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin,
        Function.comp_apply, ← Finset.mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => ProbComp.eval (if j < R then
          F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w
        else pure false) true),
        ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize R).le]
      have hlo : ∑ j ∈ Finset.range R, ProbComp.eval (if j < R then
            F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w
          else pure false) true =
          ∑ j ∈ Finset.range R, ProbComp.eval
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w) true :=
        Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
      have hhi : ∑ j ∈ Finset.Ico R (dyadicSize R), ProbComp.eval (if j < R then
            F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w
          else pure false) true = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ite_eq_right (Nat.not_lt.mpr (Finset.mem_Ico.mp hj).1)]
          simp
      rw [hlo, hhi, add_zero]
    rw [Game.coe_succProbability, hApply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ _),
      ← mul_assoc, mul_inv_cancel₀ hDpos, one_mul]
    exact Finset.sum_congr rfl fun j _ => (Game.coe_succProbability _).symm
  rw [hLHS]
  by_cases hR : 0 < (sc₁ d).oracleRounds
  · have hRne : ((sc₁ d).oracleRounds : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hR)
    have : NeZero (sc₁ d).oracleRounds := ⟨Nat.ne_of_gt hR⟩
    have hRHS_apply :
        ProbComp.eval (fixedDDHOTHybridDistinguisher (F.generator d) (F.order d) (P d) I (x n d)
            (liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d))
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) true =
          ((sc₁ d).oracleRounds : ENNReal)⁻¹ *
            ∑ j ∈ Finset.range (sc₁ d).oracleRounds,
              ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
                (fixedDDHOTRoundEnvProg (F.generator d) (F.order d) (P d) I (x n d)
                  (liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d)) j
                  ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
                ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) true := by
      simp only [fixedDDHOTHybridDistinguisher, hR, ↓reduceDIte, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
        Fintype.card_fin, ← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun j =>
        ProbComp.eval (roundEnvToFixedDDHDistinguisher (F.generator d) (F.order d)
          (fixedDDHOTRoundEnvProg (F.generator d) (F.order d) (P d) I (x n d)
            (liftDDHOTComposedDistinguisher F n d (sc₁ d) I (D n d)) j
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d))
          ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) u v w) true)
        (sc₁ d).oracleRounds
    rw [Game.coe_succProbability, hRHS_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ _),
      ← mul_assoc, mul_inv_cancel₀ hRne, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Game.coe_succProbability,
      eval_roundEnvToDDHDistinguisher_ddhOTProbRoundEnvProg_eq_fixed F P I x D j n d u v w]
  · have hR0 : (sc₁ d).oracleRounds = 0 := Nat.eq_zero_of_not_pos hR
    simp [R, hR0]

end Cslib.Crypto.Protocols.MPC
