/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time.ExplicitCapture
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Concrete adversary resources and LoR distinguisher time bounds

Concrete adversary time predicates (`AdversaryWithinTime`, `LoRAdversaryWithinTime`) and the
adaptive left-or-right distinguisher runtime bound (`withinTimeUpTo_lorKeyDistinguisherConst`) used
by concrete `(t, q, ε)` lattice and ML-KEM IND-CPA step-transfer lemmas. Generic explicit-time
halting combinators live in `CslibFrontier.Computability.Probabilistic.Time.ExplicitCapture`,
`CslibFrontier.Computability.Probabilistic.Oracle.Time.ExplicitCapture`, and
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds`.

Under `#5285` and `#11120`, `Game.WithinTimeUpTo`, `Game.WithinTimeAndQueries`,
`AdversaryWithinTime`, and `LoRAdversaryWithinTime` bound per-`κ` step (and query) schedules
without bounding finite control (`states` / `tapes`), so reductions using them are finite
conditional step-only transfer helpers and are not concrete computational security theorems.
-/

public section

open Cslib Cslib.Probability
open Turing Turing.MultiTapeTM

namespace Cslib.Crypto.Encryption

open scoped NNReal

/-! ### Concrete two-stage PKE adversary resource bounds -/

section ConcreteAdversary

/-- Explicit halting-time resource predicate for a two-stage `AdversaryOf Msg` at security
parameter `κ`, bounded by budget `r = (tC, tG)` when given public keys of length at most
`pkLen κ` and challenge ciphertexts of length at most `ctLen κ`.

`tC` bounds the step schedule `T₁` of `adversary.choose` on `(κ, pk)` for `pk.length ≤ pkLen κ`
(and hence bounds the encoded `ChoiceOut` length `≤ tC`, so saved adversary state and chosen
messages have length `≤ tC`). `tG` bounds the step schedule `T₂` of `adversary.guess` on
`(κ, st, ct)` whenever `st.length ≤ tC` and `ct.length ≤ ctLen κ`. -/
@[expose] def AdversaryWithinTime {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen ctLen : ℕ → ℕ) (κ : ℕ) (r : ℕ × ℕ) (adversary : AdversaryOf Msg) : Prop :=
  (∃ T₁ : ℕ → ℕ → ℕ, (∀ m ≤ pkLen κ, T₁ κ m ≤ r.1) ∧
    ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) ∧
  (∃ T₂ : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLen κ, T₂ κ l₁ l₂ ≤ r.2) ∧
    ComputesInTimeOn encGuessInput encBool
      (fun ⟨k, st, ct⟩ => T₂ k st.length ct.length)
      (fun ⟨k, st, ct⟩ => adversary.guess k st ct))

/-- Every uniform strict PPT two-stage adversary satisfies `AdversaryWithinTime` for
polynomially bounded schedules `(r₁, r₂)` whenever the public-key and ciphertext length bounds
`pkLen`, `ctLen` are polynomially bounded in `κ`. -/
theorem AdversaryWithinTime.of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkLen ctLen : ℕ → ℕ}
    (hpk : PolyBounded id pkLen) (hct : PolyBounded id ctLen)
    {adversary : AdversaryOf Msg} (hadversary : adversary.IsPPT encMsg) :
    ∃ r₁ r₂ : ℕ → ℕ, PolyBounded id r₁ ∧ PolyBounded id r₂ ∧
      ∀ κ, AdversaryWithinTime encMsg pkLen ctLen κ (r₁ κ, r₂ κ) adversary := by
  obtain ⟨T₁, hT₁pb, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hadversary.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁pb.exists_le
  obtain ⟨t₂, ht₂pb, ht₂⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.guess
  obtain ⟨c₂, d₂, hc₂⟩ := ht₂pb.exists_le
  let r₁ : ℕ → ℕ := fun κ => c₁ * (κ + pkLen κ + 1) ^ d₁
  let T₂ : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => c₂ * (4 * κ + 2 * l₁ + l₂ + 9) ^ d₂
  let r₂ : ℕ → ℕ := fun κ => T₂ κ (r₁ κ) (ctLen κ)
  have hr₁_pb : PolyBounded id r₁ := by
    have hsum : PolyBounded id (fun κ => κ + pkLen κ) := PolyBounded.self.add hpk
    exact (PolyBounded.const c₁).mul ((hsum.add (PolyBounded.const 1)).pow d₁)
  have hr₂_pb : PolyBounded id r₂ := by
    have hsum : PolyBounded id (fun κ => 4 * κ + 2 * r₁ κ + ctLen κ) :=
      ((PolyBounded.const 4).mul PolyBounded.self).add
        ((PolyBounded.const 2).mul hr₁_pb) |>.add hct
    exact (PolyBounded.const c₂).mul ((hsum.add (PolyBounded.const 9)).pow d₂)
  refine ⟨r₁, r₂, hr₁_pb, hr₂_pb, fun κ => ?_⟩
  refine ⟨⟨T₁, fun m hm => ?_, hT₁⟩, ⟨T₂, fun l₁ hl₁ l₂ hl₂ => ?_, ?_⟩⟩
  · refine (hc₁ (κ, m)).trans ?_
    exact Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
  · refine Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left ?_ d₂)
    omega
  · refine ht₂.mono fun p => (hc₂ p).trans ?_
    have hlen : (encGuessInput p).length + 1 ≤
        4 * p.1 + 2 * p.2.1.length + p.2.2.length + 9 := by
      have h1 : (encGuessInput p).length =
          2 * p.1 + 1 + (2 * p.2.1.length + 1 + p.2.2.length) := by
        enc_len [encGuessInput]
      omega
    exact Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hlen d₂)

end ConcreteAdversary

/-! ### Concrete stateful adaptive left-or-right adversary bounds -/

section ConcreteLoRAdversary

private theorem mono2D_le {f : ℕ → ℕ → ℕ} {M₁ M₂ B : ℕ}
    (h : ∀ i ≤ M₁, ∀ j ≤ M₂, f i j ≤ B) {l₁ l₂ : ℕ} (hl₁ : l₁ ≤ M₁) (hl₂ : l₂ ≤ M₂) :
    mono2D f l₁ l₂ ≤ B := by
  refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
  exact h i (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hl₁) j
    (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hl₂)

/-- Concrete per-stage resource budget `(start, query, guess, stateGrowth)` for
`LoRAdversaryWithinTime`. -/
structure LoRResource where
  /-- Time bound for `start`. -/
  start : ℕ
  /-- Time bound for each `query` call (and encoded challenge message length). -/
  query : ℕ
  /-- Time bound for `guess`. -/
  guess : ℕ
  /-- Per-query additive state length growth bound. -/
  stateGrowth : ℕ

/-- Explicit halting-time and state-growth resource predicate for a stateful adaptive
`LoRAdversaryOf Msg` at security parameter `κ` and query count `q`, bounded by
`r : LoRResource` when given public keys of length at most `pkLen κ` and challenge ciphertexts of
length at most `ctLen κ`. -/
@[expose] def LoRAdversaryWithinTime {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
    (adversary : LoRAdversaryOf Msg) : Prop :=
  (∃ TS : ℕ → ℕ → ℕ, (∀ l ≤ pkLen κ, TS κ l ≤ r.start) ∧
    ComputesInTime encBits TS adversary.start) ∧
  (∃ TQ : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TQ κ l₁ l₂ ≤ r.query) ∧
    ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
      (fun ⟨k, st, transc⟩ => TQ k st.length (encList encBits transc).length)
      (fun ⟨k, st, transc⟩ => adversary.query k st transc)) ∧
  (∃ TG : ℕ → ℕ → ℕ → ℕ,
    (∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TG κ l₁ l₂ ≤ r.guess) ∧
    ComputesInTimeOn encLoRStageInput encBool
      (fun ⟨k, st, transc⟩ => TG k st.length (encList encBits transc).length)
      (fun ⟨k, st, transc⟩ => adversary.guess k st transc)) ∧
  (∀ st tr choice, st.length ≤ r.start + q * r.stateGrowth →
    (encList encBits tr).length ≤ q * (2 * ctLen κ + 1) →
    choice ∈ (ProbComp.eval (adversary.query κ st tr)).support →
    (ChoiceOut.state choice).length ≤ st.length + r.stateGrowth)

/-- Every uniform strict PPT adaptive adversary satisfies `LoRAdversaryWithinTime` for
polynomially bounded schedules `(rS, rQ, rG, stGrow)` whenever `pkLen`, `ctLen`, and `q` are
polynomially bounded in `κ`. -/
theorem LoRAdversaryWithinTime.of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {pkLen ctLen q : ℕ → ℕ}
    (hpk : PolyBounded id pkLen) (hct : PolyBounded id ctLen) (hq : PolyBounded id q)
    {adversary : LoRAdversaryOf Msg} (hadversary : adversary.IsPPT encMsg) :
    ∃ rS rQ rG stGrow : ℕ → ℕ,
      PolyBounded id rS ∧ PolyBounded id rQ ∧ PolyBounded id rG ∧ PolyBounded id stGrow ∧
      ∀ κ, LoRAdversaryWithinTime encMsg pkLen ctLen (q κ) κ
        ⟨rS κ, rQ κ, rG κ, stGrow κ⟩ adversary := by
  obtain ⟨TS, hTSpb, hTS⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hadversary.start
  obtain ⟨cS, dS, hcS⟩ := hTSpb.exists_le
  obtain ⟨tQ, htQpb, htQ⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.query
  obtain ⟨cQ, dQ, hcQ⟩ := htQpb.exists_le
  obtain ⟨tG, htGpb, htG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hadversary.guess
  obtain ⟨cG, dG, hcG⟩ := htGpb.exists_le
  obtain ⟨stGrowRaw, hstPb, hstGrowth⟩ := hadversary.state_growth
  obtain ⟨cSt, dSt, hcSt⟩ := polynomiallyBounded_iff_le.mp hstPb
  let stGrow : ℕ → ℕ := fun κ => cSt * (κ + 1) ^ dSt
  have hstGrow_pb : PolyBounded id stGrow :=
    (PolyBounded.const cSt).mul ((PolyBounded.self.add (PolyBounded.const 1)).pow dSt)
  let rS : ℕ → ℕ := fun κ => cS * (κ + pkLen κ + 1) ^ dS
  let stMax : ℕ → ℕ := fun κ => rS κ + q κ * stGrow κ
  let trMax : ℕ → ℕ := fun κ => q κ * (2 * ctLen κ + 1)
  let TQ : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => cQ * (2 * κ + 2 * l₁ + l₂ + 3) ^ dQ
  let TG : ℕ → ℕ → ℕ → ℕ := fun κ l₁ l₂ => cG * (2 * κ + 2 * l₁ + l₂ + 3) ^ dG
  let rQ : ℕ → ℕ := fun κ => TQ κ (stMax κ) (trMax κ)
  let rG : ℕ → ℕ := fun κ => TG κ (stMax κ) (trMax κ)
  have hrS_pb : PolyBounded id rS :=
    (PolyBounded.const cS).mul (((PolyBounded.self.add hpk).add (PolyBounded.const 1)).pow dS)
  have hstMax_pb : PolyBounded id stMax := hrS_pb.add (hq.mul hstGrow_pb)
  have htrMax_pb : PolyBounded id trMax :=
    hq.mul (((PolyBounded.const 2).mul hct).add (PolyBounded.const 1))
  have hrArg_pb : PolyBounded id (fun κ => 2 * κ + 2 * stMax κ + trMax κ + 3) :=
    (((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hstMax_pb)).add htrMax_pb |>.add (PolyBounded.const 3)
  have hrQ_pb : PolyBounded id rQ := (PolyBounded.const cQ).mul (hrArg_pb.pow dQ)
  have hrG_pb : PolyBounded id rG := (PolyBounded.const cG).mul (hrArg_pb.pow dG)
  refine ⟨rS, rQ, rG, stGrow, hrS_pb, hrQ_pb, hrG_pb, hstGrow_pb, fun κ => ?_⟩
  have hlen : ∀ p : ℕ × List Bool × List (List Bool),
      (encLoRStageInput p).length + 1 ≤
        2 * p.1 + 2 * p.2.1.length + (encList encBits p.2.2).length + 3 := by
    intro p
    simp only [encLoRStageInput, encProd_apply, List.length_append, length_delimit,
      encUnary_apply, encBits_apply, List.length_replicate]
    omega
  refine ⟨⟨TS, fun l hl => (hcS (κ, l)).trans (Nat.mul_le_mul_left cS
      (Nat.pow_le_pow_left (by omega) dS)), hTS⟩,
    ⟨TQ, fun l₁ hl₁ l₂ hl₂ => by
        dsimp only at hl₁ hl₂
        dsimp only [TQ, stMax, trMax, rQ]
        exact Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ),
      htQ.mono fun p => (hcQ p).trans (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (hlen p) dQ))⟩,
    ⟨TG, fun l₁ hl₁ l₂ hl₂ => by
        dsimp only at hl₁ hl₂
        dsimp only [TG, stMax, trMax, rG]
        exact Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (by omega) dG),
      htG.mono fun p => (hcG p).trans (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left (hlen p) dG))⟩,
    fun st tr choice _ _ hchoice =>
      (hstGrowth κ st tr choice hchoice).trans (Nat.add_le_add_left (hcSt κ) _)⟩

/-- Input encoding `(κ, pk, bit, (st, tr))` for adaptive left-or-right steps and loops. -/
private abbrev encLoRRunInput :
    ℕ × List Bool × Bool × (List Bool × List (List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBool encLoRLoopState))

/-- Exact bit length of `encLoRRunInput`. -/
private theorem length_encLoRRunInput (κ : ℕ) (pk : List Bool) (bit : Bool)
    (loopState : List Bool × List (List Bool)) :
    (encLoRRunInput (κ, pk, bit, loopState)).length =
      2 * κ + 2 * pk.length + 2 * loopState.1.length +
        (encList encBits loopState.2).length + 6 := by
  simp only [encLoRRunInput, encLoRLoopState, encProd_apply, List.length_append,
    length_delimit, encUnary_apply, encBits_apply, encBool_apply, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem encChoiceOut_msg_length_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (choice : ChoiceOut Msg) (bit : Bool) :
    (encMsg (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).length ≤
      (encChoiceOut encMsg choice).length := by
  cases bit <;>
    simp only [encChoiceOut, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, encProd_apply,
      List.length_append, length_delimit, ↓reduceIte, Bool.false_eq_true] <;>
    omega

private theorem lorStep_encPack {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cPE dPE cPK dPK : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
          (fun p => encrypt p.1 p.2.1 p.2.2) →
        ComputesInTimeOn (encProd encLoRRunInput (encChoiceOut encMsg)) encLoRLoopState
          (fun q =>
            let L := (encProd encLoRRunInput (encChoiceOut encMsg) q).length
            let teV := mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length
            6 * L + 2 * (2 * (cPE * (L + 1) ^ dPE) + teV + 4) +
              cPK * (2 * L + teV + 4) ^ dPK + 8)
          (fun q => (fun c => (ChoiceOut.state q.2, c :: q.1.2.2.2.2)) <$>
            encrypt q.1.1 q.1.2.1
              (if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2)) := by
  obtain ⟨cPE, dPE, hPE⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg =>
          (q.1.1, q.1.2.1, if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2))
        (encProd encLoRRunInput (encChoiceOut encMsg)) (encKeyedInput encMsg) by
      dsimp only [encLoRRunInput, encKeyedInput, encChoiceOut]; fun_prop)
  obtain ⟨cPK, dPK, hPK⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg) ×
            List Bool => (ChoiceOut.state r.1.2, r.2 :: r.1.1.2.2.2.2))
        (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits) encLoRLoopState by
      dsimp only [encLoRRunInput, encLoRLoopState, encChoiceOut]; fun_prop)
  refine ⟨cPE, dPE, cPK, dPK, fun encrypt te hencrypt => ?_⟩
  have hE₀ : ComputesInTimeOn (encProd encLoRRunInput (encChoiceOut encMsg)) encBits
      (fun q => 2 * (cPE * ((encProd encLoRRunInput (encChoiceOut encMsg) q).length + 1) ^ dPE) +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4)
      (fun q => encrypt q.1.1 q.1.2.1
        (if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2)) :=
    (hencrypt.preprocess hPE).mono fun q => Nat.add_le_add_right (Nat.add_le_add_left
      ((le_mono2D (te q.1.1) _ _).trans
        (mono2D_mono (te q.1.1) le_rfl (encChoiceOut_msg_length_le encMsg q.2 q.1.2.2.1))) _) 4
  refine ComputesInTimeOn.map_with
    (f := fun (q : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) × ChoiceOut Msg)
        (c : List Bool) => (ChoiceOut.state q.2, c :: q.1.2.2.2.2))
    hE₀ hPK (tf' := fun q =>
      cPK * (2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4) ^ dPK)
    fun q c hc => ?_
  have hcLen : c.length ≤ mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length :=
    (hencrypt.length_le (q.1.1, q.1.2.1,
        if q.1.2.2.1 then ChoiceOut.msg₁ q.2 else ChoiceOut.msg₀ q.2) hc).trans
      ((le_mono2D (te q.1.1) _ _).trans
        (mono2D_mono (te q.1.1) le_rfl (encChoiceOut_msg_length_le encMsg q.2 q.1.2.2.1)))
  have hlen : (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits (q, c)).length + 1 ≤
      2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length +
        mono2D (te q.1.1) q.1.2.1.length (encChoiceOut encMsg q.2).length + 4 := by
    have h1 : (encProd (encProd encLoRRunInput (encChoiceOut encMsg)) encBits (q, c)).length =
        2 * (encProd encLoRRunInput (encChoiceOut encMsg) q).length + 1 + c.length := by
      simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
    omega
  exact Nat.mul_le_mul_left cPK (Nat.pow_le_pow_left hlen dPK)

private theorem lorStep_poly_le (cPQ dPQ cPE dPE cPK dPK B L tq teVal : ℕ)
    (hL : L ≤ B) (htq : tq ≤ B) (hte : teVal ≤ B) (h2 : 2 ≤ B) :
    6 * L + 2 * (2 * (cPQ * (L + 1) ^ dPQ) + tq + 4) +
      (6 * (2 * L + 1 + tq) + 2 * (2 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) + teVal + 4) +
        cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK + 8) + 8 ≤
      (47 + 4 * cPQ * 2 ^ dPQ + 4 * cPE * 17 ^ dPE + cPK * 17 ^ dPK) *
        B ^ max 1 (max dPQ (max dPE dPK)) := by
  have h1B : 1 ≤ B := by omega
  set D := max 1 (max dPQ (max dPE dPK))
  have hpB : B ≤ B ^ D := by simpa using Nat.pow_le_pow_right h1B (Nat.le_max_left 1 _)
  have hlin : 6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8 ≤
      47 * B ^ D :=
    (show 6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8 ≤ 47 * B by
      omega).trans (Nat.mul_le_mul_left 47 hpB)
  have hPQ' : cPQ * (L + 1) ^ dPQ ≤ cPQ * 2 ^ dPQ * B ^ D :=
    mul_pow_le_lin h1B (le_trans (Nat.le_max_left _ _) (Nat.le_max_right 1 _)) (by omega)
  have hPE' : cPE * (2 * L + 1 + tq + 1) ^ dPE ≤ cPE * 17 ^ dPE * B ^ D :=
    mul_pow_le_lin h1B
      (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)))
      (by omega)
  have hPK' : cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK ≤ cPK * 17 ^ dPK * B ^ D :=
    mul_pow_le_lin h1B
      (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right 1 _)))
      (by omega)
  calc 6 * L + 2 * (2 * (cPQ * (L + 1) ^ dPQ) + tq + 4) +
        (6 * (2 * L + 1 + tq) + 2 * (2 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) + teVal + 4) +
          cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK + 8) + 8
      = (6 * L + 2 * (tq + 4) + 6 * (2 * L + 1 + tq) + 2 * (teVal + 4) + 8 + 8) +
          4 * (cPQ * (L + 1) ^ dPQ) + 4 * (cPE * (2 * L + 1 + tq + 1) ^ dPE) +
          cPK * (2 * (2 * L + 1 + tq) + teVal + 4) ^ dPK := by ring
    _ ≤ 47 * B ^ D + 4 * (cPQ * 2 ^ dPQ * B ^ D) + 4 * (cPE * 17 ^ dPE * B ^ D) +
          cPK * 17 ^ dPK * B ^ D := by gcongr
    _ = _ := by ring

/-- Concrete halting realization of one adaptive left-or-right step `lorStep` with explicit
universal polynomial constants `(cs, ds)` in terms of query and encryption schedules `TQ`, `te`. -/
private theorem computesInTimeOn_lorStep {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cs ds : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (adversary : LoRAdversaryOf Msg)
        (TQ te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
          (fun ⟨k, st, transc⟩ => TQ k st.length (encList encBits transc).length)
          (fun ⟨k, st, transc⟩ => adversary.query k st transc) →
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun ⟨k, pk, m⟩ => te k pk.length (encMsg m).length)
          (fun ⟨k, pk, m⟩ => encrypt k pk m) →
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, bit, st, transc⟩ =>
            let tq := mono2D (TQ k) st.length (encList encBits transc).length
            let teVal := mono2D (te k) pk.length tq
            cs * ((encLoRRunInput (k, pk, bit, (st, transc))).length + tq + teVal + 2) ^ ds)
          (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) := by
  obtain ⟨cPQ, dPQ, hPQ⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) =>
          (a.1, a.2.2.2.1, a.2.2.2.2))
        encLoRRunInput encLoRStageInput by
      dsimp only [encLoRRunInput, encLoRStageInput]; fun_prop)
  obtain ⟨cPE, dPE, cPK, dPK, hEP_fn⟩ := lorStep_encPack (encMsg := encMsg)
  refine ⟨47 + 4 * cPQ * 2 ^ dPQ + 4 * cPE * 17 ^ dPE + cPK * 17 ^ dPK,
    max 1 (max dPQ (max dPE dPK)), fun encrypt adversary TQ te hquery hencrypt => ?_⟩
  let tq (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) : ℕ :=
    mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
  let teVal (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) : ℕ :=
    mono2D (te a.1) a.2.1.length (tq a)
  have hcomb := ComputesInTimeOn.bind_with
    (second := fun (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (choice : ChoiceOut Msg) =>
      (fun c => (ChoiceOut.state choice, c :: a.2.2.2.2)) <$>
        encrypt a.1 a.2.1 (if a.2.2.1 then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
    (hquery.preprocess hPQ) (hEP_fn encrypt te hencrypt)
    (t₂' := fun a =>
      6 * (2 * (encLoRRunInput a).length + 1 + tq a) +
        2 * (2 * (cPE * ((2 * (encLoRRunInput a).length + 1 + tq a) + 1) ^ dPE) +
          teVal a + 4) +
        cPK * (2 * (2 * (encLoRRunInput a).length + 1 + tq a) + teVal a + 4) ^ dPK + 8)
    fun a choice hchoice => by
      have hchLen : (encChoiceOut encMsg choice).length ≤ tq a :=
        (hquery.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans (le_mono2D (TQ a.1) _ _)
      have hprodLen : (encProd encLoRRunInput (encChoiceOut encMsg) (a, choice)).length ≤
          2 * (encLoRRunInput a).length + 1 + tq a := by
        have h1 : (encProd encLoRRunInput (encChoiceOut encMsg) (a, choice)).length =
            2 * (encLoRRunInput a).length + 1 + (encChoiceOut encMsg choice).length := by
          simp only [encProd_apply, List.length_append, length_delimit]
        omega
      have hte_le : mono2D (te a.1) a.2.1.length (encChoiceOut encMsg choice).length ≤ teVal a :=
        mono2D_mono (te a.1) le_rfl hchLen
      dsimp only
      gcongr
  refine (hcomb.mono fun a => ?_).congr fun a => ?_
  · dsimp only [tq, teVal]
    refine le_trans ?_ (lorStep_poly_le cPQ dPQ cPE dPE cPK dPK
      ((encLoRRunInput a).length + tq a + teVal a + 2) (encLoRRunInput a).length (tq a) (teVal a)
      (by omega) (by omega) (by omega) (by omega))
    have hq_le : TQ a.1 a.2.2.2.1.length (encList encBits a.2.2.2.2).length ≤ tq a :=
      le_mono2D (TQ a.1) _ _
    gcongr
  · rcases a with ⟨k, pk, bit, st, transc⟩
    simp [lorStep, lorStepOn, ProbComp.eval_bind, ProbComp.eval_map]

/-- Explicit recursive step-budget recurrence for `i` remaining iterations of `lorStep`. -/
private def lorIterTime (c0 d0 cg dg : ℕ) (stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, κ, lpk, lst, ltr => c0 * (2 * κ + 2 * lpk + 2 * lst + ltr + 8) ^ d0
  | i + 1, κ, lpk, lst, ltr =>
    let len := 2 * κ + 2 * lpk + 2 * lst + ltr + 7
    let nextLen := 2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1
    6 * len + 2 * stepTime κ lpk lst ltr +
      2 * (cg * (2 * len + 1 + nextLen + 1) ^ dg) +
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk (sg κ lpk lst ltr) (tg κ lpk lst ltr) + 12

/-- `lorIterTime` is monotone in `(lst, ltr)` whenever `stepTime`, `sg`, and `tg` are monotone in
`(lst, ltr)`. -/
private theorem lorIterTime_mono {c0 d0 cg dg : ℕ} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hstep : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂)
    (hsg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂)
    (htg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) :
    ∀ i κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk a₁ a₂ ≤
        lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk b₁ b₂
  | 0, _, _, _, _, _, _, h₁, h₂ => by
    dsimp only [lorIterTime]
    exact Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0)
  | i + 1, κ, lpk, a₁, b₁, a₂, b₂, h₁, h₂ => by
    dsimp only [lorIterTime]
    have hs := hstep κ lpk h₁ h₂
    have hsg' := hsg κ lpk h₁ h₂
    have htg' := htg κ lpk h₁ h₂
    have hcg : cg * (2 * (2 * κ + 2 * lpk + 2 * a₁ + a₂ + 7) + 1 +
          (2 * sg κ lpk a₁ a₂ + tg κ lpk a₁ a₂ + 1) + 1) ^ dg ≤
        cg * (2 * (2 * κ + 2 * lpk + 2 * b₁ + b₂ + 7) + 1 +
          (2 * sg κ lpk b₁ b₂ + tg κ lpk b₁ b₂ + 1) + 1) ^ dg :=
      Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
    have hi := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hstep hsg htg i κ lpk _ _ _ _
      hsg' htg'
    omega

/-- Inside an invariant box `(lst ≤ st0 + (q - i) * stGrow, ltr ≤ (q - i) * trStep)`,
`lorIterTime` grows only linearly in `i`. -/
private theorem lorIterTime_le_box {c0 d0 cg dg : ℕ} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ}
    {κ lpk q st0 stGrow trStep stepMax : ℕ}
    (hsg : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep → sg κ lpk lst ltr ≤ lst + stGrow)
    (htg : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep → tg κ lpk lst ltr ≤ ltr + trStep)
    (hstep : ∀ lst ltr, lst ≤ st0 + q * stGrow → ltr ≤ q * trStep →
      stepTime κ lpk lst ltr ≤ stepMax) :
    ∀ i, i ≤ q → ∀ lst ltr, lst ≤ st0 + (q - i) * stGrow → ltr ≤ (q - i) * trStep →
      lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk lst ltr ≤
        let lenMax := 2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7
        let nextMax := 2 * (st0 + q * stGrow) + q * trStep + 1
        c0 * (lenMax + 1) ^ d0 +
          i * (6 * lenMax + 2 * stepMax + 2 * (cg * (2 * lenMax + 1 + nextMax + 1) ^ dg) + 12)
  | 0, _, lst, ltr, hst, htr => by
    dsimp only [lorIterTime]
    have hm₁ : lst ≤ st0 + q * stGrow := hst.trans (by simp)
    have hm₂ : ltr ≤ q * trStep := htr.trans (by simp)
    refine le_trans (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (by omega) d0))
      (Nat.le_add_right _ _)
  | i + 1, hi, lst, ltr, hst, htr => by
    dsimp only [lorIterTime]
    have hmul₁ : (q - i) * stGrow = (q - (i + 1)) * stGrow + stGrow := by
      rw [show q - i = (q - (i + 1)) + 1 by omega, Nat.succ_mul]
    have hmul₂ : (q - i) * trStep = (q - (i + 1)) * trStep + trStep := by
      rw [show q - i = (q - (i + 1)) + 1 by omega, Nat.succ_mul]
    have hstQ : lst ≤ st0 + q * stGrow :=
      hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htrQ : ltr ≤ q * trStep := htr.trans (Nat.mul_le_mul_right _ (by omega))
    have hnextSt : sg κ lpk lst ltr ≤ st0 + (q - i) * stGrow :=
      (hsg lst ltr hstQ htrQ).trans (by omega)
    have hnextTr : tg κ lpk lst ltr ≤ (q - i) * trStep :=
      (htg lst ltr hstQ htrQ).trans (by omega)
    have hsgQ : sg κ lpk lst ltr ≤ st0 + q * stGrow :=
      hnextSt.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htgQ : tg κ lpk lst ltr ≤ q * trStep :=
      hnextTr.trans (Nat.mul_le_mul_right _ (by omega))
    have hih := @lorIterTime_le_box c0 d0 cg dg stepTime sg tg κ lpk q st0 stGrow trStep stepMax
      hsg htg hstep i (by omega) _ _ hnextSt hnextTr
    have hs := hstep lst ltr hstQ htrQ
    have hcg : cg * (2 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 1 +
          (2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1) + 1) ^ dg ≤
        cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 1 +
          (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg :=
      Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)
    have hlen : 2 * κ + 2 * lpk + 2 * lst + ltr + 7 ≤
        2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7 := by omega
    have hsucc : (i + 1) * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) =
        i * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) +
        (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
          2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
            1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) + 12) := Nat.succ_mul i _
    calc lorIterTime c0 d0 cg dg stepTime sg tg (i + 1) κ lpk lst ltr
        = 6 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 2 * stepTime κ lpk lst ltr +
            2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * lst + ltr + 7) + 1 +
              (2 * sg κ lpk lst ltr + tg κ lpk lst ltr + 1) + 1) ^ dg) +
            lorIterTime c0 d0 cg dg stepTime sg tg i κ lpk (sg κ lpk lst ltr) (tg κ lpk lst ltr) +
            12 := rfl
      _ ≤ 6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 2 * stepMax +
            2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) + 1 +
              (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) +
            (c0 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7 + 1) ^ d0 +
              i * (6 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) + q * trStep + 7) +
                2 * stepMax + 2 * (cg * (2 * (2 * κ + 2 * lpk + 2 * (st0 + q * stGrow) +
                  q * trStep + 7) + 1 + (2 * (st0 + q * stGrow) + q * trStep + 1) + 1) ^ dg) +
                12)) + 12 := by gcongr
      _ = _ := by rw [hsucc]; ring

/-- Concrete halting realization of a fixed `q`-round adaptive loop `lorRun ... q` over arbitrary
monotone step and state/transcript growth envelopes, with universal polynomial constants
`(c0, d0, cg, dg)` independent of the scheme, adversary, and query count. -/
private theorem computesInTimeOn_lorRunConst_succ {Msg : Type} {c0 d0 cg dg : ℕ}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ} {q : ℕ}
    (hstep : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) =>
        stepTime a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hsg_supp : ∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) next,
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      next.1.length ≤
        sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
    (htg_supp : ∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool))) next,
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      (encList encBits next.2).length ≤
        tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
    (hm_step : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂)
    (hm_sg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂)
    (hm_tg : ∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂)
    (hG : ComputableInTimeAndSpace
      (fun p : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) ×
          (List Bool × List (List Bool)) => (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
      (encProd encLoRRunInput encLoRLoopState) encLoRRunInput
      (fun p => cg * ((encProd encLoRRunInput encLoRLoopState p).length + 1) ^ dg)
      (fun p => cg * ((encProd encLoRRunInput encLoRLoopState p).length + 1) ^ dg))
    (ih : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => lorIterTime c0 d0 cg dg stepTime sg tg q
        a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorRun encrypt adversary a.1 a.2.1 a.2.2.1 q a.2.2.2)) :
    ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => lorIterTime c0 d0 cg dg stepTime sg tg (q + 1)
        a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorRun encrypt adversary a.1 a.2.1 a.2.2.1 (q + 1) a.2.2.2) := by
  have hpre := ih.preprocess hG
  have hrec := ComputesInTimeOn.bind_with
    (second := fun (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)) =>
      lorRun encrypt adversary a.1 a.2.1 a.2.2.1 q next)
    hstep hpre
    (t₂' := fun a =>
      let len := (encLoRRunInput a).length
      let sgV := sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length
      let tgV := tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length
      2 * (cg * (2 * len + 1 + (2 * sgV + tgV + 1) + 1) ^ dg) +
        lorIterTime c0 d0 cg dg stepTime sg tg q a.1 a.2.1.length sgV tgV + 4)
    fun a next hnext => by
      have hlen : (encProd encLoRRunInput encLoRLoopState (a, next)).length + 1 ≤
          2 * (encLoRRunInput a).length + 1 +
            (2 * sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length +
              tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length + 1) +
            1 := by
        have hs := hsg_supp a next hnext
        have ht := htg_supp a next hnext
        have h1 : (encProd encLoRRunInput encLoRLoopState (a, next)).length =
            2 * (encLoRRunInput a).length + 1 +
              (2 * next.1.length + 1 + (encList encBits next.2).length) := by
          simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit,
            encBits_apply]
        omega
      have hcg := Nat.mul_le_mul_left cg (Nat.pow_le_pow_left hlen dg)
      have hit := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step hm_sg hm_tg q
        a.1 a.2.1.length _ _ _ _ (hsg_supp a next hnext) (htg_supp a next hnext)
      rcases a with ⟨κ', pk', bit', loop⟩
      dsimp only at hcg hit ⊢
      omega
  refine (hrec.mono fun ⟨κ', pk', bit', loop⟩ => ?_).congr fun a => ?_
  · have hlen1 : (encLoRRunInput (κ', pk', bit', loop)).length + 1 ≤
        2 * κ' + 2 * pk'.length + 2 * loop.1.length + (encList encBits loop.2).length + 8 := by
      rw [length_encLoRRunInput]; omega
    have hlen' : (encLoRRunInput (κ', pk', bit', loop)).length ≤
        2 * κ' + 2 * pk'.length + 2 * loop.1.length + (encList encBits loop.2).length + 7 := by
      omega
    have hc0 := Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hlen1 d0)
    have hcg' := Nat.mul_le_mul_left cg (Nat.pow_le_pow_left
      (show 2 * (encLoRRunInput (κ', pk', bit', loop)).length + 1 +
          (2 * sg κ' pk'.length loop.1.length (encList encBits loop.2).length +
            tg κ' pk'.length loop.1.length (encList encBits loop.2).length + 1) + 1 ≤
        2 * (2 * κ' + 2 * pk'.length + 2 * loop.1.length +
          (encList encBits loop.2).length + 7) + 1 +
          (2 * sg κ' pk'.length loop.1.length (encList encBits loop.2).length +
            tg κ' pk'.length loop.1.length (encList encBits loop.2).length + 1) + 1 by omega) dg)
    dsimp only [lorIterTime]
    omega
  · simp only [lorRun, lorRunOn, OracleComp.iterate_succ_bind]

/-- Concrete halting realization of the `q`-step adaptive left-or-right loop `lorRun` under
monotone step and state/transcript growth envelopes, with universal polynomial constants
`(c0, d0, cg, dg)` independent of the scheme, adversary, and query count. -/
private theorem computesInTimeOn_lorRunConst {Msg : Type} :
    ∃ c0 d0 cg dg : ℕ,
      ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
        {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            stepTime k pk.length st.length (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
        (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
          (next : List Bool × List (List Bool)),
          next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
          next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
        (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
          (next : List Bool × List (List Bool)),
          next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
          (encList encBits next.2).length ≤
            tg k pk.length st.length (encList encBits transc).length) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
          stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
        (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
        ∀ q : ℕ,
          ComputesInTimeOn encLoRRunInput encLoRLoopState
            (fun ⟨k, pk, _, st, transc⟩ =>
              lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
                (encList encBits transc).length)
            (fun ⟨k, pk, bit, st, transc⟩ =>
              lorRun encrypt adversary k pk bit q (st, transc)) := by
  obtain ⟨c0, d0, hId⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun a : ℕ × List Bool × Bool × (List Bool × List (List Bool)) => a.2.2.2)
        encLoRRunInput encLoRLoopState by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  obtain ⟨cg, dg, hG⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun p : (ℕ × List Bool × Bool × (List Bool × List (List Bool))) ×
            (List Bool × List (List Bool)) => (p.1.1, p.1.2.1, p.1.2.2.1, p.2))
        (encProd encLoRRunInput encLoRLoopState) encLoRRunInput by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  refine ⟨c0, d0, cg, dg, fun {encrypt adversary stepTime sg tg}
      hstep hsg_supp htg_supp hm_step hm_sg hm_tg q => ?_⟩
  induction q with
  | zero =>
    refine (hId.computesInTimeOn.mono fun ⟨κ', pk', bit', loop⟩ => ?_).congr
      fun ⟨κ', pk', bit', st, transc⟩ => ?_
    · refine Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left ?_ d0)
      rw [length_encLoRRunInput]
      omega
    · simp [lorRun, lorRunOn, OracleComp.iterate_zero]
  | succ q ih =>
    exact computesInTimeOn_lorRunConst_succ hstep
      (fun a next => hsg_supp a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 next)
      (fun a next => htg_supp a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 next)
      hm_step hm_sg hm_tg hG ih

private def goodSg (TQ : ℕ → ℕ → ℕ → ℕ) (κ_target pkMax stMax trMax stGrow : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun κ lpk lst ltr =>
    if κ = κ_target ∧ lpk ≤ pkMax ∧ lst ≤ stMax ∧ ltr ≤ trMax then
      Nat.min (lst + stGrow) (mono2D (TQ κ) lst ltr)
    else
      max (lst + stGrow) (mono2D (TQ κ) lst ltr)

private theorem goodSg_mono (TQ : ℕ → ℕ → ℕ → ℕ) (κ₀ pkM stM trM sg₀ κ lpk : ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    goodSg TQ κ₀ pkM stM trM sg₀ κ lpk a₁ a₂ ≤ goodSg TQ κ₀ pkM stM trM sg₀ κ lpk b₁ b₂ := by
  have hmono := mono2D_mono (TQ κ) h₁ h₂
  unfold goodSg
  split_ifs with hA hB1 hB2
  · exact Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans (by omega),
      (Nat.min_le_right _ (mono2D (TQ κ) a₁ a₂)).trans hmono⟩
  · exact (Nat.min_le_left _ _).trans ((by omega : a₁ + sg₀ ≤ b₁ + sg₀).trans (Nat.le_max_left _ _))
  · exfalso; exact hA ⟨hB2.1, hB2.2.1, h₁.trans hB2.2.2.1, h₂.trans hB2.2.2.2⟩
  · exact Nat.max_le.mpr ⟨(by omega : a₁ + sg₀ ≤ b₁ + sg₀).trans (Nat.le_max_left _ _),
      hmono.trans (Nat.le_max_right _ _)⟩

private def goodTg (TQ te : ℕ → ℕ → ℕ → ℕ) (κ_target pkMax stMax trMax ctMax : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  fun κ lpk lst ltr =>
    ltr + (2 * (if κ = κ_target ∧ lpk ≤ pkMax ∧ lst ≤ stMax ∧ ltr ≤ trMax then ctMax
      else max ctMax (mono2D (te κ) lpk (mono2D (TQ κ) lst ltr))) + 1)

private theorem goodTg_mono (TQ te : ℕ → ℕ → ℕ → ℕ) (κ₀ pkM stM trM ctM κ lpk : ℕ)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    goodTg TQ te κ₀ pkM stM trM ctM κ lpk a₁ a₂ ≤
      goodTg TQ te κ₀ pkM stM trM ctM κ lpk b₁ b₂ := by
  have hmono := mono2D_mono (te κ) (le_rfl : lpk ≤ lpk) (mono2D_mono (TQ κ) h₁ h₂)
  unfold goodTg
  split_ifs with hA hB1 hB2
  · omega
  · have : ctM ≤ max ctM (mono2D (te κ) lpk (mono2D (TQ κ) b₁ b₂)) := Nat.le_max_left _ _
    omega
  · exfalso; exact hA ⟨hB2.1, hB2.2.1, h₁.trans hB2.2.2.1, h₂.trans hB2.2.2.2⟩
  · have : max ctM (mono2D (te κ) lpk (mono2D (TQ κ) a₁ a₂)) ≤
        max ctM (mono2D (te κ) lpk (mono2D (TQ κ) b₁ b₂)) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _, hmono.trans (Nat.le_max_right _ _)⟩
    omega

/-- Bound `choice.state`'s length by the total length of `encChoiceOut encMsg choice`. -/
theorem encChoiceOut_state_length_le {Msg : Type} (encMsg : Msg ↪ List Bool)
    (choice : ChoiceOut Msg) :
    (ChoiceOut.state choice).length ≤ (encChoiceOut encMsg choice).length := by
  simp only [encChoiceOut, ChoiceOut.state, encProd_apply, List.length_append, length_delimit,
    encBits_apply]
  omega

private theorem lorRun_invariant {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ)
    {pk : List Bool} (hpk : pk.length ≤ pkLen κ) (bit : Bool)
    {st0 : List Bool} (hst0 : st0.length ≤ r.start) :
    ∀ i ≤ q, ∀ final ∈
        (ProbComp.eval (lorRun encrypt adversary κ pk bit i (st0, []))).support,
      final.1.length ≤ r.start + i * r.stateGrowth ∧
        (encList encBits final.2).length ≤ i * (2 * ctLen κ + 1)
  | 0, _, final, hfinal => by
    simp only [lorRun, lorRunOn, OracleComp.iterate_zero, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hfinal
    subst hfinal; simp [hst0]
  | i + 1, hi, final, hfinal => by
    simp only [lorRun, lorRunOn, OracleComp.iterate_succ, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hfinal
    obtain ⟨mid, hmid, hstep⟩ := hfinal
    have hinv := lorRun_invariant hadv hct hpk bit hst0 i (by omega) mid hmid
    simp only [lorStepOn, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hstep
    obtain ⟨choice, hchoice, c, hc, rfl⟩ := hstep
    have hstMid : mid.1.length ≤ r.start + q * r.stateGrowth :=
      hinv.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    have htrMid : (encList encBits mid.2).length ≤ q * (2 * ctLen κ + 1) :=
      hinv.2.trans (Nat.mul_le_mul_right _ (by omega))
    have hstNext := hadv.2.2.2 mid.1 mid.2 choice hstMid htrMid hchoice
    obtain ⟨TQ, hTQ, hTQcomp⟩ := hadv.2.1
    have hmLen : (encMsg (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).length ≤
        r.query :=
      (encChoiceOut_msg_length_le encMsg choice bit).trans
        ((hTQcomp.length_le (κ, mid.1, mid.2) hchoice).trans (hTQ _ hstMid _ htrMid))
    have hcLen := hct pk _ c hpk hmLen hc
    refine ⟨?_, ?_⟩
    · dsimp only; rw [Nat.succ_mul]; omega
    · dsimp only
      simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
      have hmul : (i + 1) * (2 * ctLen κ + 1) = i * (2 * ctLen κ + 1) + (2 * ctLen κ + 1) :=
        Nat.succ_mul i (2 * ctLen κ + 1)
      omega

private theorem lorStep_sg_tg_supp {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {adversary : LoRAdversaryOf Msg}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    {TQ te : ℕ → ℕ → ℕ → ℕ}
    (hTQ : ∀ l₁ ≤ r.start + q * r.stateGrowth, ∀ l₂ ≤ q * (2 * ctLen κ + 1), TQ κ l₁ l₂ ≤ r.query)
    (hTQcomp : ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
      (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
      (fun p => adversary.query p.1 p.2.1 p.2.2))
    (hsg : ∀ st tr choice, st.length ≤ r.start + q * r.stateGrowth →
      (encList encBits tr).length ≤ q * (2 * ctLen κ + 1) →
      choice ∈ (ProbComp.eval (adversary.query κ st tr)).support →
      (ChoiceOut.state choice).length ≤ st.length + r.stateGrowth)
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    (∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)),
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      next.1.length ≤
        sg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length) ∧
    (∀ (a : ℕ × List Bool × Bool × (List Bool × List (List Bool)))
        (next : List Bool × List (List Bool)),
      next ∈ (ProbComp.eval (lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2)).support →
      (encList encBits next.2).length ≤
        tg a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length) := by
  intro stMax trMax sg tg
  refine ⟨fun a next hnext => ?_, fun a next hnext => ?_⟩ <;>
    (simp only [lorStep, lorStepOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hnext;
      obtain ⟨choice, hchoice, c, hc, rfl⟩ := hnext)
  · have hchLen : (ChoiceOut.state choice).length ≤
        mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length :=
      ((encChoiceOut_state_length_le encMsg choice).trans
        (hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice)).trans
        (le_mono2D (TQ a.1) _ _)
    dsimp only [sg]; unfold goodSg
    split_ifs with hgood
    · rcases hgood with ⟨rfl, _, hst, htr⟩
      exact Nat.le_min.mpr ⟨hsg _ _ _ hst htr hchoice, hchLen⟩
    · exact Nat.le_trans hchLen (Nat.le_max_right _ _)
  · have hcLen : c.length ≤ mono2D (te a.1) a.2.1.length
        (mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length) :=
      (hencrypt.length_le (a.1, a.2.1,
          if a.2.2.1 then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) hc).trans
        ((le_mono2D (te a.1) _ _).trans
          (mono2D_mono (te a.1) le_rfl ((encChoiceOut_msg_length_le encMsg choice a.2.2.1).trans
            ((hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans
              (le_mono2D (TQ a.1) _ _)))))
    have hcBound : c.length ≤ if a.1 = κ ∧ a.2.1.length ≤ pkLen κ ∧
        a.2.2.2.1.length ≤ stMax ∧ (encList encBits a.2.2.2.2).length ≤ trMax then ctLen κ
        else max (ctLen κ) (mono2D (te a.1) a.2.1.length
          (mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length)) := by
      split_ifs with hgood
      · rcases hgood with ⟨rfl, hpk, hst, htr⟩
        have hm := (encChoiceOut_msg_length_le encMsg choice a.2.2.1).trans
          ((hTQcomp.length_le (a.1, a.2.2.2.1, a.2.2.2.2) hchoice).trans (hTQ _ hst _ htr))
        exact hct a.2.1 _ c hpk hm hc
      · exact Nat.le_trans hcLen (Nat.le_max_right _ _)
    dsimp only [tg, goodTg]
    simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
    omega

private theorem goodSg_le_box_of_le (TQ : ℕ → ℕ → ℕ → ℕ) {κ pkM lpk stM trM sg₀ lst ltr : ℕ}
    (hlpk : lpk ≤ pkM) (hlst : lst ≤ stM) (hltr : ltr ≤ trM) :
    goodSg TQ κ pkM stM trM sg₀ κ lpk lst ltr ≤ lst + sg₀ := by
  unfold goodSg
  split_ifs with hgood
  · exact Nat.min_le_left _ _
  · exfalso; exact hgood ⟨rfl, hlpk, hlst, hltr⟩

private theorem goodTg_le_box_of_le (TQ te : ℕ → ℕ → ℕ → ℕ)
    {κ pkM lpk stM trM ctM lst ltr : ℕ}
    (hlpk : lpk ≤ pkM) (hlst : lst ≤ stM) (hltr : ltr ≤ trM) :
    goodTg TQ te κ pkM stM trM ctM κ lpk lst ltr ≤ ltr + (2 * ctM + 1) := by
  unfold goodTg
  split_ifs with hgood
  · exact le_rfl
  · exfalso; exact hgood ⟨rfl, hlpk, hlst, hltr⟩

private theorem length_encKeyed (κ : ℕ) (pk : List Bool) :
    (encProd encUnary encBits (κ, pk)).length = 2 * κ + 1 + pk.length := by
  simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
    List.length_replicate]

private theorem length_encKeyBit (κ : ℕ) (pk : List Bool) (bit : Bool) :
    (encProd (encProd encUnary encBits) encBool ((κ, pk), bit)).length =
      4 * κ + 2 * pk.length + 4 := by
  simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
    encBool_apply, List.length_replicate, List.length_singleton]
  omega

private theorem lorKey_q_terms (κ pkM tS tQ tG q stG ctM teM : ℕ) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    q ≤ B ∧ q * stG ≤ B ∧ q * ctM ≤ B ∧ nextM ≤ 7 * B := by
  intro B nextM
  have hq : q ≤ B :=
    (Nat.le_mul_of_pos_right q (by omega : 0 < stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqsg : q * stG ≤ B :=
    (Nat.mul_le_mul_left q (by omega : stG ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hqct : q * ctM ≤ B :=
    (Nat.mul_le_mul_left q (by omega : ctM ≤ stG + ctM + 1)).trans (by dsimp only [B]; omega)
  have hnextM : nextM ≤ 7 * B := by
    rw [show nextM = 2 * tS + 2 * (q * stG) + 2 * (q * ctM) + q + 1 by
      dsimp only [nextM]; ring]
    dsimp only [B]; omega
  exact ⟨hq, hqsg, hqct, hnextM⟩

private theorem lorKey_box_iter (cs ds c0 d0 cg dg D κ pkM tS tQ tG q stG ctM teM : ℕ)
    (hD : 2 ≤ D) (hds : ds + 1 ≤ D) (hd0 : d0 ≤ D) (hdg : dg + 1 ≤ D) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) ≤
      (c0 * 21 ^ d0 + 132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by
  intro B lenM nextM stepM
  have hB : 1 ≤ B := by dsimp only [B]; omega
  obtain ⟨hq, hqsg, hqct, hnextM⟩ := lorKey_q_terms κ pkM tS tQ tG q stG ctM teM
  have hlenM : lenM ≤ 20 * B := by
    rw [show lenM = 2 * κ + 2 * pkM + 2 * tS + 2 * (q * stG) + 2 * (q * ctM) + q + 7 by
      dsimp only [lenM]; ring]
    dsimp only [B] at hB ⊢; omega
  have hBM : B * B ^ (D - 1) = B ^ D := by rw [← pow_succ', show D - 1 + 1 = D by omega]
  have hBM1 : B * B ≤ B ^ D :=
    calc B * B = B * B ^ 1 := by rw [pow_one]
      _ ≤ B * B ^ (D - 1) := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hB (by omega))
      _ = B ^ D := hBM
  have hstepM : stepM ≤ cs * 24 ^ ds * B ^ (D - 1) := by
    dsimp only [stepM]
    exact mul_pow_le_lin hB (by omega) (by dsimp only [B]; omega)
  have hcgM : cg * (2 * lenM + 1 + nextM + 1) ^ dg ≤ cg * 49 ^ dg * B ^ (D - 1) :=
    mul_pow_le_lin hB (by omega) (by omega)
  have h0 : c0 * (lenM + 1) ^ d0 ≤ c0 * 21 ^ d0 * B ^ D :=
    mul_pow_le_lin hB hd0 (by omega)
  have hqB : q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) ≤
      (132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D :=
    calc q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
        ≤ B * (132 * B + 2 * (cs * 24 ^ ds * B ^ (D - 1)) +
            2 * (cg * 49 ^ dg * B ^ (D - 1))) := by
          refine Nat.mul_le_mul hq ?_
          have h6l : 6 * lenM + 12 ≤ 132 * B := by omega
          have h2s : 2 * stepM ≤ 2 * (cs * 24 ^ ds * B ^ (D - 1)) := Nat.mul_le_mul_left 2 hstepM
          have h2c : 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) ≤
              2 * (cg * 49 ^ dg * B ^ (D - 1)) := Nat.mul_le_mul_left 2 hcgM
          omega
      _ = 132 * (B * B) + 2 * cs * 24 ^ ds * (B * B ^ (D - 1)) +
            2 * cg * 49 ^ dg * (B * B ^ (D - 1)) := by ring
      _ ≤ 132 * B ^ D + 2 * cs * 24 ^ ds * B ^ D + 2 * cg * 49 ^ dg * B ^ D := by rw [hBM]; gcongr
      _ = _ := by ring
  calc c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
      ≤ c0 * 21 ^ d0 * B ^ D + (132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by gcongr
    _ = _ := by ring

private theorem lorKey_box_guessM (cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ)
    (κ pkM tS tQ tG q stG ctM teM D : ℕ)
    (hds : ds + 1 ≤ D) (hd0 : d0 ≤ D) (hdg : dg + 1 ≤ D)
    (hPS : dPS ≤ D) (hPR : dPR ≤ D) (hPG : dPG ≤ D) (hD2 : 2 ≤ D) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkM + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + tS + 4
    let midM := 2 * inM + 1 + tS
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let guessM := 6 * inM + 2 * runM +
      (2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) + tG + 4) + 8
    guessM ≤ (2 * cPG * 31 ^ dPG + 4 * cPR * 23 ^ dPR + 8 * cPS * 11 ^ dPS +
      2 * c0 * 21 ^ d0 + 4 * cs * 24 ^ ds + 4 * cg * 49 ^ dg + 530) * B ^ D := by
  intro B lenM nextM stepM iterM inM psM midM runM endM guessM
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hpB : B ≤ B ^ D := Nat.le_self_pow (by omega : D ≠ 0) B
  obtain ⟨hq, hqsg, hqct, hendM⟩ := lorKey_q_terms κ pkM tS tQ tG q stG ctM teM
  have hiterM := lorKey_box_iter cs ds c0 d0 cg dg D κ pkM tS tQ tG q stG ctM teM hD2 hds hd0 hdg
  have hps0 := mul_pow_le_lin hB hPS (by dsimp only [inM, B]; omega : inM + 1 ≤ 11 * B)
    (c := cPS)
  have hpsM : psM ≤ (2 * cPS * 11 ^ dPS + 5) * B ^ D :=
    calc psM = 2 * (cPS * (inM + 1) ^ dPS) + (tS + 4) := by dsimp only [psM]; ring
      _ ≤ 2 * (cPS * 11 ^ dPS * B ^ D) + 5 * B :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hps0) (by dsimp only [B]; omega)
      _ ≤ 2 * (cPS * 11 ^ dPS * B ^ D) + 5 * B ^ D := by gcongr
      _ = _ := by ring
  have hpr0 := mul_pow_le_lin hB hPR (by dsimp only [midM, inM, B]; omega : midM + 1 ≤ 23 * B)
    (c := cPR)
  have hrunM : runM ≤ (2 * cPR * 23 ^ dPR + 4 * cPS * 11 ^ dPS + c0 * 21 ^ d0 +
      2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg + 214) * B ^ D :=
    calc runM = (6 * inM + 4 + 8) + 2 * psM + 2 * (cPR * (midM + 1) ^ dPR) + iterM := by
          dsimp only [runM]; ring
      _ ≤ 72 * B + 2 * psM + 2 * (cPR * 23 ^ dPR * B ^ D) + iterM := by
          gcongr; dsimp only [inM, B]; omega
      _ ≤ 72 * B ^ D + 2 * ((2 * cPS * 11 ^ dPS + 5) * B ^ D) + 2 * (cPR * 23 ^ dPR * B ^ D) +
            (c0 * 21 ^ d0 + 132 + 2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg) * B ^ D := by gcongr
      _ = _ := by ring
  have hpg0 := mul_pow_le_lin hB hPG
    (by dsimp only [inM, B]; omega : 2 * inM + 1 + endM + 1 ≤ 31 * B) (c := cPG)
  calc guessM = (6 * inM + tG + 4 + 8) + 2 * runM + 2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) :=
        by dsimp only [guessM]; ring
    _ ≤ 102 * B + 2 * runM + 2 * (cPG * 31 ^ dPG * B ^ D) := by
        gcongr; dsimp only [inM, B]; omega
    _ ≤ 102 * B ^ D + 2 * ((2 * cPR * 23 ^ dPR + 4 * cPS * 11 ^ dPS + c0 * 21 ^ d0 +
          2 * cs * 24 ^ ds + 2 * cg * 49 ^ dg + 214) * B ^ D) +
          2 * (cPG * 31 ^ dPG * B ^ D) := by gcongr
    _ = _ := by ring

private theorem lorKey_box_arith (cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG cPX dPX : ℕ)
    (κ pkM tS tQ tG q stG ctM teM : ℕ) :
    let B := κ + pkM + tS + tQ + tG + q * (stG + ctM + 1) + teM + 1
    let lenM := 2 * κ + 2 * pkM + 2 * (tS + q * stG) + q * (2 * ctM + 1) + 7
    let nextM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let stepM := cs * (lenM + tQ + teM + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkM + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + tS + 4
    let midM := 2 * inM + 1 + tS
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (tS + q * stG) + q * (2 * ctM + 1) + 1
    let guessM := 6 * inM + 2 * runM +
      (2 * (cPG * (2 * inM + 1 + endM + 1) ^ dPG) + tG + 4) + 8
    let keyIn := 2 * κ + 1 + pkM
    let total := 6 * keyIn + 2 + (6 * (2 * keyIn + 2) + 2 * guessM +
      cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX + 8) + 8
    total ≤
      (1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
        8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX) *
        B ^ (2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX)))))) := by
  intro B lenM nextM stepM iterM inM psM midM runM endM guessM keyIn total
  have hB : 1 ≤ B := by dsimp only [B]; omega
  set D := 2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX)))))
  have hpB : B ≤ B ^ D := Nat.le_self_pow (by omega : D ≠ 0) B
  have hguessM := lorKey_box_guessM cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG κ pkM tS tQ tG q
    stG ctM teM D (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx_base : 2 * (2 * keyIn + 2) + 4 ≤ 24 * B := by dsimp only [keyIn, B]; omega
  have hx0 : cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX ≤ cPX * 24 ^ dPX * B ^ D :=
    (Nat.mul_le_mul_left cPX (Nat.pow_le_pow_left hx_base dPX)).trans
      (by
        rw [Nat.mul_pow, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega)))
  have hlin (a b c d e f g h : ℕ) :
      70 * h + 2 * ((2 * a + 4 * b + 8 * c + 2 * d + 4 * e + 4 * f + 530) * h) + g * h =
        (1130 + 16 * c + 8 * b + 4 * d + 8 * e + 8 * f + 4 * a + g) * h := by ring
  calc total = (6 * keyIn + 2 + 6 * (2 * keyIn + 2) + 8 + 8) + 2 * guessM +
          cPX * (2 * (2 * keyIn + 2) + 4) ^ dPX := by dsimp only [total]; ring
    _ ≤ 70 * B + 2 * guessM + cPX * 24 ^ dPX * B ^ D := by
        gcongr; dsimp only [keyIn, B]; omega
    _ ≤ 70 * B ^ D + 2 * ((2 * cPG * 31 ^ dPG + 4 * cPR * 23 ^ dPR + 8 * cPS * 11 ^ dPS +
          2 * c0 * 21 ^ d0 + 4 * cs * 24 ^ ds + 4 * cg * 49 ^ dg + 530) * B ^ D) +
          cPX * 24 ^ dPX * B ^ D := by gcongr
    _ = (1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
          8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX) *
            B ^ D := by
        simpa only [mul_assoc] using
          hlin (cPG * 31 ^ dPG) (cPR * 23 ^ dPR) (cPS * 11 ^ dPS) (c0 * 21 ^ d0)
            (cs * 24 ^ ds) (cg * 49 ^ dg) (cPX * 24 ^ dPX) (B ^ D)

private theorem lorDistPlumbing {Msg : Type} {_encMsg : Msg ↪ List Bool} :
    ∃ cPS dPS cPR dPR cPG dPG : ℕ,
      (∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
        ComputesInTime encBits TS adversary.start →
        ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
          (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
            TS p.1.1 p.1.2.length + 4)
          (fun p => adversary.start p.1.1 p.1.2)) ∧
      ComputableInTimeAndSpace
        (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
        (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
        (fun q =>
          cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
            dPR)
        (fun q =>
          cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
            dPR) ∧
      (∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
        ComputesInTimeOn encLoRStageInput encBool
          (fun p => TG p.1 p.2.1.length (encList encBits p.2.2).length)
          (fun p => adversary.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn
          (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
          encBool
          (fun r =>
            2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
              encLoRLoopState r).length + 1) ^ dPG) +
            TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
          (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2)) := by
  obtain ⟨cPS, dPS, hPS⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => p.1)
        (encProd (encProd encUnary encBits) encBool) (encProd encUnary encBits) by fun_prop)
  obtain ⟨cPR, dPR, hPR⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
        (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput by
      dsimp only [encLoRRunInput, encLoRLoopState]; fun_prop)
  obtain ⟨cPG, dPG, hPG⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × Bool) × (List Bool × List (List Bool)) =>
          (r.1.1.1, r.2.1, r.2.2))
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
        encLoRStageInput by
      dsimp only [encLoRStageInput, encLoRLoopState]; fun_prop)
  refine ⟨cPS, dPS, cPR, dPR, cPG, dPG,
    fun TS adversary hTS => hTS.preprocess hPS,
    hPR,
    fun TG adversary hTG => hTG.preprocess hPG⟩

private theorem lorDist_runStage {Msg : Type} {encMsg : Msg ↪ List Bool}
    {cs ds c0 d0 cg dg cPS dPS cPR dPR : ℕ}
    (hStepFn : ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
      (adversary : LoRAdversaryOf Msg) (TQ te : ℕ → ℕ → ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.query p.1 p.2.1 p.2.2) →
      ComputesInTimeOn (encKeyedInput encMsg) encBits
        (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
        (fun p => encrypt p.1 p.2.1 p.2.2) →
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun a =>
          let tq := mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
          let teVal := mono2D (te a.1) a.2.1.length tq
          cs * ((encLoRRunInput a).length + tq + teVal + 2) ^ ds)
        (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hRunFn : ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
      {adversary : LoRAdversaryOf Msg} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun ⟨k, pk, _, st, transc⟩ =>
          stepTime k pk.length st.length (encList encBits transc).length)
        (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        (encList encBits next.2).length ≤
          tg k pk.length st.length (encList encBits transc).length) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
      ∀ q : ℕ,
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
              (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ =>
            lorRun encrypt adversary k pk bit q (st, transc)))
    (hStartFn : ∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
        (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
          TS p.1.1 p.1.2.length + 4)
        (fun p => adversary.start p.1.1 p.1.2))
    (hPR : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^ dPR)
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
          dPR))
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {te : ℕ → ℕ → ℕ → ℕ}
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let TQ := hadv.2.1.choose
    let TS := hadv.1.choose
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
      let tq := mono2D (TQ κ') lst ltr
      cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
    let tRun (κ' lpk stL : ℕ) : ℕ := lorIterTime c0 d0 cg dg stepTime sg tg q κ' lpk stL 0
    let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
    let psLen (κ' lpk : ℕ) : ℕ := 2 * (cPS * (inLen κ' lpk + 1) ^ dPS) + TS κ' lpk + 4
    let runLen (κ' lpk : ℕ) : ℕ :=
      6 * inLen κ' lpk + 2 * psLen κ' lpk +
        (2 * (cPR * (2 * inLen κ' lpk + 1 + TS κ' lpk + 1) ^ dPR) + tRun κ' lpk (TS κ' lpk) + 4) + 8
    ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encLoRLoopState
      (fun p => runLen p.1.1 p.1.2.length)
      (fun p => do
        let st₀ ← adversary.start p.1.1 p.1.2
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, [])) ∧
    (∀ κ' pk' bit st₀ final,
      final ∈ (ProbComp.eval (lorRun encrypt adversary κ' pk' bit q (st₀, []))).support →
      st₀.length ≤ TS κ' pk'.length →
      (encLoRLoopState final).length ≤ tRun κ' pk'.length (TS κ' pk'.length)) := by
  intro stMax trMax TQ TS sg tg stepTime tRun inLen psLen runLen
  obtain ⟨hTS, hTScomp⟩ := hadv.1.choose_spec
  obtain ⟨hTQ, hTQcomp⟩ := hadv.2.1.choose_spec
  have hm_step : ∀ κ' lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      stepTime κ' lpk a₁ a₂ ≤ stepTime κ' lpk b₁ b₂ := fun κ' lpk {a₁ b₁ a₂ b₂} h₁ h₂ => by
    have hq := mono2D_mono (TQ κ') h₁ h₂
    have he := mono2D_mono (te κ') (le_rfl : lpk ≤ lpk) hq
    exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
  have hstep₀ : ComputesInTimeOn encLoRRunInput encLoRLoopState
      (fun a => stepTime a.1 a.2.1.length a.2.2.2.1.length (encList encBits a.2.2.2.2).length)
      (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2) :=
    (hStepFn encrypt adversary TQ te hTQcomp hencrypt).mono fun a => by
      rcases a with ⟨κ', pk', bit', loop⟩
      dsimp only [stepTime]; rw [length_encLoRRunInput]
      exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
  have hSupp := lorStep_sg_tg_supp hTQ hTQcomp hadv.2.2.2 hencrypt hct
  have hrunBase := hRunFn hstep₀
    (fun k pk bit st transc next => hSupp.1 (k, pk, bit, (st, transc)) next)
    (fun k pk bit st transc next => hSupp.2 (k, pk, bit, (st, transc)) next)
    hm_step
    (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
    (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q
  have hrun₀ := hrunBase.preprocess hPR
  refine ⟨?_, fun κ' pk' bit st₀ final hfin hstL => ?_⟩
  · refine (ComputesInTimeOn.bind_with
      (second := fun (p : (ℕ × List Bool) × Bool) (st₀ : List Bool) =>
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, []))
      (hStartFn TS adversary hTScomp) hrun₀
      (t₂' := fun p => 2 * (cPR * (2 * inLen p.1.1 p.1.2.length + 1 +
          TS p.1.1 p.1.2.length + 1) ^ dPR) + tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length) + 4)
      fun p st₀ hst₀ => ?_).mono fun p => ?_
    · have hstL : st₀.length ≤ TS p.1.1 p.1.2.length := hTScomp.on.length_le p.1 hst₀
      have hlen : (encProd (encProd (encProd encUnary encBits) encBool) encBits (p, st₀)).length +
          1 ≤ 2 * inLen p.1.1 p.1.2.length + 1 + TS p.1.1 p.1.2.length + 1 := by
        have h1 : (encProd (encProd (encProd encUnary encBits) encBool) encBits (p, st₀)).length =
            2 * (encProd (encProd encUnary encBits) encBool p).length + 1 + st₀.length := by
          simp only [encProd_apply, List.length_append, length_delimit, encBits_apply]
        rw [length_encKeyBit p.1.1 p.1.2 p.2] at h1
        dsimp only [inLen]; omega
      have hit := @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step
        (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
        (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ))
        q p.1.1 p.1.2.length _ _ _ _ hstL (le_rfl : 0 ≤ 0)
      have hpow := Nat.mul_le_mul_left cPR (Nat.pow_le_pow_left hlen dPR)
      dsimp only [tRun, sg, tg, TS, TQ, stMax, trMax] at hstL hit hpow ⊢
      simp only [encList_nil, List.length_nil]
      omega
    · rw [length_encKeyBit p.1.1 p.1.2 p.2]
  · refine (hrunBase.length_le (κ', pk', bit, (st₀, [])) hfin).trans ?_
    dsimp only [tRun]; simp only [encList_nil, List.length_nil]
    exact @lorIterTime_mono c0 d0 cg dg stepTime sg tg hm_step
      (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
      (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q κ' pk'.length _ _ _ _ hstL
      (le_rfl : 0 ≤ 0)

private theorem lorDist_iterBound {Msg : Type} {encMsg : Msg ↪ List Bool}
    {te : ℕ → ℕ → ℕ → ℕ} {cs ds c0 d0 cg dg : ℕ}
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    {lpk : ℕ} (hlpk : lpk ≤ pkLen κ) :
    let stMax := r.start + q * r.stateGrowth
    let trMax := q * (2 * ctLen κ + 1)
    let TS := hadv.1.choose; let TQ := hadv.2.1.choose
    let sg := goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth
    let tg := goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)
    let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
      let tq := mono2D (TQ κ') lst ltr
      cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
    let lenM := 2 * κ + 2 * pkLen κ + 2 * stMax + trMax + 7
    let nextM := 2 * stMax + trMax + 1
    let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
    lorIterTime c0 d0 cg dg stepTime sg tg q κ lpk (TS κ lpk) 0 ≤
      c0 * (lenM + 1) ^ d0 +
        q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12) := by
  intro stMax trMax TS TQ sg tg stepTime lenM nextM stepM
  obtain ⟨hTS, _⟩ := hadv.1.choose_spec
  obtain ⟨hTQ, _⟩ := hadv.2.1.choose_spec
  refine le_trans (lorIterTime_mono (fun κ' lpk {a₁ b₁ a₂ b₂} h₁ h₂ => by
        have hq := mono2D_mono (TQ κ') h₁ h₂
        have he := mono2D_mono (te κ') (le_rfl : lpk ≤ lpk) hq
        exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
      (goodSg_mono TQ κ (pkLen κ) stMax trMax r.stateGrowth)
      (goodTg_mono TQ te κ (pkLen κ) stMax trMax (ctLen κ))
      q κ lpk (hTS lpk hlpk) (le_rfl : 0 ≤ 0)) ?_
  refine le_trans (lorIterTime_le_box (c0 := c0) (d0 := d0) (cg := cg) (dg := dg)
      (stepTime := stepTime) (sg := sg) (tg := tg) (stepMax := stepM)
      (fun _ _ => goodSg_le_box_of_le TQ hlpk)
      (fun _ _ => goodTg_le_box_of_le TQ te hlpk)
      (fun lst ltr hst htr => by
        have hqM : mono2D (TQ κ) lst ltr ≤ r.query := mono2D_le hTQ hst htr
        have heM := mono2D_mono (te κ) hlpk hqM
        dsimp only [stepTime, stepM]
        exact Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
      q le_rfl r.start 0 (by simp) (by simp)) ?_
  dsimp only [lenM, nextM, stepM, stMax, trMax]; gcongr

private theorem lorDist_guessStage_bind {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {cPG dPG : ℕ} {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource}
    {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ)
    {tRun : ℕ → ℕ → ℕ → ℕ} {runLen endBound : ℕ → ℕ → ℕ}
    (hRunStage : ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encLoRLoopState
      (fun p => runLen p.1.1 p.1.2.length)
      (fun p => do
        let st₀ ← adversary.start p.1.1 p.1.2
        lorRun encrypt adversary p.1.1 p.1.2 p.2 q (st₀, [])))
    (hFinLen : ∀ κ' pk' bit st₀ final,
      final ∈ (ProbComp.eval (lorRun encrypt adversary κ' pk' bit q (st₀, []))).support →
      st₀.length ≤ hadv.1.choose κ' pk'.length →
      (encLoRLoopState final).length ≤ tRun κ' pk'.length (hadv.1.choose κ' pk'.length))
    (hGuessFn : ∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.guess p.1 p.2.1 p.2.2) →
      ComputesInTimeOn
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState) encBool
        (fun r =>
          2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState r).length + 1) ^ dPG) +
          TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
        (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2))
    (hend : ∀ (κ' : ℕ) (pk : List Bool) (final : List Bool × List (List Bool)),
      (κ' = κ ∧ pk.length ≤ pkLen κ → final.1.length ≤ r.start + q * r.stateGrowth ∧
        (encList encBits final.2).length ≤ q * (2 * ctLen κ + 1)) →
      (encLoRLoopState final).length ≤ tRun κ' pk.length (hadv.1.choose κ' pk.length) →
      2 * (4 * κ' + 2 * pk.length + 4) + 1 + (encLoRLoopState final).length ≤
        2 * (4 * κ' + 2 * pk.length + 4) + 1 + endBound κ' pk.length) :
    let TS := hadv.1.choose
    let TG := hadv.2.2.1.choose
    let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
    ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
      (fun p => 6 * inLen p.1.1 p.1.2.length + 2 * runLen p.1.1 p.1.2.length +
        (2 * (cPG * ((2 * inLen p.1.1 p.1.2.length + 1 + endBound p.1.1 p.1.2.length) + 1) ^
          dPG) +
          (if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then r.guess
            else mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
              (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))) + 4) + 8)
      (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  intro TS TG inLen
  obtain ⟨hTS, hTScomp⟩ := hadv.1.choose_spec
  obtain ⟨hTG, hTGcomp⟩ := hadv.2.2.1.choose_spec
  refine (ComputesInTimeOn.bind_with
    (second := fun (p : (ℕ × List Bool) × Bool) (final : List Bool × List (List Bool)) =>
      adversary.guess p.1.1 final.1 final.2)
    hRunStage (hGuessFn TG adversary hTGcomp)
    (t₂' := fun p => 2 * (cPG * ((2 * inLen p.1.1 p.1.2.length + 1 +
        endBound p.1.1 p.1.2.length) + 1) ^ dPG) +
      (if p.1.1 = κ ∧ p.1.2.length ≤ pkLen κ then r.guess
        else mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
          (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))) + 4)
    fun p final hfinal => by
      simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hfinal
      obtain ⟨st₀, hst₀, hrunS⟩ := hfinal
      have hstL := hTScomp.on.length_le p.1 hst₀
      have hfinLen' : (encLoRLoopState final).length ≤
          tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length) :=
        hFinLen p.1.1 p.1.2 p.2 st₀ final hrunS hstL
      have h1 : (encLoRLoopState final).length =
          2 * final.1.length + 1 + (encList encBits final.2).length := by
        simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit,
          encBits_apply]
      have h2 : (encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState (p, final)).length =
          2 * inLen p.1.1 p.1.2.length + 1 + (encLoRLoopState final).length := by
        simp only [encProd_apply, List.length_append, length_delimit, inLen,
          encUnary_apply, encBits_apply, encBool_apply, List.length_replicate,
          List.length_singleton]
        omega
      have hprod := hend p.1.1 p.1.2 final
        (fun ⟨hk, hpk⟩ => by
          subst hk
          exact lorRun_invariant hadv hct hpk p.2 (hstL.trans (hTS _ hpk)) q le_rfl final hrunS)
        hfinLen'
      have hpg : cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState (p, final)).length + 1) ^ dPG ≤
          cPG * ((2 * inLen p.1.1 p.1.2.length + 1 + endBound p.1.1 p.1.2.length) + 1) ^ dPG := by
        rw [h2]
        exact Nat.mul_le_mul_left cPG
          (Nat.pow_le_pow_left (Nat.succ_le_succ hprod) dPG)
      split_ifs with hgood
      · rcases hgood with ⟨rfl, hpk⟩
        have hinv :=
          lorRun_invariant hadv hct hpk p.2 (hstL.trans (hTS _ hpk)) q le_rfl final hrunS
        have htg : TG p.1.1 final.1.length (encList encBits final.2).length ≤ r.guess :=
          hTG _ hinv.1 _ hinv.2
        dsimp only at htg hpg ⊢; omega
      · have htg : TG p.1.1 final.1.length (encList encBits final.2).length ≤
            mono2D (TG p.1.1) (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length))
              (tRun p.1.1 p.1.2.length (TS p.1.1 p.1.2.length)) :=
          (le_mono2D (TG p.1.1) _ _).trans (mono2D_mono (TG p.1.1) (by omega) (by omega))
        dsimp only at htg hpg ⊢; omega).mono (fun p => by
      rw [length_encKeyBit p.1.1 p.1.2 p.2]) |>.congr fun p => by
    simp only [lorDistinguisher, lorDistinguisherOn, ProbComp.eval_bind, bind_assoc]

private theorem lorDist_guessStage {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} {te : ℕ → ℕ → ℕ → ℕ}
    {cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ}
    (hStepFn : ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
      (adversary : LoRAdversaryOf Msg) (TQ te : ℕ → ℕ → ℕ → ℕ),
      ComputesInTimeOn encLoRStageInput (encChoiceOut encMsg)
        (fun p => TQ p.1 p.2.1.length (encList encBits p.2.2).length)
        (fun p => adversary.query p.1 p.2.1 p.2.2) →
      ComputesInTimeOn (encKeyedInput encMsg) encBits
        (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
        (fun p => encrypt p.1 p.2.1 p.2.2) →
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun a =>
          let tq := mono2D (TQ a.1) a.2.2.2.1.length (encList encBits a.2.2.2.2).length
          let teVal := mono2D (te a.1) a.2.1.length tq
          cs * ((encLoRRunInput a).length + tq + teVal + 2) ^ ds)
        (fun a => lorStep encrypt adversary a.1 a.2.1 a.2.2.1 a.2.2.2))
    (hRunFn : ∀ {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
      {adversary : LoRAdversaryOf Msg} {stepTime sg tg : ℕ → ℕ → ℕ → ℕ → ℕ},
      ComputesInTimeOn encLoRRunInput encLoRLoopState
        (fun ⟨k, pk, _, st, transc⟩ =>
          stepTime k pk.length st.length (encList encBits transc).length)
        (fun ⟨k, pk, bit, st, transc⟩ => lorStep encrypt adversary k pk bit (st, transc)) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        next.1.length ≤ sg k pk.length st.length (encList encBits transc).length) →
      (∀ (k : ℕ) (pk : List Bool) (bit : Bool) (st : List Bool) (transc : List (List Bool))
        (next : List Bool × List (List Bool)),
        next ∈ (ProbComp.eval (lorStep encrypt adversary k pk bit (st, transc))).support →
        (encList encBits next.2).length ≤
          tg k pk.length st.length (encList encBits transc).length) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → stepTime κ lpk a₁ a₂ ≤ stepTime κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → sg κ lpk a₁ a₂ ≤ sg κ lpk b₁ b₂) →
      (∀ κ lpk {a₁ b₁ a₂ b₂}, a₁ ≤ b₁ → a₂ ≤ b₂ → tg κ lpk a₁ a₂ ≤ tg κ lpk b₁ b₂) →
      ∀ q : ℕ,
        ComputesInTimeOn encLoRRunInput encLoRLoopState
          (fun ⟨k, pk, _, st, transc⟩ =>
            lorIterTime c0 d0 cg dg stepTime sg tg q k pk.length st.length
              (encList encBits transc).length)
          (fun ⟨k, pk, bit, st, transc⟩ =>
            lorRun encrypt adversary k pk bit q (st, transc)))
    (hStartFn : ∀ (TS : ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBits
        (fun p => 2 * (cPS * ((encProd (encProd encUnary encBits) encBool p).length + 1) ^ dPS) +
          TS p.1.1 p.1.2.length + 4)
        (fun p => adversary.start p.1.1 p.1.2))
    (hPR : ComputableInTimeAndSpace
      (fun q : ((ℕ × List Bool) × Bool) × List Bool => (q.1.1.1, q.1.1.2, q.1.2, (q.2, [])))
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encLoRRunInput
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^ dPR)
      (fun q =>
        cPR * ((encProd (encProd (encProd encUnary encBits) encBool) encBits q).length + 1) ^
          dPR))
    (hGuessFn : ∀ (TG : ℕ → ℕ → ℕ → ℕ) (adversary : LoRAdversaryOf Msg),
      ComputesInTimeOn encLoRStageInput encBool
        (fun r => TG r.1 r.2.1.length (encList encBits r.2.2).length)
        (fun r => adversary.guess r.1 r.2.1 r.2.2) →
      ComputesInTimeOn
        (encProd (encProd (encProd encUnary encBits) encBool) encLoRLoopState)
        encBool
        (fun r =>
          2 * (cPG * ((encProd (encProd (encProd encUnary encBits) encBool)
            encLoRLoopState r).length + 1) ^ dPG) +
          TG r.1.1.1 r.2.1.length (encList encBits r.2.2).length + 4)
        (fun r => adversary.guess r.1.1.1 r.2.1 r.2.2))
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
      (fun p => encrypt p.1 p.2.1 p.2.2))
    {pkLen ctLen : ℕ → ℕ} {q κ : ℕ} {r : LoRResource} {adversary : LoRAdversaryOf Msg}
    (hadv : LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary)
    (hct : ∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
      c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) :
    let lenM := 2 * κ + 2 * pkLen κ + 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 7
    let nextM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
    let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
    let iterM := c0 * (lenM + 1) ^ d0 +
      q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
    let inM := 4 * κ + 2 * pkLen κ + 4
    let psM := 2 * (cPS * (inM + 1) ^ dPS) + r.start + 4
    let midM := 2 * inM + 1 + r.start
    let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
    let endM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
    ∃ tAll : ℕ → ℕ → ℕ,
      (∀ lpk ≤ pkLen κ, tAll κ lpk ≤
        6 * inM + 2 * runM +
          (2 * (cPG * ((2 * inM + 1 + endM) + 1) ^ dPG) + r.guess + 4) + 8) ∧
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
        (fun p => tAll p.1.1 p.1.2.length)
        (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  obtain ⟨hRunStage, hFinLen⟩ := lorDist_runStage hStepFn hRunFn hStartFn hPR hencrypt hadv hct
  obtain ⟨hTS, _⟩ := hadv.1.choose_spec
  let stMax := r.start + q * r.stateGrowth; let trMax := q * (2 * ctLen κ + 1)
  let TS := hadv.1.choose; let TQ := hadv.2.1.choose; let TG := hadv.2.2.1.choose
  let stepTime : ℕ → ℕ → ℕ → ℕ → ℕ := fun κ' lpk lst ltr =>
    let tq := mono2D (TQ κ') lst ltr
    cs * ((2 * κ' + 2 * lpk + 2 * lst + ltr + 7) + tq + mono2D (te κ') lpk tq + 2) ^ ds
  let tRun (κ' lpk stL : ℕ) : ℕ := lorIterTime c0 d0 cg dg stepTime
    (goodSg TQ κ (pkLen κ) stMax trMax r.stateGrowth)
    (goodTg TQ te κ (pkLen κ) stMax trMax (ctLen κ)) q κ' lpk stL 0
  let inLen (κ' lpk : ℕ) : ℕ := 4 * κ' + 2 * lpk + 4
  let runLen (κ' lpk : ℕ) : ℕ := 6 * inLen κ' lpk +
    2 * (2 * (cPS * (inLen κ' lpk + 1) ^ dPS) + TS κ' lpk + 4) +
    (2 * (cPR * (2 * inLen κ' lpk + 1 + TS κ' lpk + 1) ^ dPR) + tRun κ' lpk (TS κ' lpk) + 4) + 8
  let endBound (κ' lpk : ℕ) : ℕ := if κ' = κ ∧ lpk ≤ pkLen κ then 2 * stMax + trMax + 1
    else 2 * tRun κ' lpk (TS κ' lpk) + tRun κ' lpk (TS κ' lpk) + 1
  let tAll (κ' lpk : ℕ) : ℕ := 6 * inLen κ' lpk + 2 * runLen κ' lpk +
    (2 * (cPG * ((2 * inLen κ' lpk + 1 + endBound κ' lpk) + 1) ^ dPG) +
      (if κ' = κ ∧ lpk ≤ pkLen κ then r.guess
        else mono2D (TG κ') (tRun κ' lpk (TS κ' lpk)) (tRun κ' lpk (TS κ' lpk))) + 4) + 8
  refine ⟨tAll, fun lpk hlpk => ?_, ?_⟩
  · have hTS' := hTS lpk hlpk
    have hiter := lorDist_iterBound (te := te) (cs := cs) (ds := ds) (c0 := c0) (d0 := d0)
      (cg := cg) (dg := dg) hadv hlpk
    simp only [tAll, endBound, runLen, inLen, hlpk, and_self, ↓reduceIte]; gcongr
  · refine lorDist_guessStage_bind hadv hct hRunStage hFinLen hGuessFn
      fun κ' pk final hinv hfin => ?_
    have h1 : (encLoRLoopState final).length =
        2 * final.1.length + 1 + (encList encBits final.2).length := by
      simp only [encLoRLoopState, encProd_apply, List.length_append, length_delimit, encBits_apply]
    dsimp only [endBound, TS] at hfin ⊢
    split_ifs with hgood
    · have := hinv hgood; omega
    · omega

private theorem computesInTime_lorDistinguisherConst {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ∃ cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG : ℕ,
      ∀ (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) (te : ℕ → ℕ → ℕ → ℕ),
        ComputesInTimeOn (encKeyedInput encMsg) encBits
          (fun p => te p.1 p.2.1.length (encMsg p.2.2).length)
          (fun p => encrypt p.1 p.2.1 p.2.2) →
        ∀ (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
          (adversary : LoRAdversaryOf Msg),
          LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary →
          (∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
            c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) →
          ∃ tAll : ℕ → ℕ → ℕ,
            (∀ lpk ≤ pkLen κ, tAll κ lpk ≤
              let lenM := 2 * κ + 2 * pkLen κ + 2 * (r.start + q * r.stateGrowth) +
                q * (2 * ctLen κ + 1) + 7
              let nextM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
              let stepM := cs * (lenM + r.query + mono2D (te κ) (pkLen κ) r.query + 2) ^ ds
              let iterM := c0 * (lenM + 1) ^ d0 +
                q * (6 * lenM + 2 * stepM + 2 * (cg * (2 * lenM + 1 + nextM + 1) ^ dg) + 12)
              let inM := 4 * κ + 2 * pkLen κ + 4
              let psM := 2 * (cPS * (inM + 1) ^ dPS) + r.start + 4
              let midM := 2 * inM + 1 + r.start
              let runM := 6 * inM + 2 * psM + (2 * (cPR * (midM + 1) ^ dPR) + iterM + 4) + 8
              let endM := 2 * (r.start + q * r.stateGrowth) + q * (2 * ctLen κ + 1) + 1
              6 * inM + 2 * runM +
                (2 * (cPG * ((2 * inM + 1 + endM) + 1) ^ dPG) + r.guess + 4) + 8) ∧
            ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
              (fun p => tAll p.1.1 p.1.2.length)
              (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  obtain ⟨cs, ds, hStepFn⟩ := computesInTimeOn_lorStep (encMsg := encMsg)
  obtain ⟨c0, d0, cg, dg, hRunFn⟩ := computesInTimeOn_lorRunConst (Msg := Msg)
  obtain ⟨cPS, dPS, cPR, dPR, cPG, dPG, hStartFn, hPR, hGuessFn⟩ :=
    lorDistPlumbing (_encMsg := encMsg)
  exact ⟨cs, ds, c0, d0, cg, dg, cPS, dPS, cPR, dPR, cPG, dPG,
    fun encrypt te hencrypt pkLen ctLen q κ r adversary hadv hct =>
      lorDist_guessStage hStepFn hRunFn hStartFn hPR hGuessFn hencrypt hadv hct⟩

private theorem lorKeyDistinguisher_xor_tail {Msg : Type}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} :
    ∃ cPX dPX : ℕ,
      ∀ (q : ℕ) (adversary : LoRAdversaryOf Msg) (tAll : ℕ → ℕ → ℕ),
        ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
          (fun p => tAll p.1.1 p.1.2.length)
          (fun p => lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) →
        ComputesInTimeOn (encProd (encProd encUnary encBits) encBool) encBool
          (fun p =>
            6 * (encProd (encProd encUnary encBits) encBool p).length +
              2 * tAll p.1.1 p.1.2.length +
              cPX * (2 * (encProd (encProd encUnary encBits) encBool p).length + 4) ^ dPX + 8)
          (fun p => (fun g => g ^^ p.2) <$>
            lorDistinguisher encrypt (fun _ => q) adversary p.2 p.1.1 p.1.2) := by
  obtain ⟨cPX, dPX, hPX⟩ := computableInPolyTime_exists_timeAndSpace
    (show ComputableInPolyTime
        (fun qb : ((ℕ × List Bool) × Bool) × Bool => qb.2 ^^ qb.1.2)
        (encProd (encProd (encProd encUnary encBits) encBool) encBool) encBool by
      let hx : ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2)
          (encProd encBool encBool) encBool :=
        ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 ^^ p.2)
      exact hx.comp
        ((ComputableInPolyTime.snd (encProd (encProd encUnary encBits) encBool) encBool).prod
          ((ComputableInPolyTime.snd (encProd encUnary encBits) encBool).comp
            (ComputableInPolyTime.fst (encProd (encProd encUnary encBits) encBool) encBool))))
  refine ⟨cPX, dPX, fun q adversary tAll hDist => ?_⟩
  refine ComputesInTimeOn.map_with
      (f := fun (p : (ℕ × List Bool) × Bool) (g : Bool) => g ^^ p.2)
      hDist hPX (tf' := fun p =>
      cPX * (2 * (encProd (encProd encUnary encBits) encBool p).length + 4) ^ dPX)
    fun p g _ => ?_
  have h1 : (encProd (encProd (encProd encUnary encBits) encBool) encBool (p, g)).length =
      2 * (encProd (encProd encUnary encBits) encBool p).length + 1 + (encBool g).length := by
    simp only [encProd_apply, List.length_append, length_delimit]
  have h2 : (encBool g).length = 1 := encBool_apply g ▸ rfl
  exact Nat.mul_le_mul_left cPX (Nat.pow_le_pow_left (by omega) dPX)

/-- **Control-unbounded step-only transfer helper**: concrete halting time bound for
`lorKeyDistinguisher` with fixed query count `q`, producing a `Game.WithinTimeUpTo encBool pkLen κ`
step-schedule certificate polynomial in `(κ, pkLen κ, ctLen κ, q, r, teMax)`. Because
`LoRAdversaryWithinTime` and `Game.WithinTimeUpTo` do not bound finite control (`#5285`, `#11120`),
this is a step-schedule transfer lemma and not a concrete computational security theorem. -/
theorem withinTimeUpTo_lorKeyDistinguisherConst {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {te : ℕ → ℕ → ℕ → ℕ}
    (hencrypt : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun ⟨k, pk, m⟩ => te k pk.length (encMsg m).length)
      (fun ⟨k, pk, m⟩ => encrypt k pk m)) :
    ∃ C D : ℕ, ∀ (pkLen ctLen : ℕ → ℕ) (q κ : ℕ) (r : LoRResource)
      (adversary : LoRAdversaryOf Msg),
      LoRAdversaryWithinTime encMsg pkLen ctLen q κ r adversary →
      (∀ pk m c, pk.length ≤ pkLen κ → (encMsg m).length ≤ r.query →
        c ∈ (ProbComp.eval (encrypt κ pk m)).support → c.length ≤ ctLen κ) →
      Game.WithinTimeUpTo encBool pkLen κ
        (C * (κ + pkLen κ + r.start + r.query + r.guess + q * (r.stateGrowth + ctLen κ + 1) +
          mono2D (te κ) (pkLen κ) r.query + 1) ^ D)
        (lorKeyDistinguisher encrypt (fun _ => q) adversary) := by
  obtain ⟨cs, ds, c0, d0, cg, dg, cPS, dPS, cPR, dPR, cPG, dPG, hDistFn⟩ :=
    computesInTime_lorDistinguisherConst (encMsg := encMsg)
  obtain ⟨cPX, dPX, hXorFn⟩ := lorKeyDistinguisher_xor_tail (encrypt := encrypt)
  refine ⟨1130 + 16 * cPS * 11 ^ dPS + 8 * cPR * 23 ^ dPR + 4 * c0 * 21 ^ d0 +
      8 * cs * 24 ^ ds + 8 * cg * 49 ^ dg + 4 * cPG * 31 ^ dPG + cPX * 24 ^ dPX,
    2 + max ds (max d0 (max dg (max dPS (max dPR (max dPG dPX))))),
    fun pkLen ctLen q κ r adversary hadv hct => ?_⟩
  obtain ⟨tAll, htAll, hDist⟩ := hDistFn encrypt te hencrypt pkLen ctLen q κ r adversary hadv hct
  have hUnif : ComputesInTimeOn (encProd encUnary encBits) encBool (fun _ => 1)
      (fun _ => ProbComp.uniform Bool) :=
    ComputesInTimeOn.uniform_bool (encProd encUnary encBits)
  have hMap := hXorFn q adversary tAll hDist
  have hBind := ComputesInTimeOn.bind_with
    (second := fun (x : ℕ × List Bool) (bit : Bool) =>
      (fun g => g ^^ bit) <$> lorDistinguisher encrypt (fun _ => q) adversary bit x.1 x.2)
    hUnif hMap
    (t₂' := fun x =>
      6 * (2 * (encProd encUnary encBits x).length + 2) + 2 * tAll x.1 x.2.length +
        cPX * (2 * (2 * (encProd encUnary encBits x).length + 2) + 4) ^ dPX + 8)
    fun x bit _ => by
      have hlen : (encProd (encProd encUnary encBits) encBool (x, bit)).length ≤
          2 * (encProd encUnary encBits x).length + 2 := by
        have h1 : (encProd (encProd encUnary encBits) encBool (x, bit)).length =
            2 * (encProd encUnary encBits x).length + 1 + (encBool bit).length := by
          simp only [encProd_apply, List.length_append, length_delimit]
        have h2 : (encBool bit).length = 1 := encBool_apply bit ▸ rfl
        omega
      dsimp only
      gcongr
  refine ⟨fun κ' lpk =>
    6 * (2 * κ' + 1 + lpk) + 2 +
      (6 * (2 * (2 * κ' + 1 + lpk) + 2) + 2 * tAll κ' lpk +
        cPX * (2 * (2 * (2 * κ' + 1 + lpk) + 2) + 4) ^ dPX + 8) + 8,
    fun lpk hlpk => ?_, ?_⟩
  · have htl := htAll lpk hlpk
    exact le_trans (by dsimp only; gcongr)
      (lorKey_box_arith cs ds c0 d0 cg dg cPS dPS cPR dPR cPG dPG cPX dPX
        κ (pkLen κ) r.start r.query r.guess q r.stateGrowth (ctLen κ)
        (mono2D (te κ) (pkLen κ) r.query))
  · refine (hBind.mono fun x => ?_).congr fun x => ?_
    · rw [length_encKeyed]
    · simp only [lorKeyDistinguisher, lorKeyDistinguisherOn, ProbComp.eval_bind, bind_pure_comp]

end ConcreteLoRAdversary

/-- Shared arithmetic envelope combining linear-in-length preparation overhead with a scaled
polynomial tail step bound. -/
theorem lwePrepStep_arith {κ lpk t1 arg kP kT cP dP cT dT e D S : ℕ}
    (hS : 1 ≤ S) (hdP : dP ≤ D) (hedT : e * dT ≤ D) (hD : 1 ≤ D)
    (h26 : 6 * (2 * κ + 1 + lpk) + 2 * (t1 + 4) + 8 ≤ 26 * S)
    (hP : 2 * κ + 1 + lpk + 1 ≤ kP * S) (hT : arg ≤ kT * S ^ e) :
    6 * (2 * κ + 1 + lpk) + 2 * (2 * (cP * (2 * κ + 1 + lpk + 1) ^ dP) + t1 + 4) +
      cT * arg ^ dT + 8 ≤
      (26 + 4 * cP * kP ^ dP + cT * kT ^ dT) * S ^ D := by
  have hP' : cP * (2 * κ + 1 + lpk + 1) ^ dP ≤ cP * kP ^ dP * S ^ D :=
    mul_pow_le_lin hS hdP hP
  have hT' : cT * arg ^ dT ≤ cT * kT ^ dT * S ^ D := mul_pow_le_scale hS hedT hT
  have hSD : S ≤ S ^ D := Nat.le_self_pow (by omega) S
  have h26D := h26.trans (Nat.mul_le_mul_left 26 hSD)
  calc _ = (6 * (2 * κ + 1 + lpk) + 2 * (t1 + 4) + 8) +
          4 * (cP * (2 * κ + 1 + lpk + 1) ^ dP) + cT * arg ^ dT := by ring
    _ ≤ 26 * S ^ D + 4 * (cP * kP ^ dP * S ^ D) + cT * kT ^ dT * S ^ D := by
        exact add_le_add (add_le_add h26D (Nat.mul_le_mul_left 4 hP')) hT'
    _ = _ := by ring

end Cslib.Crypto.Encryption
