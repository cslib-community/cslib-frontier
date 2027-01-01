/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Blind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Curried Sector-Oracle `BF-ROM` Bounds and Exact `AI-ROM` Currying Reduction

This internal module defines the curried sector-oracle view `Salt x K x Tweak -> XTSSector L m`
of salted sector-tweakable XTS, proves its `(P, T)`-`BF-ROM` `IND$-CPA` and left-vs-right
`IND-CPA` bounds reusing `CslibFrontier.Crypto.Models.AIROM.SaltedXTS.Blind`, and lifts any
uncurried `AI-ROM` adversary to the curried oracle with unchanged per-round query bound `T` and
experiment query count `(q + 1) * T + q` (independent of sector length `L`).
-/

namespace Cslib.Crypto.AIROM.SaltedXTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Curried Experiments and `BF-ROM` Bounds -/

section Curried

variable {Salt K Tweak Req State : Type} {L m : ℕ}

/-- Curried domain `Salt x K x Tweak` mapping to whole `L`-block sectors. -/
public abbrev XTSCurriedDomain (Salt K Tweak : Type) : Type := Salt × K × Tweak

/-- Adaptive `r`-query curried real sector-encryption loop. -/
@[expose] public noncomputable def curriedRealLoop [DecidableEq Tweak] (sel : Req → XTSSector L m)
    (a : Salt) (k : K)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, req, st') =>
      if tw ∈ used then
        curriedRealLoop sel a k B r' used (some (st', none))
      else do
        let pad ← ProbOracleComp.query (a, k, tw)
        curriedRealLoop sel a k B r' (insert tw used)
          (some (st', some (fun i => sel req i + pad i)))

/-- Adaptive `r`-query curried ideal random-sector loop. -/
@[expose] public noncomputable def curriedRandLoop [DecidableEq Tweak] (a : Salt)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, _, st') =>
      if tw ∈ used then
        curriedRandLoop a B r' used (some (st', none))
      else do
        let cs ← ProbOracleComp.sample ($ᵗ XTSSector L m)
        curriedRandLoop a B r' (insert tw used) (some (st', some cs))

/-- Curried real experiment making at most `(q + 1) * T + q` queries (independent of `L`). -/
@[expose] public noncomputable def curriedRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq Tweak]
    (sel : Req → XTSSector L m) (q : ℕ)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  curriedRealLoop sel a k B q ∅ none

/-- Curried ideal experiment making at most `(q + 1) * T` queries. -/
@[expose] public noncomputable def curriedRandExp
    [Fintype Salt] [Nonempty Salt] [DecidableEq Tweak] (q : ℕ)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  curriedRandLoop a B q ∅ none

private theorem isQueryBounded_curriedRealLoop [DecidableEq Tweak] {T : ℕ}
    (sel : Req → XTSSector L m) (a : Salt) (k : K)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (curriedRealLoop sel a k B r used st).IsQueryBounded ((r + 1) * T + r)
  | 0, _, st => by
    unfold curriedRealLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by omega)
  | r' + 1, used, st => by
    unfold curriedRealLoop
    have hsum : T + (1 + ((r' + 1) * T + r')) = (r' + 2) * T + (r' + 1) := by ring
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_curriedRealLoop sel a k hB r' used _).mono (by omega)
      · simp only [hmem, ↓reduceIte]
        exact (IsQueryBounded.query (a, k, tw)).bind fun _ =>
          isQueryBounded_curriedRealLoop sel a k hB r' (insert tw used) _

private theorem isQueryBounded_curriedRandLoop [DecidableEq Tweak] {T : ℕ} (a : Salt)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (curriedRandLoop a B r used st).IsQueryBounded ((r + 1) * T)
  | 0, _, st => by
    unfold curriedRandLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by omega)
  | r' + 1, used, st => by
    unfold curriedRandLoop
    have hsum : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, _, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact isQueryBounded_curriedRandLoop a hB r' used _
      · simp only [hmem, ↓reduceIte]
        exact ((IsQueryBounded.sample ($ᵗ XTSSector L m)).bind (m := (r' + 1) * T) fun _ =>
          isQueryBounded_curriedRandLoop a hB r' (insert tw used) _).mono (le_of_eq (zero_add _))

/-- Query bound for `curriedRealExp`, independent of `L`. -/
public theorem isQueryBounded_curriedRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq Tweak] {q T : ℕ}
    (sel : Req → XTSSector L m)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (curriedRealExp sel q B).IsQueryBounded ((q + 1) * T + q) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    ((IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_curriedRealLoop sel a k hB q ∅ none).mono (le_of_eq (zero_add _))).mono
    (le_of_eq (zero_add _))

/-- Query bound for `curriedRandExp`, bounded by `(q + 1) * T + q`. -/
public theorem isQueryBounded_curriedRandExp
    [Fintype Salt] [Nonempty Salt] [DecidableEq Tweak] {q T : ℕ}
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (curriedRandExp q B).IsQueryBounded ((q + 1) * T + q) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (isQueryBounded_curriedRandLoop a hB q ∅ none).mono (Nat.le_add_right _ _)).mono
    (le_of_eq (zero_add _))

private theorem abs_curriedRealLoop_plant_sub_blind [DecidableEq Salt] [DecidableEq K]
    [DecidableEq Tweak] (sel : Req → XTSSector L m)
    (H : XTSCurriedDomain Salt K Tweak → XTSSector L m) (f : Tweak → XTSSector L m)
    (a : Salt) (k : K)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      |Pr[(curriedRealLoop sel a k B r used st).run fun x => pure (plantOracle a k H f x)] -
        Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r used st).run
          fun tw => pure (f tw)]| ≤
      Pr[hitLoop sel H id a k f B r used st]
  | 0, used, st => by
    let c : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool
      | .inr b => pure b
      | .inl _ => pure false
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) 0 used st).run
          fun tw => pure (f tw)] = Pr[(B (a, st) >>= c).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp [c]))
    rw [curriedRealLoop, h0, hitLoop]
    exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]
  | r' + 1, used, st => by
    let nextC (p : Tweak × Req × State) :=
      if p.1 ∈ used then (used, some (p.2.2, none))
      else (insert p.1 used, some (p.2.2, some (fun i => sel p.2.1 i + f p.1 i)))
    let c1 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool
      | .inr b => pure b
      | .inl (tw, req, st') =>
        if tw ∈ used then curriedRealLoop sel a k B r' used (some (st', none))
        else ProbOracleComp.query (a, k, tw) >>= fun pad =>
          curriedRealLoop sel a k B r' (insert tw used)
            (some (st', some (fun i => sel req i + pad i)))
    let c2 : (Tweak × Req × State) ⊕ Bool →
        ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) Bool
      | .inr b => pure b
      | .inl p => ProbOracleComp.sample <|
        (blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x)) r'
          (nextC p).1 (nextC p).2).run fun tw => pure (f tw)
    have h0 : Pr[(blindSectorLoop sel (fun c => (B (a, c)).run fun x => pure (H x))
          (r' + 1) used st).run fun tw => pure (f tw)] =
        Pr[(B (a, st) >>= c2).run fun x => pure (H x)] := by
      rw [blindSectorLoop, run_bind, run_sample, run_bind]
      refine congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => ?_))
      cases resp with
      | inr b => simp [c2]
      | inl p => by_cases hmem : p.1 ∈ used <;> simp [c2, nextC, hmem]
    rw [curriedRealLoop, h0, hitLoop]
    refine abs_plant_step_le H f a k c1 c2 _ fun resp => ?_
    cases resp with
    | inr b => simp [c1, c2]
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simpa [c1, c2, nextC, hmem] using
          abs_curriedRealLoop_plant_sub_blind sel H f a k B r' used (some (p.2.2, none))
      · simpa [c1, c2, nextC, hmem, run_bind, run_query, plantOracle] using
          abs_curriedRealLoop_plant_sub_blind sel H f a k B r' (insert p.1 used)
            (some (p.2.2, some (fun i => sel p.2.1 i + f p.1 i)))

private theorem curriedRandLoop_run_eq_ideal [DecidableEq Tweak]
    (H : XTSCurriedDomain Salt K Tweak → XTSSector L m) (a : Salt)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (curriedRandLoop a B r used st).run (fun x => pure (H x)) =
        idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) r used st
  | 0, _, st => by
    rw [curriedRandLoop, idealSectorProbLoop, run_bind]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp)
  | r' + 1, used, st => by
    rw [curriedRandLoop, idealSectorProbLoop, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr b => simp
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact curriedRandLoop_run_eq_ideal H a B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        exact congrArg (_ >>= ·) (funext fun _ => curriedRandLoop_run_eq_ideal H a B r' _ _)

private theorem bfrom_curriedReal_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {P q : ℕ} (O : BitFixingOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m) P)
    (sel : Req → XTSSector L m)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (curriedRealExp sel q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[(curriedRealLoop sel a k B q ∅ none).run fun x => pure (H x)] := by
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, curriedRealExp,
    run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem bfrom_curriedRand_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak]
    {P q : ℕ} (O : BitFixingOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m) P)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × Req × State) ⊕ Bool)) :
    Pr[bfromGame O (curriedRandExp q) B] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
        ∑ H, (O.toPMF H).toReal *
          Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none] := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  simp_rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, curriedRandExp,
    run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [curriedRandLoop_run_eq_ideal H a B q ∅ none,
    mul_left_comm ((Fintype.card Salt : ℝ)⁻¹) ((Fintype.card K : ℝ)⁻¹),
    ← mul_assoc (Fintype.card K : ℝ) ((Fintype.card K : ℝ)⁻¹),
    mul_inv_cancel₀ hK.ne', one_mul]
  ring

/-- Curried `BF-ROM` `IND$-CPA` bound. -/
public theorem bfrom_curriedRealRand_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {P q T : ℕ}
    (O : BitFixingOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m) P)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × XTSSector L m × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (curriedRealExp id q) B)
      (bfromGame O (curriedRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_curriedReal_eq_avg O id B, bfrom_curriedRand_eq_avg O B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa only [add_zero] using bfrom_slice_avg_le O
    (fun a k H => Pr[(curriedRealLoop id a k B q ∅ none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindSectorLoop id (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (f tw)])
    (fun a k H f => Pr[hitLoop id H id a k f B q ∅ none])
    (fun a H => Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_curriedRealLoop_plant_sub_blind id H f a k B q ∅ none)
    (fun a H f => sum_hitLoop_le id H id a f hB q ∅ none)
    (err := 0) (fun a H => by
      rw [blindSector_avg_eq_ideal id (fun c => (B (a, c)).run fun x => pure (H x)) q,
        sub_self, abs_zero])

/-- Curried `BF-ROM` left-vs-right `IND-CPA` bound. -/
public theorem bfrom_curriedLR_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {P q T : ℕ}
    (O : BitFixingOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m) P)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m)
        ((Tweak × (XTSSector L m × XTSSector L m) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (curriedRealExp Prod.fst q) B)
      (bfromGame O (curriedRealExp Prod.snd q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_curriedReal_eq_avg O Prod.fst B, bfrom_curriedReal_eq_avg O Prod.snd B,
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  exact bfrom_slice_lr_avg_le O
    (fun a k H => Pr[(curriedRealLoop Prod.fst a k B q ∅ none).run fun x => pure (H x)])
    (fun a k H => Pr[(curriedRealLoop Prod.snd a k B q ∅ none).run fun x => pure (H x)])
    (fun a H f => Pr[(blindSectorLoop Prod.fst (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (f tw)])
    (fun a H f => Pr[(blindSectorLoop Prod.snd (fun c => (B (a, c)).run fun x => pure (H x))
      q ∅ none).run fun tw => pure (f tw)])
    (fun a k H f => Pr[hitLoop Prod.fst H id a k f B q ∅ none])
    (fun a k H f => Pr[hitLoop Prod.snd H id a k f B q ∅ none])
    (fun a H => Pr[idealSectorProbLoop (fun c => (B (a, c)).run fun x => pure (H x)) q ∅ none])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_curriedRealLoop_plant_sub_blind Prod.fst H f a k B q ∅ none)
    (fun a k H f => abs_curriedRealLoop_plant_sub_blind Prod.snd H f a k B q ∅ none)
    (fun a H f => sum_hitLoop_le Prod.fst H id a f hB q ∅ none)
    (fun a H f => sum_hitLoop_le Prod.snd H id a f hB q ∅ none)
    (fun a H => blindSector_avg_eq_ideal Prod.fst _ q)
    (fun a H => blindSector_avg_eq_ideal Prod.snd _ q)

/-! ### Exact `AI-ROM` Currying Reduction -/

/-- Currying bijection between block-level and sector-level random oracles. -/
@[expose] public def curryOracleEquiv :
    (XTSDomain Salt K Tweak L → BitString m) ≃
      (XTSCurriedDomain Salt K Tweak → XTSSector L m) where
  toFun H x i := match x with
    | (a, k, tw) => H (a, k, tw, i)
  invFun H' x := match x with
    | (a, k, tw, i) => H' (a, k, tw) i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Translate an uncurried block-query computation into a curried sector-query computation. -/
@[expose] public noncomputable def curryProg {α : Type}
    (p : ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) α) :
    ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m) α :=
  p.substitute fun q =>
    match q with
    | .inl d => OracleComp.query (Sum.inl d)
    | .inr (a, k, tw, i) => ProbOracleComp.query (a, k, tw) >>= fun blk => pure (blk i)

private theorem curryProg_query_inr_bind {α : Type} (a : Salt) (k : K) (tw : Tweak) (i : Fin L)
    (cont : BitString m → ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) α) :
    curryProg (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a, k, tw, i))) cont) =
      ProbOracleComp.query (a, k, tw) >>= fun blk => curryProg (cont (blk i)) := by
  unfold curryProg
  rw [OracleComp.substitute_bind, OracleComp.substitute_query]
  exact bind_assoc (m := ProbOracleComp (fun _ : XTSCurriedDomain Salt K Tweak => XTSSector L m))
    (ProbOracleComp.query (a, k, tw)) (fun blk => pure (blk i)) _

private theorem curryProg_query_inl_bind {α : Type} (d : ℕ)
    (cont : Fin (d + 1) → ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) α) :
    curryProg (PFunctor.FreeM.bind (OracleComp.query (Sum.inl d)) cont) =
      OracleComp.query (Sum.inl d) >>= fun c => curryProg (cont c) := by
  unfold curryProg
  rw [OracleComp.substitute_bind, OracleComp.substitute_query]
  rfl

private theorem isQueryBounded_curryProg {α : Type} {T : ℕ}
    {p : ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) α}
    (hp : p.IsQueryBounded T) : (curryProg p).IsQueryBounded T := by
  induction hp with
  | pure v n => exact .pure v n
  | liftBind q cont n _ ih =>
    cases q with
    | inl d =>
      exact (OracleComp.IsCostBounded.liftBind (Sum.inl d)
        (fun c => curryProg (cont c)) n ih).mono (by simp)
    | inr x =>
      rcases x with ⟨a, k, tw, i⟩
      have hbind : curryProg (OracleComp.query (Sum.inr (a, k, tw, i)) >>= cont) =
          ProbOracleComp.query (a, k, tw) >>= fun blk => curryProg (cont (blk i)) :=
        curryProg_query_inr_bind a k tw i cont
      rw [hbind]
      have hq : (ProbOracleComp.query (a, k, tw) >>= fun blk =>
          curryProg (cont (blk i))).IsQueryBounded (1 + n) :=
        (IsQueryBounded.query (a, k, tw)).bind fun blk => ih (blk i)
      exact hq.mono (le_of_eq (add_comm 1 n))

private theorem run_curryProg {α : Type}
    (H' : XTSCurriedDomain Salt K Tweak → XTSSector L m)
    (p : ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) α) :
    (curryProg p).run (fun x => pure (H' x)) =
      p.run (fun x => pure (curryOracleEquiv.symm H' x)) := by
  induction p using OracleComp.induction with
  | pure v => rfl
  | query_bind q cont ih =>
    cases q with
    | inl d =>
      rw [curryProg_query_inl_bind d cont]
      change ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= fun c => curryProg (cont c)) _ =
        ProbOracleComp.run (OracleComp.query (Sum.inl d) >>= cont) _
      rw [run_bind, run_bind]
      exact congrArg (_ >>= ·) (funext ih)
    | inr x =>
      rcases x with ⟨a, k, tw, i⟩
      rw [curryProg_query_inr_bind a k tw i cont, run_bind, run_query, pure_bind,
        ih (H' (a, k, tw) i)]
      rfl

/-- Lift an uncurried `AI-ROM` adversary to the curried sector oracle. -/
@[expose] public noncomputable def curryAdversary {γ α : Type} {S : ℕ}
    (A : AIROMAdversary (XTSDomain Salt K Tweak L) (BitString m) S γ α) :
    AIROMAdversary (XTSCurriedDomain Salt K Tweak) (XTSSector L m) S γ α where
  preprocess H' := A.preprocess (curryOracleEquiv.symm H')
  online σ c := curryProg (A.online σ c)

/-- `curryAdversary` preserves the exact per-round query bound `T`. -/
public theorem isQueryBounded_curryAdversary {γ α : Type} {S T : ℕ}
    {A : AIROMAdversary (XTSDomain Salt K Tweak L) (BitString m) S γ α}
    (hA : A.IsQueryBounded T) : (curryAdversary A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    isQueryBounded_curryProg (hA.online_bounded σ c)

private theorem run_realLoop_eq_curried [DecidableEq Tweak] (sel : Req → XTSSector L m)
    (H' : XTSCurriedDomain Salt K Tweak → XTSSector L m) (a : Salt) (k : K)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (realLoop sel a k B r used st).run (fun x => pure (curryOracleEquiv.symm H' x)) =
        (curriedRealLoop sel a k (fun c => curryProg (B c)) r used st).run
          (fun x => pure (H' x))
  | 0, _, st => by
    rw [realLoop, curriedRealLoop, run_bind, run_bind, run_curryProg]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, used, st => by
    rw [realLoop, curriedRealLoop, run_bind, run_bind, run_curryProg]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact run_realLoop_eq_curried sel H' a k B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_querySectorM, run_query, pure_bind]
        exact run_realLoop_eq_curried sel H' a k B r' (insert p.1 used) _

private theorem run_randLoop_eq_curried [DecidableEq Tweak]
    (H' : XTSCurriedDomain Salt K Tweak → XTSSector L m) (a : Salt)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (randLoop a B r used st).run (fun x => pure (curryOracleEquiv.symm H' x)) =
        (curriedRandLoop a (fun c => curryProg (B c)) r used st).run (fun x => pure (H' x))
  | 0, _, st => by
    rw [randLoop, curriedRandLoop, run_bind, run_bind, run_curryProg]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
  | r' + 1, used, st => by
    rw [randLoop, curriedRandLoop, run_bind, run_bind, run_curryProg]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      by_cases hmem : p.1 ∈ used
      · simp only [hmem, ↓reduceIte]
        exact run_randLoop_eq_curried H' a B r' used _
      · simp only [hmem, ↓reduceIte, run_bind, run_sample]
        exact congrArg (_ >>= ·) (funext fun _ => run_randLoop_eq_curried H' a B r' _ _)

/-- Exact equality between uncurried and curried real `AI-ROM` games. -/
public theorem airom_realGame_eq_curried [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {S q : ℕ}
    (sel : Req → XTSSector L m)
    (A : AIROMAdversary (XTSDomain Salt K Tweak L) (BitString m) S
      (XTSStateReply Salt State L m) ((Tweak × Req × State) ⊕ Bool)) :
    airomGame (fun B => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let k ← ProbOracleComp.sample ($ᵗ K)
      realLoop sel a k B q ∅ none) A =
    airomGame (curriedRealExp sel q) (curryAdversary A) := by
  have hmap : (uniformOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m)).map
      curryOracleEquiv.symm = uniformOracle (XTSDomain Salt K Tweak L) (BitString m) :=
    Probability.PMF.uniformOfFintype_map_equiv curryOracleEquiv.symm
  rw [airomGame, airomGame, ← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H' => congrArg ProbComp.eval ?_)
  simp only [curryAdversary, curriedRealExp, run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a =>
    congrArg (_ >>= ·) (funext fun k =>
      run_realLoop_eq_curried sel H' a k (A.online (A.preprocess (curryOracleEquiv.symm H')))
        q ∅ none))

/-- Exact equality between uncurried and curried ideal `AI-ROM` games. -/
public theorem airom_randGame_eq_curried [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K] [Fintype Tweak] [DecidableEq Tweak] {S q : ℕ}
    (A : XTSAdversary Salt K Tweak State L m S) :
    randGame q A = airomGame (curriedRandExp q) (curryAdversary A) := by
  have hmap : (uniformOracle (XTSCurriedDomain Salt K Tweak) (XTSSector L m)).map
      curryOracleEquiv.symm = uniformOracle (XTSDomain Salt K Tweak L) (BitString m) :=
    Probability.PMF.uniformOfFintype_map_equiv curryOracleEquiv.symm
  rw [randGame, airomGame, airomGame, ← hmap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun H' => congrArg ProbComp.eval ?_)
  simp only [randExp, curryAdversary, curriedRandExp, run_bind, run_sample]
  exact congrArg (_ >>= ·) (funext fun a =>
    run_randLoop_eq_curried H' a (A.online (A.preprocess (curryOracleEquiv.symm H'))) q ∅ none)

end Curried

end Cslib.Crypto.AIROM.SaltedXTS
