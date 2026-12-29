/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Operation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Coupling
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Multi-Round Reactive SFE: Multi-Round Tape-Share Coupling

Original library coupling (no cited theorem) fixing an honest party `i₀` and tracking the ideal
`ReactiveRandSFEState n` together with all recorded per-round tape shares `ghost : ℕ → Fin n → List
Bool`. The conditional distribution of `i₀`'s shares across rounds `0, …, R - 1` is the independent
product `reactiveRandProdPMF (roundPosterior …) R`: uniform `BitString.uniformList (wRand κ)` until
all `n` parties have submitted round `r`, and concentrated on
`tapes[r] ⊕ otherTapes (wRand κ) i₀ (ghost r)` once round `r` is complete. Factoring coordinate
`r₀ < R` out of the product (`reactiveRandProdPMF_split`) reduces each submission step to
single-round XOR invariance (`BitString.uniformList_bind_listXor_left`), while queries agree
pointwise across all rounds `t ≤ r` by `reactiveRandDetF_eq_of_length`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost`, `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.step`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.roundPosterior`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.tapesPosterior`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.Valid`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandOp.Admissible`: multi-round ghost state, product
  posterior, invariant, and adversary admissibility.

## Main results

* `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF_congr`,
  `Cslib.Crypto.Protocols.UC.mem_support_reactiveRandProdPMF`,
  `Cslib.Crypto.Protocols.UC.reactiveRandProdPMF_split`: congruence, support characterization, and
  single-coordinate splitting for `reactiveRandProdPMF`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.eval_step_ideal`: projecting out `ghost` recovers
  `ReactiveRandOp.idealStep`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.detStep_toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.detQuery_toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.toReal_accept_eq`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.bind_tapesPosterior_submit_rhs`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.bind_tapesPosterior_submit_acc`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.onBackdoor_toReal`,
  `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.bind_tapesPosterior_realStep`: the product posterior
  intertwines `ReactiveRandGhost.step` with `ReactiveRandOp.realStep`.
* `Cslib.Crypto.Protocols.UC.ReactiveRandGhost.valid_step`: every admissible step preserves
  `ReactiveRandGhost.Valid`.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640): coin-sharing reduction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Finite product PMF over round coordinates -/

/-- Independent product of `p 0, …, p (R - 1)` on finitely supported functions `ℕ → List Bool`. -/
@[expose] noncomputable def reactiveRandProdPMF (p : ℕ → PMF (List Bool)) :
    ℕ → PMF (ℕ → List Bool)
  | 0 => PMF.pure (fun _ => [])
  | R + 1 => (reactiveRandProdPMF p R).bind fun ts => (p R).map fun t => Function.update ts R t

/-- `reactiveRandProdPMF p₁ R` and `reactiveRandProdPMF p₂ R` agree when `p₁` and `p₂` agree on
every coordinate `r < R`. -/
theorem reactiveRandProdPMF_congr {p₁ p₂ : ℕ → PMF (List Bool)} {R : ℕ}
    (h : ∀ r < R, p₁ r = p₂ r) : reactiveRandProdPMF p₁ R = reactiveRandProdPMF p₂ R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [reactiveRandProdPMF, ih fun r hr => h r (Nat.lt_succ_of_lt hr),
      h R (Nat.lt_succ_self R)]

/-- Every function in the support of `reactiveRandProdPMF p R` lands in `(p r).support` for each
`r < R`. -/
theorem mem_support_reactiveRandProdPMF {p : ℕ → PMF (List Bool)} {R : ℕ} {ts : ℕ → List Bool}
    (hts : ts ∈ (reactiveRandProdPMF p R).support) : ∀ r < R, ts r ∈ (p r).support := by
  induction R generalizing ts with
  | zero =>
    intro _ hr
    omega
  | succ R ih =>
    rw [reactiveRandProdPMF, PMF.mem_support_bind_iff] at hts
    obtain ⟨ts', hts', hstep⟩ := hts
    rw [PMF.mem_support_map_iff] at hstep
    obtain ⟨t, ht, rfl⟩ := hstep
    intro r hr
    by_cases hR : r = R
    · subst hR
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hR]
      exact ih hts' r (by omega)

/-- Factor coordinate `r₀ < R` out of `reactiveRandProdPMF p R` as an independent draw from
`p r₀`. -/
theorem reactiveRandProdPMF_split (p : ℕ → PMF (List Bool)) {R r₀ : ℕ} (hr₀ : r₀ < R) :
    reactiveRandProdPMF p R =
      (reactiveRandProdPMF (Function.update p r₀ (PMF.pure [])) R).bind fun ts =>
        (p r₀).map fun t => Function.update ts r₀ t := by
  induction R with
  | zero => omega
  | succ R ih =>
    by_cases heq : r₀ = R
    · subst heq
      have hc : reactiveRandProdPMF (Function.update p r₀ (PMF.pure [])) r₀ =
          reactiveRandProdPMF p r₀ :=
        reactiveRandProdPMF_congr fun r hr => Function.update_of_ne (Nat.ne_of_lt hr) ..
      simp only [reactiveRandProdPMF, hc, Function.update_self, PMF.pure_map, PMF.bind_bind,
        PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun ts => ?_)
      simp only [PMF.map, Function.update_idem]
    · have hlt : r₀ < R := by omega
      have hne : R ≠ r₀ := fun h => heq h.symm
      simp only [reactiveRandProdPMF, Function.update_of_ne hne]
      rw [ih hlt]
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun ts => ?_)
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun tR => congrArg (PMF.bind _) (funext fun tr => ?_))
      rw [Function.update_comm hne]

/-! ### Multi-round ghost state, invariant, and coupling -/

/-- Ghost state pairing the ideal randomized state with all recorded per-round tape shares. -/
structure ReactiveRandGhost (n : ℕ) : Type where
  /-- Ideal randomized reactive SFE state. -/
  ideal : ReactiveRandSFEState n
  /-- Recorded tape share per `(round, party)`. -/
  ghost : ℕ → Fin n → List Bool

private theorem lookup_map_kv {α β γ : Type*} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (f : α → β → γ) (k : α) :
    (l.map fun e => (e.1, f e.1 e.2)).lookup k = (l.lookup k).map (f k) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k', v⟩
    by_cases h : k = k'
    · subst h
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih]

private theorem ne_of_lookup_eq_none {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : l.lookup k = none) {e : α × β} (he : e ∈ l) : e.1 ≠ k := by
  intro heq
  induction l with
  | nil => cases he
  | cons a rest ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [heq] at h
    · by_cases hka : k = a.1
      · simp [hka] at h
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hka] at h
        exact ih h hmem

private theorem listXor_update {n : ℕ} (b : ℕ) (i₀ : Fin n) (gh : Fin n → List Bool)
    (r : List Bool) :
    BitString.listXor b (List.ofFn (Function.update gh i₀ r)) =
      BitString.listXor b [r, RandSFEGhost.otherTapes b i₀ gh] := by
  have hsum (v : List Bool) : ∑ i, BitString.ofList b (Function.update gh i₀ v i) =
      BitString.ofList b v + ∑ i ∈ Finset.univ \ {i₀}, BitString.ofList b (gh i) := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ i₀)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Function.apply_update (fun _ => BitString.ofList b)]
  have h0 : BitString.ofList b [] = 0 := rfl
  rw [RandSFEGhost.otherTapes, BitString.listXor_pair, BitString.listXor_eq_ofFn_sum,
    BitString.listXor_eq_ofFn_sum, BitString.ofList_ofFn, hsum, hsum, h0, zero_add]

private theorem listXor_posterior {n : ℕ} (b : ℕ) (i₀ : Fin n) (gh : Fin n → List Bool)
    {t : List Bool} (ht : t.length = b) :
    BitString.listXor b (List.ofFn (Function.update gh i₀
      (BitString.listXor b [t, RandSFEGhost.otherTapes b i₀ gh]))) = t := by
  rw [listXor_update, BitString.listXor_pair_comm b t,
    BitString.listXor_pair_comm b _ (RandSFEGhost.otherTapes b i₀ gh),
    BitString.listXor_pair_self_left_of_length _ ht]

section Coupling

variable {n : ℕ} (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ) (F : ℕ × List Bool → List Bool)

/-- Ghost step corresponding to one `ReactiveRandOp`. -/
@[expose] def ReactiveRandGhost.step (κ : ℕ) (op : ReactiveRandOp n) (g : ReactiveRandGhost n) :
    ProbComp (ReactiveSFEIdealR n × ReactiveRandGhost n) :=
  match op with
  | .noop => pure (.inl none, g)
  | .submit r i x t => do
    let ri ← t.elim (BitString.uniformBits (wRand κ)) pure
    let y ← g.ideal.onInput cfg F i (.input r x)
    pure (.inl none, ⟨y.2,
      if r < cfg.maxRounds g.ideal.base.secParam ∧ x.length = cfg.wIn g.ideal.base.secParam ∧
          g.ideal.base.inputs.lookup (r, i) = none then
        Function.update g.ghost r (Function.update (g.ghost r) i ri)
      else g.ghost⟩)
  | .poll r i => do
    let y ← g.ideal.onInput cfg F i (.query r)
    pure (.inl y.1, ⟨y.2, g.ghost⟩)
  | .back q => pure (.inr (g.ideal.onBackdoor cfg q).1, ⟨(g.ideal.onBackdoor cfg q).2, g.ghost⟩)

/-- Forgetting the recorded ghost shares recovers `ReactiveRandOp.idealStep`. -/
theorem ReactiveRandGhost.eval_step_ideal (κ : ℕ) (op : ReactiveRandOp n)
    (g : ReactiveRandGhost n) :
    (g.step cfg wRand F κ op).eval.map (fun y => (y.1, y.2.ideal)) =
      ReactiveRandOp.idealStep cfg F op g.ideal := by
  cases op with
  | noop | back _ => exact PMF.pure_map _ _
  | submit _ _ _ _ =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.idealStep, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_const _ _).trans rfl
  | poll _ _ =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.idealStep, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl

/-- Deterministic real state reconstructed from a ghost state and `i₀`'s per-round share table
`ts : ℕ → List Bool`. -/
@[expose] def ReactiveRandGhost.toReal (i₀ : Fin n) (g : ReactiveRandGhost n)
    (ts : ℕ → List Bool) : ReactiveSFEState n :=
  { g.ideal.base with
    inputs := g.ideal.base.inputs.map fun ((r, j), v) =>
      ((r, j), v ++ if j = i₀ then ts r else g.ghost r j) }

private theorem toReal_lookup (i₀ : Fin n) (g : ReactiveRandGhost n) (ts : ℕ → List Bool)
    (r : ℕ) (j : Fin n) :
    (g.toReal i₀ ts).inputs.lookup (r, j) =
      (g.ideal.base.inputs.lookup (r, j)).map (· ++ if j = i₀ then ts r else g.ghost r j) := by
  let f (k : ℕ × Fin n) (v : List Bool) := v ++ if k.2 = i₀ then ts k.1 else g.ghost k.1 k.2
  have hm : (g.toReal i₀ ts).inputs = g.ideal.base.inputs.map fun e => (e.1, f e.1 e.2) :=
    List.map_congr_left fun ((_, _), _) _ => rfl
  rw [hm]
  exact lookup_map_kv g.ideal.base.inputs f (r, j)

private theorem toReal_prefixSubmitted (i₀ : Fin n) (g : ReactiveRandGhost n)
    (ts : ℕ → List Bool) (r : ℕ) :
    (g.toReal i₀ ts).prefixSubmitted r = g.ideal.base.prefixSubmitted r := by
  simp [ReactiveSFEState.prefixSubmitted, toReal_lookup]

/-- Single-round conditional distribution of `i₀`'s share in round `r`. -/
@[expose] noncomputable def ReactiveRandGhost.roundPosterior (b : ℕ) (i₀ : Fin n)
    (g : ReactiveRandGhost n) (r : ℕ) : PMF (List Bool) :=
  if g.ideal.base.roundSubmitted r then
    PMF.pure (BitString.listXor b [g.ideal.tapes.getD r [],
      RandSFEGhost.otherTapes b i₀ (g.ghost r)])
  else BitString.uniformList b

/-- Independent product posterior of `i₀`'s shares across rounds `0, …, R - 1`. -/
@[expose] noncomputable def ReactiveRandGhost.tapesPosterior (R b : ℕ) (i₀ : Fin n)
    (g : ReactiveRandGhost n) : PMF (ℕ → List Bool) :=
  reactiveRandProdPMF (g.roundPosterior b i₀) R

/-- Reachable length invariant for `ReactiveRandGhost`. -/
structure ReactiveRandGhost.Valid (κ : ℕ) (i₀ : Fin n) (g : ReactiveRandGhost n) : Prop where
  /-- Captured security parameter equals `κ`. -/
  secParam_eq : g.ideal.base.secParam = κ
  /-- Every recorded input has length `cfg.wIn κ`. -/
  inputs_length : ∀ r i v, g.ideal.base.inputs.lookup (r, i) = some v → v.length = cfg.wIn κ
  /-- Every recorded key belongs to a round `< cfg.maxRounds κ`. -/
  keys_lt : ∀ r i v, ((r, i), v) ∈ g.ideal.base.inputs → r < cfg.maxRounds κ
  /-- Pre-allocated tape list length equals `cfg.maxRounds κ`. -/
  tapes_length : g.ideal.tapes.length = cfg.maxRounds κ
  /-- Every tape slot `< cfg.maxRounds κ` has length `wRand κ`. -/
  tapes_entry : ∀ r < cfg.maxRounds κ, (g.ideal.tapes.getD r []).length = wRand κ
  /-- Every recorded non-`i₀` ghost share has length `wRand κ`. -/
  ghost_length : ∀ r i, i ≠ i₀ → (g.ideal.base.inputs.lookup (r, i)).isSome →
    (g.ghost r i).length = wRand κ

/-- An activation is admissible for honest party `i₀` if any adversary-chosen share has length `b`
and belongs to a party other than `i₀`. -/
@[expose] def ReactiveRandOp.Admissible (b : ℕ) (i₀ : Fin n) : ReactiveRandOp n → Prop
  | .submit _ i _ (some r) => r.length = b ∧ i ≠ i₀
  | _ => True

private theorem eval_drawTape (b : ℕ) (t : Option (List Bool)) :
    (t.elim (BitString.uniformBits b) pure).eval = randSFETapeLaw b t := by
  cases t <;> simp [randSFETapeLaw]

private theorem length_mem_tapeLaw {b : ℕ} {i₀ : Fin n} {r : ℕ} {i : Fin n} {x : List Bool}
    {t : Option (List Bool)} (h : (ReactiveRandOp.submit r i x t).Admissible b i₀)
    {ri : List Bool} (hri : ri ∈ (randSFETapeLaw b t).support) : ri.length = b := by
  cases t with
  | none => exact BitString.length_of_mem_support_uniformList hri
  | some r' =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hri
    exact h.1

private theorem onBackdoor_inputs (q : ReactiveSFEBackdoor n) (s : ReactiveRandSFEState n) :
    (s.onBackdoor cfg q).2.base.inputs = s.base.inputs := by
  cases q with
  | query _ => rfl
  | abort =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl
  | deliver _ _ =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl

private theorem onInput_rejected {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x : List Bool}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hrej : ¬(r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
      g.ideal.base.inputs.lookup (r₀, i) = none)) :
    g.ideal.onInput cfg F i (.input r₀ x) = pure (none, g.ideal) := by
  dsimp only [ReactiveRandSFEState.onInput]
  by_cases h : (decide (r₀ < cfg.maxRounds g.ideal.base.secParam) &&
      decide (x.length = cfg.wIn g.ideal.base.secParam) &&
      (g.ideal.base.inputs.lookup (r₀, i)).isNone) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      hg.secParam_eq] at h
    rcases h with ⟨⟨hr, hx⟩, hnone⟩
    exact absurd ⟨hr, hx, hnone⟩ hrej
  · rw [ite_eq_right h]

/-- On the support of `tapesPosterior`, one round `t ≤ r` of `reactiveRandDetF` on `g.toReal i₀ ts`
agrees with `F` evaluated on `g.ideal`'s inputs and tape `g.ideal.tapes.getD t []`. -/
theorem ReactiveRandGhost.detStep_toReal {κ : ℕ} {i₀ : Fin n} {g : ReactiveRandGhost n}
    (hg : g.Valid cfg wRand κ i₀) {ts : ℕ → List Bool}
    (hts : ts ∈ (g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).support)
    {r t : ℕ} (hr : r < cfg.maxRounds κ) (hpre : g.ideal.base.prefixSubmitted r = true)
    (ht : t ≤ r) {st : List Bool} (hst : st.length = cfg.wState κ) :
    reactiveRandDetF n cfg wRand F
        (κ, st ++ (List.ofFn ((g.toReal i₀ ts).roundInputs t)).flatten) =
      F (κ, st ++ (List.ofFn (g.ideal.base.roundInputs t)).flatten ++ g.ideal.tapes.getD t []) := by
  have hround : (g.toReal i₀ ts).roundInputs t =
      fun j => g.ideal.base.roundInputs t j ++ Function.update (g.ghost t) i₀ (ts t) j := by
    funext j
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j)
    dsimp only [ReactiveSFEState.roundInputs]
    rw [toReal_lookup, hv]
    by_cases hj : j = i₀ <;> simp [hj]
  have hts_eq : ts t = BitString.listXor (wRand κ)
      [g.ideal.tapes.getD t [], RandSFEGhost.otherTapes (wRand κ) i₀ (g.ghost t)] := by
    have hmem := mem_support_reactiveRandProdPMF hts t (Nat.lt_of_le_of_lt ht hr)
    have hrs : g.ideal.base.roundSubmitted t = true :=
      (g.ideal.base.roundSubmitted_eq_true t).mpr
        ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht)
    rw [ReactiveRandGhost.roundPosterior, ite_eq_left hrs] at hmem
    exact (PMF.mem_support_pure_iff _ _).mp hmem
  rw [hround, reactiveRandDetF_eq_of_length cfg wRand F κ hst (fun j => ?_) (fun j => ?_),
    hts_eq, listXor_posterior (wRand κ) i₀ (g.ghost t)
      (hg.tapes_entry t (Nat.lt_of_le_of_lt ht hr))]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j)
    simpa [ReactiveSFEState.roundInputs, hv] using hg.inputs_length t j v hv
  · by_cases hj : j = i₀
    · subst hj
      simp [hts_eq]
    · rw [Function.update_of_ne hj]
      exact hg.ghost_length t j hj ((g.ideal.base.prefixSubmitted_eq_true r).mp hpre t ht j)

/-- On the support of `tapesPosterior`, real deterministic polls agree pointwise with ideal
randomized polls. -/
theorem ReactiveRandGhost.detQuery_toReal {κ : ℕ} {i₀ : Fin n} {g : ReactiveRandGhost n}
    (hg : g.Valid cfg wRand κ i₀) {ts : ℕ → List Bool}
    (hts : ts ∈ (g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).support) (r : ℕ) (i : Fin n) :
    ((g.toReal i₀ ts).onInput (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F) i
      (.query r)).1 =
      if decide (r < cfg.maxRounds g.ideal.base.secParam) then
        if g.ideal.base.delivered.contains (r, i) then
          if g.ideal.base.prefixSubmitted r then
            some (.output (reactiveRandEvalAt (cfg.wState g.ideal.base.secParam)
              (cfg.wOut g.ideal.base.secParam) (fun u => F (g.ideal.base.secParam, u))
              g.ideal.base.roundInputs (fun t => g.ideal.tapes.getD t []) r i))
          else none
        else if g.ideal.base.aborted then some .aborted else none
      else none := by
  have hsec := hg.secParam_eq
  have hsecR : (g.toReal i₀ ts).secParam = κ := hsec
  have hdelR : (g.toReal i₀ ts).delivered = g.ideal.base.delivered := rfl
  have habR : (g.toReal i₀ ts).aborted = g.ideal.base.aborted := rfl
  by_cases hr : r < cfg.maxRounds κ
  · by_cases hdel : g.ideal.base.delivered.contains (r, i) = true
    · by_cases hpre : g.ideal.base.prefixSubmitted r = true
      · have hstEq : ∀ t ≤ r, reactiveSFEStateAt (cfg.wState κ)
            (fun u => reactiveRandDetF n cfg wRand F (κ, u)) (g.toReal i₀ ts).roundInputs t =
            reactiveRandStateAt (cfg.wState κ) (fun u => F (κ, u)) g.ideal.base.roundInputs
              (fun t => g.ideal.tapes.getD t []) t := by
          intro t
          induction t with
          | zero => exact fun _ => rfl
          | succ t ih =>
            intro ht
            have hlt : t ≤ r := Nat.le_of_succ_le ht
            simp only [reactiveSFEStateAt, reactiveSFENextState, reactiveRandStateAt,
              reactiveRandNextState, ih hlt,
              g.detStep_toReal cfg wRand F hg hts hr hpre hlt (length_reactiveRandStateAt ..)]
        rw [ReactiveSFEState.onInput, toReal_prefixSubmitted]
        simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, hr, hdel, hpre, decide_true, ↓reduceIte,
          reactiveSFEEvalAt, reactiveRandEvalAt, hstEq r le_rfl,
          g.detStep_toReal cfg wRand F hg hts hr hpre le_rfl (length_reactiveRandStateAt ..),
          Fin.val_cast]
      · rw [ReactiveSFEState.onInput, toReal_prefixSubmitted]
        simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, hr, hdel,
          Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, decide_true, ↓reduceIte]
    · rw [ReactiveSFEState.onInput]
      simp only [reactiveRandDetCfg, hsec, hsecR, hdelR, habR, hr,
        Bool.eq_false_iff.mpr hdel, Bool.false_eq_true, decide_true, ↓reduceIte]
      split_ifs <;> rfl
  · rw [ReactiveSFEState.onInput]
    simp only [reactiveRandDetCfg, hsec, hsecR, hr, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Accepting a submission in `g.toReal i₀ ts` updates the reconstructed real state to the image of
the updated ghost state, replacing `ts r₀` with `ri` when `i = i₀`. -/
theorem ReactiveRandGhost.toReal_accept_eq {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x ri : List Bool}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hr₀ : r₀ < cfg.maxRounds κ) (hx : x.length = cfg.wIn κ)
    (hri : ri.length = wRand κ) (hnone : g.ideal.base.inputs.lookup (r₀, i) = none)
    (ts : ℕ → List Bool) (tapes' : List (List Bool)) :
    let b : ReactiveSFEState n :=
      { secParam := g.ideal.base.secParam, inputs := ((r₀, i), x) :: g.ideal.base.inputs
        delivered := g.ideal.base.delivered, aborted := g.ideal.base.aborted
        canAbort := g.ideal.base.canAbort }
    let gh' := Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)
    ((g.toReal i₀ ts).onInput (reactiveRandDetCfg cfg wRand) (reactiveRandDetF n cfg wRand F) i
      (.input r₀ (x ++ ri))).2 =
      (⟨⟨b, tapes'⟩, gh'⟩ : ReactiveRandGhost n).toReal i₀
        (if i = i₀ then Function.update ts r₀ ri else ts) := by
  dsimp only [ReactiveSFEState.onInput, reactiveRandDetCfg]
  rw [toReal_lookup, hnone]
  simp only [hg.secParam_eq, hr₀, List.length_append, hx, hri, decide_true, Option.map_none,
    Option.isNone_none, Bool.and_self, ↓reduceIte, ReactiveRandGhost.toReal, List.map_cons]
  congr 1
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun ((r, j), v) he => ?_)
  · by_cases hi : i = i₀ <;> simp [hi]
  · have hne : (r, j) ≠ (r₀, i) := ne_of_lookup_eq_none hnone he
    by_cases hr : r = r₀
    · have hne2 : j ≠ i := fun h => hne (Prod.ext hr h)
      by_cases hj : j = i₀ <;> by_cases hi : i = i₀ <;>
        first | exact absurd (hj.trans hi.symm) hne2 | simp [hr, hj, hi, hne2]
    · by_cases hj : j = i₀ <;> by_cases hi : i = i₀ <;> simp [hr, hj, hi]

private theorem roundPosterior_submit_other {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x ri : List Bool}
    {g : ReactiveRandGhost n} {tapes' : List (List Bool)}
    (ht : ∀ r ≠ r₀, tapes'.getD r [] = g.ideal.tapes.getD r []) :
    let base' : ReactiveSFEState n :=
      { secParam := g.ideal.base.secParam, inputs := ((r₀, i), x) :: g.ideal.base.inputs
        delivered := g.ideal.base.delivered, aborted := g.ideal.base.aborted
        canAbort := g.ideal.base.canAbort }
    Function.update (ReactiveRandGhost.roundPosterior (wRand κ) i₀
      ⟨⟨base', tapes'⟩, Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)⟩) r₀
        (PMF.pure []) =
      Function.update (g.roundPosterior (wRand κ) i₀) r₀ (PMF.pure []) := by
  intro base'
  funext r
  by_cases hrr : r = r₀
  · simp [hrr]
  · simp only [Function.update_of_ne hrr, ReactiveRandGhost.roundPosterior,
      ReactiveSFEState.roundSubmitted, base', ht r hrr]
    congr 2
    exact List.all_congr rfl fun j => by
      simp [List.lookup_cons_eq_ite, show (r, j) ≠ (r₀, i) from fun h => hrr (congrArg Prod.fst h)]

/-- Ideal-side posterior law after an accepted submission in round `r₀`: factors coordinate `r₀`
out as a fresh uniform `wRand κ`-bit share regardless of whether round `r₀` just completed. -/
theorem ReactiveRandGhost.bind_tapesPosterior_submit_rhs {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ}
    {x ri : List Bool}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hr₀ : r₀ < cfg.maxRounds κ) (hx : x.length = cfg.wIn κ)
    (hnone : g.ideal.base.inputs.lookup (r₀, i) = none) :
    let base' : ReactiveSFEState n :=
      { secParam := g.ideal.base.secParam, inputs := ((r₀, i), x) :: g.ideal.base.inputs
        delivered := g.ideal.base.delivered, aborted := g.ideal.base.aborted
        canAbort := g.ideal.base.canAbort }
    let gh' := Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)
    let μRest := reactiveRandProdPMF (Function.update (g.roundPosterior (wRand κ) i₀) r₀
      (PMF.pure [])) (cfg.maxRounds κ)
    ((g.ideal.onInput cfg F i (.input r₀ x)).eval.bind fun y =>
      (ReactiveRandGhost.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀ ⟨y.2, gh'⟩).map fun ts =>
        ((Sum.inl none : ReactiveSFEIdealR n),
          (⟨y.2, gh'⟩ : ReactiveRandGhost n).toReal i₀ ts)) =
      μRest.bind fun ts => (BitString.uniformList (wRand κ)).map fun r =>
        ((Sum.inl none : ReactiveSFEIdealR n),
          (⟨⟨base', g.ideal.tapes⟩, gh'⟩ : ReactiveRandGhost n).toReal i₀
            (Function.update ts r₀ r)) := by
  intro base' gh' μRest
  rw [ReactiveRandSFEState.onInput, ite_eq_left (by simp [hg.secParam_eq, hr₀, hx, hnone])]
  dsimp only
  by_cases hdone : base'.roundSubmitted r₀ = true
  · rw [ite_eq_left hdone, ProbComp.eval_map, BitString.eval_uniformBits,
      hg.tapes_entry r₀ hr₀, PMF.bind_map]
    have hspl (tp : List Bool) :
        ReactiveRandGhost.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀
            ⟨⟨base', g.ideal.tapes.set r₀ tp⟩, gh'⟩ =
          μRest.bind fun ts => PMF.pure (Function.update ts r₀
            (BitString.listXor (wRand κ) [tp, RandSFEGhost.otherTapes (wRand κ) i₀ (gh' r₀)])) := by
      rw [ReactiveRandGhost.tapesPosterior, reactiveRandProdPMF_split _ hr₀,
        roundPosterior_submit_other wRand (fun r hne =>
          Cslib.ForMathlib.List.getD_set_ne (Ne.symm hne))]
      refine congrArg (PMF.bind _) (funext fun ts => ?_)
      simp only [ReactiveRandGhost.roundPosterior, hdone, ↓reduceIte,
        Cslib.ForMathlib.List.getD_set_self (hg.tapes_length.symm ▸ hr₀), PMF.pure_map]
    dsimp only [base'] at hspl
    simp only [Function.comp_def, hspl, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ts => ?_)
    exact BitString.uniformList_bind_listXor_left (wRand κ)
      (RandSFEGhost.otherTapes (wRand κ) i₀ (gh' r₀)) fun r =>
        PMF.pure ((Sum.inl none : ReactiveSFEIdealR n),
          (⟨⟨base', g.ideal.tapes⟩, gh'⟩ : ReactiveRandGhost n).toReal i₀ (Function.update ts r₀ r))
  · rw [ite_eq_right hdone, ProbComp.eval_pure, PMF.pure_bind, ReactiveRandGhost.tapesPosterior,
      reactiveRandProdPMF_split _ hr₀, roundPosterior_submit_other wRand (fun _ _ => rfl)]
    have hnr : ReactiveRandGhost.roundPosterior (wRand κ) i₀ ⟨⟨base', g.ideal.tapes⟩, gh'⟩ r₀ =
        BitString.uniformList (wRand κ) := by
      rw [ReactiveRandGhost.roundPosterior, ite_eq_right hdone]
    dsimp only [base'] at hnr
    rw [hnr]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl

/-- Accepted submission coupling: factors coordinate `r₀` out of `tapesPosterior` and applies XOR
uniformity. -/
theorem ReactiveRandGhost.bind_tapesPosterior_submit_acc {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ}
    {x : List Bool} {t : Option (List Bool)} {g : ReactiveRandGhost n}
    (hg : g.Valid cfg wRand κ i₀) (hop : (ReactiveRandOp.submit r₀ i x t).Admissible (wRand κ) i₀)
    (hr₀ : r₀ < cfg.maxRounds κ) (hx : x.length = cfg.wIn κ)
    (hnone : g.ideal.base.inputs.lookup (r₀, i) = none) :
    ((g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).bind fun ts =>
      ReactiveRandOp.realStep cfg wRand F (wRand κ) (.submit r₀ i x t) (g.toReal i₀ ts)) =
      (g.step cfg wRand F κ (.submit r₀ i x t)).eval.bind fun y =>
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts =>
          (y.1, y.2.toReal i₀ ts) := by
  let base' : ReactiveSFEState n :=
    { secParam := g.ideal.base.secParam, inputs := ((r₀, i), x) :: g.ideal.base.inputs
      delivered := g.ideal.base.delivered, aborted := g.ideal.base.aborted
      canAbort := g.ideal.base.canAbort }
  let μRest := reactiveRandProdPMF (Function.update (g.roundPosterior (wRand κ) i₀) r₀
    (PMF.pure [])) (cfg.maxRounds κ)
  have hnotDone : g.ideal.base.roundSubmitted r₀ = false := Bool.eq_false_iff.mpr fun h => by
    simpa [hnone] using (g.ideal.base.roundSubmitted_eq_true r₀).mp h i
  simp only [ReactiveRandGhost.step, ProbComp.eval_bind, ProbComp.eval_pure, eval_drawTape,
    hg.secParam_eq, hr₀, hx, hnone, and_self, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
    g.bind_tapesPosterior_submit_rhs cfg wRand F hg hr₀ hx hnone]
  rw [ReactiveRandGhost.tapesPosterior, reactiveRandProdPMF_split _ hr₀,
    show g.roundPosterior (wRand κ) i₀ r₀ = BitString.uniformList (wRand κ) by
      simp [ReactiveRandGhost.roundPosterior, hnotDone],
    PMF.bind_comm (randSFETapeLaw (wRand κ) t) μRest]
  simp only [ReactiveRandOp.realStep, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ts => ?_)
  have hstep (r : List Bool) := Probability.PMF.bind_congr_on_support (randSFETapeLaw (wRand κ) t) _
    (fun ri => PMF.pure ((Sum.inl none : ReactiveSFEIdealR n),
      (⟨⟨base', g.ideal.tapes⟩, Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)⟩ :
        ReactiveRandGhost n).toReal i₀ (Function.update ts r₀ (if i = i₀ then ri else r))))
    fun ri hri => congrArg (fun s => PMF.pure ((Sum.inl none : ReactiveSFEIdealR n), s)) <| by
      have hacc := g.toReal_accept_eq cfg wRand F hg hr₀ hx (length_mem_tapeLaw hop hri) hnone
        (Function.update ts r₀ r) g.ideal.tapes
      split_ifs at hacc ⊢ with hi <;> simpa [Function.update_idem] using hacc
  simp only [hstep, base', hg.secParam_eq]
  by_cases hi : i = i₀
  · subst hi
    cases t with
    | some _ => exact absurd rfl hop.2
    | none =>
      have hR (b : ReactiveSFEState n) (ri r : List Bool) :
          (⟨⟨b, g.ideal.tapes⟩, Function.update g.ghost r₀ (Function.update (g.ghost r₀) i ri)⟩ :
            ReactiveRandGhost n).toReal i (Function.update ts r₀ r) =
          (⟨⟨b, g.ideal.tapes⟩, g.ghost⟩ : ReactiveRandGhost n).toReal i
            (Function.update ts r₀ r) := by
        simp only [ReactiveRandGhost.toReal]
        congr 1
        exact List.map_congr_left fun ((r', j), _) _ => by
          by_cases h1 : j = i <;> by_cases h2 : r' = r₀ <;> simp [h1, h2]
      simp only [↓reduceIte, randSFETapeLaw, Option.elim_none, hR, PMF.map, Function.comp_def,
        PMF.bind_const]
  · simp only [hi, ↓reduceIte, PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _

private theorem bind_tapesPosterior_submit_rej {κ : ℕ} {i₀ i : Fin n} {r₀ : ℕ} {x : List Bool}
    {t : Option (List Bool)} {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : (ReactiveRandOp.submit r₀ i x t).Admissible (wRand κ) i₀)
    (hrej : ¬(r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
      g.ideal.base.inputs.lookup (r₀, i) = none)) :
    ((g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).bind fun ts =>
      ReactiveRandOp.realStep cfg wRand F (wRand κ) (.submit r₀ i x t) (g.toReal i₀ ts)) =
      (g.step cfg wRand F κ (.submit r₀ i x t)).eval.bind fun y =>
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts =>
          (y.1, y.2.toReal i₀ ts) := by
  simp only [ReactiveRandGhost.step, hg.secParam_eq, hrej, ↓reduceIte,
    onInput_rejected cfg wRand F hg hrej, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_const, ReactiveRandOp.realStep]
  refine congrArg (PMF.bind _) (funext fun ts => ?_)
  refine (Probability.PMF.bind_congr_on_support (randSFETapeLaw (wRand κ) t) _
    (fun _ => PMF.pure (.inl none, g.toReal i₀ ts)) fun ri hri => ?_).trans (PMF.bind_const _ _)
  have hreal : ((g.toReal i₀ ts).onInput (reactiveRandDetCfg cfg wRand)
      (reactiveRandDetF n cfg wRand F) i (.input r₀ (x ++ ri))).2 = g.toReal i₀ ts := by
    dsimp only [ReactiveSFEState.onInput, reactiveRandDetCfg]
    split_ifs with h
    · rw [toReal_lookup] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append,
        length_mem_tapeLaw hop hri, Nat.add_right_cancel_iff, Option.isNone_map,
        Option.isNone_iff_eq_none, ReactiveRandGhost.toReal, hg.secParam_eq] at h
      rcases h with ⟨⟨hr, hx⟩, hnone⟩
      exact absurd ⟨hr, hx, hnone⟩ hrej
    · rfl
  exact congrArg (fun s => PMF.pure ((Sum.inl none : ReactiveSFEIdealR n), s)) hreal

/-- Reconstructing the real state via `toReal i₀ ts` commutes with `onBackdoor`. -/
theorem ReactiveRandGhost.onBackdoor_toReal (q : ReactiveSFEBackdoor n) (i₀ : Fin n)
    (g : ReactiveRandGhost n) (ts : ℕ → List Bool) :
    (g.toReal i₀ ts).onBackdoor (reactiveRandDetCfg cfg wRand) q =
      ((g.ideal.onBackdoor cfg q).1,
        (⟨(g.ideal.onBackdoor cfg q).2, g.ghost⟩ : ReactiveRandGhost n).toReal i₀ ts) := by
  cases q with
  | abort =>
    by_cases hca : g.ideal.base.canAbort = true <;>
      simp [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor,
        ReactiveRandGhost.toReal, hca]
  | query r =>
    have hsub : (fun i => ((g.toReal i₀ ts).inputs.lookup (r, i)).isSome) =
        fun i => (g.ideal.base.inputs.lookup (r, i)).isSome :=
      funext fun i => by rw [toReal_lookup, Option.isSome_map]
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor,
      ReactiveSFEState.roundStatus, reactiveRandDetCfg]
    rw [hsub]
    by_cases hr : r < cfg.maxRounds g.ideal.base.secParam <;> simp [hr, ReactiveRandGhost.toReal]
  | deliver r j =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor, reactiveRandDetCfg]
    rw [toReal_prefixSubmitted]
    dsimp only [ReactiveRandGhost.toReal]
    cases h : (decide (r < cfg.maxRounds g.ideal.base.secParam) && !g.ideal.base.aborted &&
        g.ideal.base.prefixSubmitted r) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ite_eq_right (Bool.eq_false_iff.mp h)
    · exact ite_eq_left h

/-- The product posterior `tapesPosterior` commutes with every admissible `ReactiveRandOp`. -/
theorem ReactiveRandGhost.bind_tapesPosterior_realStep {κ : ℕ} {i₀ : Fin n} {op : ReactiveRandOp n}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : op.Admissible (wRand κ) i₀) :
    ((g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).bind fun ts =>
      ReactiveRandOp.realStep cfg wRand F (wRand κ) op (g.toReal i₀ ts)) =
      (g.step cfg wRand F κ op).eval.bind fun y =>
        (y.2.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀).map fun ts =>
          (y.1, y.2.toReal i₀ ts) := by
  cases op with
  | noop =>
    simp only [ReactiveRandGhost.step, ReactiveRandOp.realStep, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  | submit r₀ i x t =>
    by_cases hacc : r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
        g.ideal.base.inputs.lookup (r₀, i) = none
    · rcases hacc with ⟨hr₀, hx, hnone⟩
      exact g.bind_tapesPosterior_submit_acc cfg wRand F hg hop hr₀ hx hnone
    · exact bind_tapesPosterior_submit_rej cfg wRand F hg hop hacc
  | poll r i =>
    have hq : g.ideal.onInput cfg F i (.query r) =
        pure (if decide (r < cfg.maxRounds g.ideal.base.secParam) then
          if g.ideal.base.delivered.contains (r, i) then
            if g.ideal.base.prefixSubmitted r then
              some (.output (reactiveRandEvalAt (cfg.wState g.ideal.base.secParam)
                (cfg.wOut g.ideal.base.secParam) (fun u => F (g.ideal.base.secParam, u))
                g.ideal.base.roundInputs (fun t => g.ideal.tapes.getD t []) r i))
            else none
          else if g.ideal.base.aborted then some .aborted else none
        else none, g.ideal) := by
      dsimp only [ReactiveRandSFEState.onInput]
      split_ifs <;> rfl
    simp only [ReactiveRandGhost.step, hq, pure_bind, ProbComp.eval_pure, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_
    dsimp only [ReactiveRandOp.realStep]
    rw [g.detQuery_toReal cfg wRand F hg hts]
    rfl
  | back q =>
    have hpost : (⟨(g.ideal.onBackdoor cfg q).2, g.ghost⟩ : ReactiveRandGhost n).tapesPosterior
        (cfg.maxRounds κ) (wRand κ) i₀ = g.tapesPosterior (cfg.maxRounds κ) (wRand κ) i₀ :=
      reactiveRandProdPMF_congr fun r _ => by
        have hsub : (g.ideal.onBackdoor cfg q).2.base.roundSubmitted r =
            g.ideal.base.roundSubmitted r := by
          simp only [ReactiveSFEState.roundSubmitted, onBackdoor_inputs]
        have ht : (g.ideal.onBackdoor cfg q).2.tapes = g.ideal.tapes := rfl
        simp only [ReactiveRandGhost.roundPosterior, hsub, ht]
    simp only [ReactiveRandGhost.step, ProbComp.eval_pure, PMF.pure_bind, hpost,
      ReactiveRandOp.realStep, ReactiveRandGhost.onBackdoor_toReal]
    rfl

private theorem onBackdoor_secParam (q : ReactiveSFEBackdoor n) (s : ReactiveRandSFEState n) :
    (s.onBackdoor cfg q).2.base.secParam = s.base.secParam := by
  cases q with
  | query _ => rfl
  | abort | deliver _ _ =>
    dsimp only [ReactiveRandSFEState.onBackdoor, ReactiveSFEState.onBackdoor]
    split_ifs <;> rfl

/-- Every admissible `ReactiveRandOp` preserves `ReactiveRandGhost.Valid`. -/
theorem ReactiveRandGhost.valid_step {κ : ℕ} {i₀ : Fin n} {op : ReactiveRandOp n}
    {g : ReactiveRandGhost n} (hg : g.Valid cfg wRand κ i₀)
    (hop : op.Admissible (wRand κ) i₀) {y : ReactiveSFEIdealR n × ReactiveRandGhost n}
    (hy : y ∈ (g.step cfg wRand F κ op).eval.support) : y.2.Valid cfg wRand κ i₀ := by
  cases op with
  | noop => exact (PMF.mem_support_pure_iff _ _).mp hy ▸ hg
  | poll r i =>
    supp_cases hy [ReactiveRandGhost.step] with ⟨y', hy', rfl⟩
    dsimp only [ReactiveRandSFEState.onInput] at hy'
    split_ifs at hy' <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy' <;> exact hg
  | back q =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    have hin := onBackdoor_inputs cfg q g.ideal
    exact ⟨(onBackdoor_secParam cfg q g.ideal).trans hg.secParam_eq,
      fun r j v hv => hg.inputs_length r j v (hin ▸ hv),
      fun r j v he => hg.keys_lt r j v (hin ▸ he),
      hg.tapes_length, hg.tapes_entry, fun r j h0 hj => hg.ghost_length r j h0 (hin ▸ hj)⟩
  | submit r₀ i x t =>
    supp_cases hy [ReactiveRandGhost.step, eval_drawTape] with ⟨ri, hri, y', hy', rfl⟩
    by_cases hacc : r₀ < cfg.maxRounds κ ∧ x.length = cfg.wIn κ ∧
        g.ideal.base.inputs.lookup (r₀, i) = none
    · rcases hacc with ⟨hr₀, hx, hnone⟩
      simp only [hg.secParam_eq, hr₀, hx, hnone, and_self, ↓reduceIte]
      rw [ReactiveRandSFEState.onInput,
        ite_eq_left (by simp [hg.secParam_eq, hr₀, hx, hnone])] at hy'
      obtain ⟨hbase, htlen, htentry⟩ : y'.2.base =
            { g.ideal.base with inputs := ((r₀, i), x) :: g.ideal.base.inputs } ∧
          y'.2.tapes.length = cfg.maxRounds κ ∧
          ∀ r < cfg.maxRounds κ, (y'.2.tapes.getD r []).length = wRand κ := by
        dsimp only at hy'
        split_ifs at hy'
        · rw [ProbComp.eval_map, BitString.eval_uniformBits, PMF.mem_support_map_iff] at hy'
          obtain ⟨tp, htp, rfl⟩ := hy'
          refine ⟨rfl, by simpa using hg.tapes_length, fun r hr => ?_⟩
          by_cases hrr : r₀ = r
          · subst hrr
            simpa only [Cslib.ForMathlib.List.getD_set_self (hg.tapes_length.symm ▸ hr)] using
              (BitString.length_of_mem_support_uniformList htp).trans (hg.tapes_entry r₀ hr)
          · simpa only [Cslib.ForMathlib.List.getD_set_ne hrr] using hg.tapes_entry r hr
        · exact (PMF.mem_support_pure_iff _ _).mp hy' ▸ ⟨rfl, hg.tapes_length, hg.tapes_entry⟩
      refine ⟨hbase ▸ hg.secParam_eq, fun r j v hv => ?_, fun r j v he => ?_,
        htlen, htentry, fun r j h0 hj => ?_⟩
      · rw [hbase, List.lookup_cons_eq_ite] at hv
        split_ifs at hv
        · exact (Option.some.inj hv).symm ▸ hx
        · exact hg.inputs_length r j v hv
      · rw [hbase] at he
        exact (List.mem_cons.mp he).elim (fun h => match h with | rfl => hr₀) (hg.keys_lt r j v)
      · rw [hbase, List.lookup_cons_eq_ite] at hj
        split_ifs at hj with hkey
        · rcases Prod.mk.inj hkey with ⟨rfl, rfl⟩
          simpa [Function.update_self] using length_mem_tapeLaw hop hri
        · by_cases hrr : r = r₀
          · subst hrr
            simpa [Function.update_self, Function.update_of_ne (fun h => hkey (congrArg (r, ·) h))]
              using hg.ghost_length r j h0 hj
          · simpa [Function.update_of_ne hrr] using hg.ghost_length r j h0 hj
    · rw [onInput_rejected cfg wRand F hg hacc] at hy'
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy'
      simp only [hg.secParam_eq, hacc, ↓reduceIte]
      exact hg

end Coupling

end Cslib.Crypto.Protocols.UC

end
