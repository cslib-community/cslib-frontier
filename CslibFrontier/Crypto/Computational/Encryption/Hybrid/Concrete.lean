/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.CompositionCCA
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for KEM–DEM hybrid encryption

This module provides explicit `(t, ε)` and `(t, q, ε)` concrete security composition theorems for
KEM–DEM hybrid encryption (`hybridEncrypt`, `hybridDecrypt`) directly over
`Cslib.Crypto.Game.IndistinguishableWithin`, complementing the asymptotic results in
`CslibFrontier/Crypto/Computational/Encryption/Hybrid.lean` and
`CslibFrontier/Crypto/Computational/Encryption/Hybrid/CompositionCCA.lean`.

For IND-CPA hybrid encryption, all algorithms and reduction wrappers are closed `ProbComp` programs,
so every deterministic glue operation and sequential call is tracked concretely via
`Cslib.Probability.ComputesInTimeOn` and `Cslib.Crypto.Game.WithinTimeUpTo`, yielding explicit
reduction time maps `Φ_KEM` and `Φ_DEM` (linear in the adversary's two-stage runtime `(t₁, t₂)` plus
polynomial encoding/cryptographic scheme overhead) and the `2 * ε_KEM(Φ_KEM) + ε_DEM(Φ_DEM)` and
`ε_KEM(Φ_KEM,₀) + ε_KEM(Φ_KEM,₁) + ε_DEM(Φ_DEM)` concrete advantage bounds, together with
asymptotic recovery of `INDCPAOf` and `INDCPAOn`.

For IND-CCA2 hybrid encryption, we prove exact decryption-query preservation for
`hybridToKEMCCAHiddenBit` (`q₁ + q₂`) and `hybridToOneTimeCCAAdversary` (`(q₁, q₂)`), and lift
concrete `Game.IndistinguishableWithin` KEM-CCA and 1-time DEM-CCA bounds to `cca2GameOn`.

## Main definitions

* `Cslib.Crypto.Encryption.AdversaryWithinTimeUpTo`: concrete two-stage runtime predicate for
  `AdversaryOf Msg` using `Cslib.Crypto.Game.WithinTimeUpTo`.
* `Cslib.Crypto.Encryption.HybridWithin`: concrete `(t, ε)` KEM–DEM IND-CPA composition resource
  specification over `WithinTimeUpTo` and `AdversaryWithinTimeUpTo`.
* `Cslib.Crypto.Encryption.CCA2WithinQueries`: concrete decryption-query budget predicate for
  two-phase `CCA2AdversaryOf`.
* `Cslib.Crypto.Encryption.CCA2WithinTimeAndQueries`: combined concrete oracle-time and
  query-budget predicate for two-phase `WordCCA2Adversary`.

## Main results

* `Cslib.Crypto.Encryption.computesInTimeOn_pair`,
  `Cslib.Crypto.Encryption.computesInTimeOn_bind_with`: exact input-retaining closed step bounds
  via `Turing.MultiTapePTM.eval_seq_prependOutput`.
* `Cslib.Crypto.Encryption.nonempty_hybridWithin_of_isPPT`: polynomial-time `HybridWithin`
  certificate synthesis from `IsPPTOn` KEM and DEM algorithms.
* `Cslib.Crypto.Encryption.hybrid_indistinguishableWithin_two_mul`: explicit concrete `(t, ε)`
  KEM–DEM IND-CPA composition theorem (`2 * εKEM + εDEM`) over `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Encryption.hybrid_indistinguishableWithin`: two-distinguisher concrete `(t, ε)`
  KEM–DEM IND-CPA composition theorem (`εKEM₀ + εKEM₁ + εDEM`).
* `Cslib.Crypto.Encryption.hybrid_indistinguishableWithin_restrict`: concrete `(t, ε)` hybrid
  IND-CPA bound under `valid` when `valid` ignores `pk`.
* `Cslib.Crypto.Encryption.hybrid_otpWord_indistinguishableWithin`: unconditional-DEM `(t, ε)`
  hybrid bound specialized to `otpKeyWordEncrypt`.
* `Cslib.Crypto.Encryption.hybrid_indcpaOf_of_concrete`,
  `Cslib.Crypto.Encryption.hybrid_indcpaOn_of_concrete`: asymptotic `INDCPAOf` and `INDCPAOn`
  recovery from concrete KEM and DEM `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.Encryption.isQueryBounded_hybridToKEMCCAHiddenBit`,
  `Cslib.Crypto.Encryption.isQueryBounded_hybridToOneTimeCCAAdversary`: exact query bounds for the
  IND-CCA2 hybrid reductions.
* `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin_queries`,
  `Cslib.Crypto.Encryption.hybridCCA_indistinguishableWithin`: concrete query-bounded and
  `(t, q, ε)` KEM–DEM IND-CCA2 composition bounds over `Game.IndistinguishableWithin`.
* `Cslib.Crypto.Encryption.hybridCCA_indcca2On_of_concrete`: asymptotic `INDCCA2On` recovery from
  concrete KEM-CCA and 1-time DEM-CCA `Game.IndistinguishableWithin` bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 11
  (Exercise 11.9(b), §11.8, pp. 460–461) and Chapter 12 (Exercise 12.5(a), p. 513).
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Cslib Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped NNReal

/-! ### Prefix-maximum runtime wrapper and closed `ComputesInTimeOn` capture combinators -/

/-- Cumulative maximum of `f : ℕ → ℕ` over `0, ..., m`, turning any runtime schedule into a
monotone one while preserving upper bounds `∀ m ≤ L, f m ≤ t`. -/
def natMaxPrefix (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | m + 1 => max (natMaxPrefix f m) (f (m + 1))

theorem le_natMaxPrefix (f : ℕ → ℕ) (m : ℕ) : f m ≤ natMaxPrefix f m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

theorem natMaxPrefix_mono {f : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    natMaxPrefix f m₁ ≤ natMaxPrefix f m₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem natMaxPrefix_le_of_forall {f : ℕ → ℕ} {L t : ℕ} (h : ∀ m ≤ L, f m ≤ t)
    {m : ℕ} (hm : m ≤ L) : natMaxPrefix f m ≤ t := by
  induction m with
  | zero => exact h 0 hm
  | succ m ih => exact max_le (ih (Nat.le_of_succ_le hm)) (h (m + 1) hm)

private theorem runFrom_extendTapes_wordsCfg {k k' : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (e : Fin k ↪ Fin k') {x out : List Bool} {t : ℕ}
    (h : tm.runFrom (tm.initCfg x) t = wordsCfg x none (fun _ => []) out) :
    (tm.extendTapes e).runFrom ((tm.extendTapes e).initCfg x) t =
      wordsCfg x none (fun _ => []) out := by
  have hview : viewCfg e ((tm.extendTapes e).initCfg x) = tm.initCfg x := rfl
  rw [runFrom_extendTapes, hview, h]
  have hzero : ((tm.extendTapes e).initCfg x).workTapes = fun _ _ => none := rfl
  have hpos : ((tm.extendTapes e).initCfg x).workTapePos = fun _ => 0 := rfl
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext j <;> simp only [embed, wordsCfg, hzero, hpos]
  · cases partialInv e j <;> simp
  · cases partialInv e j <;> rfl

/-- Retain an efficiently computed framed prefix beside a closed `ComputesInTimeOn` program using
`Turing.MultiTapePTM.eval_seq_prependOutput`. -/
theorem computesInTimeOn_pair {α β γ : Type}
    {input : α ↪ List Bool} {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {f : α → β} {program : α → ProbComp γ} {tpre tp : α → ℕ}
    (hprog : ComputesInTimeOn input right tp program)
    (hpre : ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM k Bool State),
      ∀ a, tm.runFrom (tm.initCfg (input a)) (tpre a) =
        wordsCfg (input a) none (fun _ => []) (delimit (left (f a)))) :
    ComputesInTimeOn input (encProd left right) (fun a => tpre a + tp a)
      (fun a => (fun b => (f a, b)) <$> program a) := by
  obtain ⟨kp, StateP, hfinP, prepare, hprepare⟩ := hpre
  obtain ⟨ks, ControlS, hfinS, source, hsource⟩ := hprog
  let K := max kp ks
  let prepare' : MultiTapeTM K Bool StateP :=
    prepare.extendTapes (Fin.castLEEmb (le_max_left kp ks))
  let source' : MultiTapePTM K Bool ControlS :=
    MultiTapePTM.extendTapes source (Fin.castLEEmb (le_max_right kp ks))
  let _ : Fintype (StateP ⊕ ControlS) := Fintype.ofFinite _
  refine ⟨K, StateP ⊕ ControlS, inferInstance, (ofDeterministic prepare').seq source', fun a => ?_⟩
  have hprep_cfg : prepare'.runFrom (prepare'.initCfg (input a)) (tpre a) =
      wordsCfg (input a) none (fun _ => []) (delimit (left (f a))) :=
    runFrom_extendTapes_wordsCfg prepare (Fin.castLEEmb (le_max_left kp ks)) (hprepare a)
  have hsrc_halt : ∀ final ∈ (ProbComp.eval
      (source'.runClosedConfigFrom (tp a) (source'.initialConfig (input a)))).support,
      final.tapes.state = none := by
    intro final hfinal
    have hinit : source'.initialConfig (input a) =
        (source.initialConfig (input a)).embed (Fin.castLEEmb (le_max_right kp ks))
          (fun _ _ => none) (fun _ => 0) :=
      MultiTapeMachine.initialConfig_extendTapes source _ _
    rw [hinit, runClosedConfigFrom, MultiTapePTM.runConfigFrom_embed, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hfinal
    obtain ⟨orig, horig, rfl⟩ := hfinal
    exact (hsource a).2 orig horig
  refine ⟨?_, MultiTapePTM.seq_prependOutput_halted prepare' source' (input a)
    (delimit (left (f a))) (tpre a) (tp a) hprep_cfg hsrc_halt⟩
  rw [ProbComp.eval_map, PMF.map_comp,
    show (⇑(encProd left right) ∘ fun b => (f a, b)) =
      (fun w => delimit (left (f a)) ++ w) ∘ right by funext x; rfl,
    ← PMF.map_comp, (hsource a).1, ← MultiTapePTM.runClosed_extendTapes source
      (Fin.castLEEmb (le_max_right kp ks)),
    MultiTapePTM.eval_seq_prependOutput prepare' source' (input a)
      (delimit (left (f a))) (tpre a) (tp a) hprep_cfg hsrc_halt]

private theorem exists_delimit_runFrom :
    ∃ c d : ℕ, ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM k Bool State),
      ∀ x : List Bool, tm.runFrom (tm.initCfg x) (c * (x.length + 1) ^ d) =
        wordsCfg x none (fun _ => []) (delimit x) := by
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime (by fun_prop :
    ComputableInPolyTime (fun x : List Bool => delimit x) encBits encBits)
  exact ⟨c, d, k, State, hfin, tm, fun x => (htm x).runFrom_initCfg_eq⟩

/-- Retain an arbitrary `ComputableInPolyTime` function beside a closed `ComputesInTimeOn`
program, charging a polynomial time bound for computing and framing `f a`. -/
theorem computesInTimeOn_pair_poly {α β γ : Type}
    {input : α ↪ List Bool} {left : β ↪ List Bool} {right : γ ↪ List Bool}
    {f : α → β} {program : α → ProbComp γ} {tp : α → ℕ}
    (hprog : ComputesInTimeOn input right tp program)
    (hf : ComputableInPolyTime f input left) :
    ∃ c d : ℕ, ComputesInTimeOn input (encProd left right)
      (fun a => c * ((input a).length + 1) ^ d + tp a)
      (fun a => (fun b => (f a, b)) <$> program a) := by
  have hdel : ComputableInPolyTime (fun a => delimit (left (f a))) input encBits := by fun_prop
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := Internal.NormalForm.polyTime hdel
  exact ⟨c, d, computesInTimeOn_pair hprog
    ⟨k, State, hfin, tm, fun a => (htm a).runFrom_initCfg_eq⟩⟩

/-- Monadic bind with captured input for closed `ComputesInTimeOn` programs, using a universal
`delimit` prefix machine running within `c * (|(input a)| + 1) ^ d`. -/
theorem computesInTimeOn_bind_with {α β γ : Type}
    {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}
    {first : α → ProbComp β} {second : α → β → ProbComp γ}
    {t₁ t₂' : α → ℕ} {t₂ : α × β → ℕ}
    {c d k : ℕ} {State : Type} [Finite State]
    {tm : MultiTapeTM k Bool State}
    (htm : ∀ x : List Bool, tm.runFrom (tm.initCfg x) (c * (x.length + 1) ^ d) =
      wordsCfg x none (fun _ => []) (delimit x))
    (hfirst : ComputesInTimeOn input middle t₁ first)
    (hsecond : ComputesInTimeOn (encProd input middle) output t₂ (fun p => second p.1 p.2))
    (ht₂ : ∀ a b, b ∈ (ProbComp.eval (first a)).support → t₂ (a, b) ≤ t₂' a) :
    ComputesInTimeOn input output
      (fun a => 2 * (c * ((input a).length + 1) ^ d + t₁ a) + t₂' a + 4)
      (fun a => do let b ← first a; second a b) := by
  have hpair : ComputesInTimeOn input (encProd input middle)
      (fun a => c * ((input a).length + 1) ^ d + t₁ a)
      (fun a => (fun b => (a, b)) <$> first a) :=
    computesInTimeOn_pair hfirst ⟨k, State, inferInstance, tm, fun a => htm (input a)⟩
  have hbind := hpair.bind hsecond fun a p hp => by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    exact ht₂ a b hb
  simpa only [bind_map_left] using hbind

/-! ### Two-stage concrete adversary runtime predicate -/

/-- Uncurried second-stage guess program for `AdversaryOf Msg` taking framed `(state, ct)`. -/
def guessPair {Msg : Type} (adversary : AdversaryOf Msg) :
    ℕ → List Bool → ProbComp Bool :=
  fun n p => adversary.guess n (undelimit p) (dropDelimited p)

/-- Concrete two-stage runtime predicate for `AdversaryOf Msg`: `choose` halts in `t.1` steps on
public keys of length at most `pkLen n`, and `guess` halts in `t.2` steps on framed `(state, ct)`
pairs of encoded length at most `2 * t.1 + ctLen n t.1 + 2`. -/
def AdversaryWithinTimeUpTo {Msg : Type} (encMsg : Msg ↪ List Bool)
    (pkLen : ℕ → ℕ) (ctLen : ℕ → ℕ → ℕ) (n : ℕ) (t : ℕ × ℕ) (adversary : AdversaryOf Msg) :
    Prop :=
  Game.WithinTimeUpTo (encChoiceOut encMsg) pkLen n t.1 adversary.choose ∧
    ∃ T₂ : ℕ → ℕ → ℕ,
      (∀ m ≤ 2 * t.1 + ctLen n t.1 + 2, T₂ n m ≤ t.2) ∧
      ComputesInTime encBool T₂ (guessPair adversary)

/-- Every uniform strict PPT `AdversaryOf Msg` admits polynomially bounded time schedules `(t₁, t₂)`
satisfying `AdversaryWithinTimeUpTo` for any polynomially bounded `pkLen` and `ctLen`. -/
theorem AdversaryOf.IsPPT.exists_adversaryWithinTimeUpTo {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : AdversaryOf Msg} (h : AdversaryOf.IsPPT encMsg adversary)
    {pkLen : ℕ → ℕ} {ctLen : ℕ → ℕ → ℕ}
    (hpkLen : PolynomiallyBounded pkLen)
    (hctLen : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => ctLen n (f n))) :
    ∃ t₁ t₂ : ℕ → ℕ, PolynomiallyBounded t₁ ∧ PolynomiallyBounded t₂ ∧
      ∀ n, AdversaryWithinTimeUpTo encMsg pkLen ctLen n (t₁ n, t₂ n) adversary := by
  obtain ⟨T₁, hT₁pb, hT₁⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp h.choose
  obtain ⟨c₁, d₁, hc₁⟩ := hT₁pb.exists_le
  have hguessPPT : Probability.IsPPT encBool (guessPair adversary) := by
    have h2 : Probability.IsPPTOn encGuessInput encBool
        (fun p : ℕ × List Bool × List Bool => adversary.guess p.1 p.2.1 p.2.2) := h.guess
    ppt [guessPair]
  obtain ⟨T₂, hT₂pb, hT₂⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hguessPPT
  obtain ⟨c₂, d₂, hc₂⟩ := hT₂pb.exists_le
  let t₁ : ℕ → ℕ := fun n => c₁ * (n + pkLen n + 1) ^ d₁
  let t₂ : ℕ → ℕ := fun n => c₂ * (n + (2 * t₁ n + ctLen n (t₁ n) + 2) + 1) ^ d₂
  have ht₁ : PolynomiallyBounded t₁ := by dsimp only [t₁]; growth_poly
  have hct := hctLen ht₁
  have h2t₁ : PolynomiallyBounded (fun n => 2 * t₁ n) := PolynomiallyBounded.const 2 |>.mul ht₁
  have hsum1 : PolynomiallyBounded (fun n => n + 2 * t₁ n) := PolynomiallyBounded.id.add h2t₁
  have hsum2 : PolynomiallyBounded (fun n => n + 2 * t₁ n + ctLen n (t₁ n)) := hsum1.add hct
  have hbound : PolynomiallyBounded (fun n => n + (2 * t₁ n + ctLen n (t₁ n) + 2) + 1) := by
    have heq : (fun n => n + (2 * t₁ n + ctLen n (t₁ n) + 2) + 1) =
        fun n => (n + 2 * t₁ n + ctLen n (t₁ n)) + 3 := by
      funext n; omega
    rw [heq]
    exact hsum2.add (PolynomiallyBounded.const 3)
  have ht₂ : PolynomiallyBounded t₂ :=
    (PolynomiallyBounded.const c₂).mul (hbound.pow d₂)
  refine ⟨t₁, t₂, ht₁, ht₂, fun n => ⟨⟨T₁, fun m hm => ?_, hT₁⟩, T₂, fun m hm => ?_, hT₂⟩⟩
  · exact (hc₁ (n, m)).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁))
  · dsimp only at hm
    exact (hc₂ (n, m)).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) d₂))

/-! ### Deterministic glue bounds and concrete reduction runtimes for IND-CPA -/

private theorem computesTidily_mono_pow {k : ℕ} {State : Type} {tm : MultiTapeTM k Bool State}
    {inp out : List Bool} {c₀ d₀ c d : ℕ} (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (h : tm.ComputesTidilyInTimeAndSpace inp out
      (c₀ * (inp.length + 1) ^ d₀) (c₀ * (inp.length + 1) ^ d₀)) :
    tm.ComputesTidilyInTimeAndSpace inp out
      (c * (inp.length + 1) ^ d) (c * (inp.length + 1) ^ d) :=
  let hb : c₀ * (inp.length + 1) ^ d₀ ≤ c * (inp.length + 1) ^ d :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  h.mono hb hb

/-- Unwrap the delimited public key from `(n, encProd encBits encBits (pk, c))`. -/
abbrev kemUnwrapPk : ℕ × List Bool → ℕ × List Bool := fun p => (p.1, undelimit p.2)

/-- Select `(n, k, msg)` given `((n, encChallenge), (m₀, m₁), st), bit`. -/
abbrev kemSelectKeyMsg {Msg : Type} :
    ((ℕ × List Bool) × ChoiceOut Msg) × Bool → ℕ × List Bool × Msg :=
  fun (((n, encChallenge), ((m₀, m₁), _)), bit) =>
    (n, undelimit (dropDelimited encChallenge), if bit then m₁ else m₀)

/-- Assemble the second-stage hybrid guesser input `(n, (st, (ctKem, ctDem)))`. -/
abbrev kemPrepareGuess {Msg : Type} :
    (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool → ℕ × List Bool :=
  fun ((((n, encChallenge), (_, st)), _), ctDem) => (n, encProd encBits encBits
    (st, encProd encBits encBits (dropDelimited (dropDelimited encChallenge), ctDem)))

/-- Delimit the secret challenge bit for the KEM reduction post-processor. -/
abbrev kemKeepBit {Msg : Type} :
    (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool → List Bool :=
  fun ((_, bit), _) => delimit (encBool bit)

/-- Extract `(n, pk)` for the first stage of the DEM reduction adversary. -/
abbrev demPrepAdv : (ℕ × List Bool) × (List Bool × List Bool) → ℕ × List Bool :=
  fun ((n, _), (pk, _)) => (n, pk)

/-- Extract `(n, pk)` to invoke KEM encapsulation inside the DEM reduction. -/
abbrev demPrepEncaps {Msg : Type} :
    ((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg → ℕ × List Bool :=
  fun (((n, _), (pk, _)), _) => (n, pk)

/-- Package `((m₀, m₁), (ctKem, st))` as the DEM reduction's challenge-and-state output. -/
abbrev demPackChoice {Msg : Type} :
    (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) × (List Bool × List Bool) →
      ChoiceOut Msg :=
  fun ((_, (msgs, st)), (_, ctKem)) => (msgs, encProd encBits encBits (ctKem, st))

/-- Rearrange `(n, ((ctKem, st), ctDem))` into `(n, (st, (ctKem, ctDem)))` for the guess stage. -/
abbrev demGuessPrep : ℕ × List Bool → ℕ × List Bool :=
  fun p => (p.1, encProd encBits encBits
    (dropDelimited (undelimit p.2),
      encProd encBits encBits (undelimit (undelimit p.2), dropDelimited p.2)))

private theorem kemSelectKeyMsg_eq {Msg : Type}
    (p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) :
    kemSelectKeyMsg p =
      (p.1.1.1, undelimit (dropDelimited p.1.1.2), if p.2 then p.1.2.1.2 else p.1.2.1.1) := by
  rcases p with ⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩; rfl

private theorem kemPrepareGuess_eq {Msg : Type}
    (p : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) :
    kemPrepareGuess p = (p.1.1.1.1, encProd encBits encBits
      (p.1.1.2.2, encProd encBits encBits (dropDelimited (dropDelimited p.1.1.1.2), p.2))) := by
  rcases p with ⟨⟨⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩, _⟩, _⟩; rfl

private theorem kemKeepBit_eq {Msg : Type}
    (p : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) :
    kemKeepBit p = delimit (encBool p.1.2) := by
  rcases p with ⟨⟨_, _⟩, _⟩; rfl

private theorem demPrepAdv_eq (p : (ℕ × List Bool) × (List Bool × List Bool)) :
    demPrepAdv p = (p.1.1, p.2.1) := by
  rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private theorem demPrepEncaps_eq {Msg : Type}
    (p : ((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) :
    demPrepEncaps p = (p.1.1.1, p.1.2.1) := by
  rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl

private theorem demPackChoice_eq {Msg : Type}
    (p : (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) ×
      (List Bool × List Bool)) :
    demPackChoice p = (p.1.2.1, encProd encBits encBits (p.2.2, p.1.2.2)) := by
  rcases p with ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl

private theorem computableInPolyTime_kemUnwrapPk :
    ComputableInPolyTime kemUnwrapPk (encProd encUnary encBits) (encProd encUnary encBits) := by
  fun_prop

private theorem computableInPolyTime_kemSelectKeyMsg {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (kemSelectKeyMsg (Msg := Msg))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
      (encKeyedInput encMsg) := by
  have heq : (kemSelectKeyMsg (Msg := Msg)) = fun p =>
      (p.1.1.1, undelimit (dropDelimited p.1.1.2), if p.2 then p.1.2.1.2 else p.1.2.1.1) :=
    funext kemSelectKeyMsg_eq
  rw [heq]
  have h1 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.1.1.1)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encUnary := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool =>
        undelimit (dropDelimited p.1.1.2))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encBits := by
    fun_prop
  have hc : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.2)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) encBool := by
    fun_prop
  have hpair : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × Bool => p.1.2.1)
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
      (encProd encMsg encMsg) := by
    fun_prop
  have hmsg := ComputableInPolyTime.ite hc hpair.snd' hpair.fst'
  exact h1.prod (h2.prod hmsg)

private theorem computableInPolyTime_kemPrepareGuess {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (kemPrepareGuess (Msg := Msg))
      (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBits)
      (encProd encUnary encBits) := by
  rw [show (kemPrepareGuess (Msg := Msg)) = fun p => (p.1.1.1.1, encProd encBits encBits
      (p.1.1.2.2, encProd encBits encBits (dropDelimited (dropDelimited p.1.1.1.2), p.2)))
    from funext kemPrepareGuess_eq]
  fun_prop

private theorem computableInPolyTime_kemKeepBit {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (kemKeepBit (Msg := Msg))
      (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
        encBits)
      encBits := by
  rw [show (kemKeepBit (Msg := Msg)) = fun p => delimit (encBool p.1.2)
    from funext kemKeepBit_eq]
  fun_prop

private theorem computableInPolyTime_demPackChoice {Msg : Type} {encMsg : Msg ↪ List Bool} :
    ComputableInPolyTime (demPackChoice (Msg := Msg))
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encChoiceOut encMsg)) (encProd encBits encBits))
      (encChoiceOut encMsg) := by
  rw [show (demPackChoice (Msg := Msg)) = fun p =>
      (p.1.2.1, encProd encBits encBits (p.2.2, p.1.2.2))
    from funext demPackChoice_eq]
  fun_prop

private theorem computableInPolyTime_demGuessPrep :
    ComputableInPolyTime demGuessPrep (encProd encUnary encBits) (encProd encUnary encBits) := by
  fun_prop

private theorem exists_const_uniformBool :
    ∃ tBool : ℕ, ComputesInTimeOn encBool encBool (fun _ => tBool)
      (fun _ : Bool => ProbComp.uniform Bool) := by
  have hppt : Probability.IsPPT encBool (fun _ _ => ProbComp.uniform Bool) := by ppt
  obtain ⟨T, -, hT⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hppt
  obtain ⟨c, d, k, State, _, tm, htm⟩ := Internal.NormalForm.polyTime
    (by fun_prop : ComputableInPolyTime (fun _ : Bool => ((0 : ℕ), ([] : List Bool)))
      encBool (encProd encUnary encBits))
  refine ⟨2 * (c * 2 ^ d) + T 0 0 + 4, ?_⟩
  have hcomp := hT.preprocess ⟨k, State, inferInstance, tm, fun b => (htm b).computesInTimeAndSpace⟩
  exact hcomp.mono fun b => by
    have hb : (encBool b).length = 1 := by cases b <;> rfl
    simp only [hb, List.length_nil]
    exact le_rfl

/-- Input encoding for fixed-bit KEM reduction stages `((n, pk), choice)`. -/
abbrev encKemStageInput {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ((ℕ × List Bool) × ChoiceOut Msg) ↪ List Bool :=
  encProd (encProd encUnary encBits) (encChoiceOut encMsg)

/-- Input encoding for bit-dependent KEM reduction stages `((n, pk), choice, bit)`. -/
abbrev encKemStageBitInput {Msg : Type} (encMsg : Msg ↪ List Bool) :
    (((ℕ × List Bool) × ChoiceOut Msg) × Bool) ↪ List Bool :=
  encProd (encKemStageInput encMsg) encBool

/-- Input encoding for DEM reduction stages `((n, pk), (k, ctKem))`. -/
abbrev encDemStageInput :
    ((ℕ × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd encBits encBits)

/-- Uniform polynomial Turing-machine glue overhead `(c, d)` and certificates for all fixed
projections, framing operations, pairing combinators, and bit XOR used by KEM–DEM hybrid
IND-CPA reductions over message encoding `encMsg`. -/
structure HybridGlueBounds {Msg : Type} (encMsg : Msg ↪ List Bool) where
  /-- Common multiplicative polynomial coefficient for fixed glue operations. -/
  c : ℕ
  /-- Common polynomial degree for fixed glue operations. -/
  d : ℕ
  /-- Tape count of the concrete `delimit` transducer. -/
  kDel : ℕ
  /-- State type of the concrete `delimit` transducer. -/
  StateDel : Type
  [finDel : Finite StateDel]
  /-- Multi-tape TM realizing `delimit` in polynomial time. -/
  tmDel : MultiTapeTM kDel Bool StateDel
  delimit_spec : ∀ x : List Bool, tmDel.runFrom (tmDel.initCfg x) (c * (x.length + 1) ^ d) =
    wordsCfg x none (fun _ => []) (delimit x)
  kemUnwrapPk_spec : ComputableInTimeAndSpace kemUnwrapPk
    (encProd encUnary encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  kemSelectKeyMsg_spec : ComputableInTimeAndSpace (kemSelectKeyMsg (Msg := Msg))
    (encKemStageBitInput encMsg) (encKeyedInput encMsg)
    (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d)
    (fun p => c * ((encKemStageBitInput encMsg p).length + 1) ^ d)
  kemPrepareGuess_spec : ComputableInTimeAndSpace (kemPrepareGuess (Msg := Msg))
    (encProd (encKemStageBitInput encMsg) encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d)
    (fun p => c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d)
  /-- Tape count of the concrete `kemKeepBit` transducer. -/
  kBit : ℕ
  /-- State type of the concrete `kemKeepBit` transducer. -/
  StateBit : Type
  [finBit : Finite StateBit]
  /-- Multi-tape TM realizing `kemKeepBit` in polynomial time. -/
  tmBit : MultiTapeTM kBit Bool StateBit
  kemKeepBit_spec : ∀ p : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool,
    tmBit.runFrom (tmBit.initCfg (encProd (encKemStageBitInput encMsg) encBits p))
      (c * ((encProd (encKemStageBitInput encMsg) encBits p).length + 1) ^ d) =
      wordsCfg (encProd (encKemStageBitInput encMsg) encBits p) none (fun _ => [])
        (kemKeepBit p)
  kemExtractBit_spec : ComputableInTimeAndSpace (fun p : Bool × Bool => p.2 ^^ p.1)
    (encProd encBool encBool) encBool
    (fun p => c * ((encProd encBool encBool p).length + 1) ^ d)
    (fun p => c * ((encProd encBool encBool p).length + 1) ^ d)
  demPrepFst_spec : ComputableInTimeAndSpace (Prod.fst : ℕ × List Bool → ℕ)
    (encProd encUnary encBits) encUnary
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  demPrepAdv_spec : ComputableInTimeAndSpace demPrepAdv
    encDemStageInput (encProd encUnary encBits)
    (fun p => c * ((encDemStageInput p).length + 1) ^ d)
    (fun p => c * ((encDemStageInput p).length + 1) ^ d)
  demPrepEncaps_spec : ComputableInTimeAndSpace (demPrepEncaps (Msg := Msg))
    (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encUnary encBits)
    (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d)
    (fun p => c * ((encProd encDemStageInput (encChoiceOut encMsg) p).length + 1) ^ d)
  demPackChoicePure_spec : ComputesInTimeOn
    (encProd (encProd encDemStageInput (encChoiceOut encMsg)) (encProd encBits encBits))
    (encChoiceOut encMsg)
    (fun p => c * ((encProd (encProd encDemStageInput (encChoiceOut encMsg))
      (encProd encBits encBits) p).length + 1) ^ d)
    (fun p => pure (demPackChoice p))
  demGuessPrep_spec : ComputableInTimeAndSpace demGuessPrep
    (encProd encUnary encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
    (fun p => c * ((encProd encUnary encBits p).length + 1) ^ d)
  kemConstFalse_spec : ComputableInTimeAndSpace
    (fun _ : (ℕ × List Bool) × ChoiceOut Msg => false)
    (encKemStageInput encMsg) encBool
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
  kemSelectKeyMsgFixed_spec : ∀ bit : Bool, ComputableInTimeAndSpace
    (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, bit))
    (encKemStageInput encMsg) (encKeyedInput encMsg)
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
    (fun p => c * ((encKemStageInput encMsg p).length + 1) ^ d)
  kemPrepareGuessFixed_spec : ComputableInTimeAndSpace
    (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
      kemPrepareGuess ((p.1, true), p.2))
    (encProd (encKemStageInput encMsg) encBits) (encProd encUnary encBits)
    (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d)
    (fun p => c * ((encProd (encKemStageInput encMsg) encBits p).length + 1) ^ d)
  /-- Concrete time bound for sampling a uniform coin `ProbComp.uniform Bool`. -/
  tBool : ℕ
  uniformBool_spec :
    ComputesInTimeOn encBool encBool (fun _ => tBool) (fun _ : Bool => ProbComp.uniform Bool)

attribute [instance] HybridGlueBounds.finDel HybridGlueBounds.finBit

private theorem mem_le_foldl_max {x : ℕ} (init : ℕ) (xs : List ℕ) (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · have hmon : ∀ a b (l : List ℕ), a ≤ b → a ≤ l.foldl max b := by
        intro a b l hab
        induction l generalizing b with
        | nil => exact hab
        | cons z zs ihz => exact ihz (max b z) (hab.trans (le_max_left _ _))
      dsimp only [List.foldl]
      exact hmon _ _ ys (le_max_right _ _)
    · exact ih _ hy

private theorem exists_kem_glue_bounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ (c d k0 : ℕ) (S0 : Type) (_ : Finite S0) (tm0 : MultiTapeTM k0 Bool S0)
      (k1 : ℕ) (S1 : Type) (_ : Finite S1) (tm1 : MultiTapeTM k1 Bool S1)
      (k2 : ℕ) (S2 : Type) (_ : Finite S2) (tm2 : MultiTapeTM k2 Bool S2)
      (k3 : ℕ) (S3 : Type) (_ : Finite S3) (tm3 : MultiTapeTM k3 Bool S3)
      (kb : ℕ) (Sb : Type) (_ : Finite Sb) (tmb : MultiTapeTM kb Bool Sb)
      (k4 : ℕ) (S4 : Type) (_ : Finite S4) (tm4 : MultiTapeTM k4 Bool S4),
      (∀ x : List Bool, tm0.runFrom (tm0.initCfg x) (c * (x.length + 1) ^ d) =
        wordsCfg x none (fun _ => []) (delimit x)) ∧
      (∀ p, tm1.ComputesTidilyInTimeAndSpace (encProd encUnary encBits p)
        (encProd encUnary encBits (kemUnwrapPk p))
        (c * ((encProd encUnary encBits p).length + 1) ^ d)
        (c * ((encProd encUnary encBits p).length + 1) ^ d)) ∧
      (∀ p, tm2.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool p)
        (encKeyedInput encMsg (kemSelectKeyMsg p))
        (c * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool p).length + 1) ^ d)
        (c * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBool p).length + 1) ^ d)) ∧
      (∀ p, tm3.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
          encBits p)
        (encProd encUnary encBits (kemPrepareGuess p))
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool) encBits p).length + 1) ^ d)
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool) encBits p).length + 1) ^ d)) ∧
      (∀ p, tmb.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
          encBits p)
        (encBits (kemKeepBit p))
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool) encBits p).length + 1) ^ d)
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encChoiceOut encMsg)) encBool) encBits p).length + 1) ^ d)) ∧
      (∀ p : Bool × Bool, tm4.ComputesTidilyInTimeAndSpace (encProd encBool encBool p)
        (encBool (p.2 ^^ p.1))
        (c * ((encProd encBool encBool p).length + 1) ^ d)
        (c * ((encProd encBool encBool p).length + 1) ^ d)) := by
  obtain ⟨c0, d0, k0, S0, h0, tm0, htm0⟩ := exists_delimit_runFrom
  obtain ⟨c1, d1, k1, S1, h1, tm1, htm1⟩ :=
    Internal.NormalForm.polyTime computableInPolyTime_kemUnwrapPk
  obtain ⟨c2, d2, k2, S2, h2, tm2, htm2⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kemSelectKeyMsg (encMsg := encMsg))
  obtain ⟨c3, d3, k3, S3, h3, tm3, htm3⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kemPrepareGuess (encMsg := encMsg))
  obtain ⟨cb, db, kb, Sb, hb, tmb, htmb⟩ :=
    Internal.NormalForm.polyTime (computableInPolyTime_kemKeepBit (encMsg := encMsg))
  obtain ⟨c4, d4, k4, S4, h4, tm4, htm4⟩ := Internal.NormalForm.polyTime
    (by fun_prop : ComputableInPolyTime (fun p : Bool × Bool => p.2 ^^ p.1)
      (encProd encBool encBool) encBool)
  let cs := [c0, c1, c2, c3, cb, c4]
  let ds := [d0, d1, d2, d3, db, d4]
  let C := cs.foldl max 0
  let D := ds.foldl max 0
  have hpad0 : ∀ x : List Bool, c0 * (x.length + 1) ^ d0 ≤ C * (x.length + 1) ^ D := fun x =>
    Nat.mul_le_mul (mem_le_foldl_max 0 cs (by simp [cs]))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (mem_le_foldl_max 0 ds (by simp [ds])))
  refine ⟨C, D, k0, S0, h0, tm0, k1, S1, h1, tm1, k2, S2, h2, tm2, k3, S3, h3, tm3,
    kb, Sb, hb, tmb, k4, S4, h4, tm4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [tm0.runFrom_eq_of_halt (tm0.initCfg x) (hpad0 x) (by rw [htm0 x]; rfl), htm0 x]
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm1 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm2 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm3 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htmb a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm4 a)

private theorem exists_dem_glue_bounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ (c d k5 : ℕ) (S5 : Type) (_ : Finite S5) (tm5 : MultiTapeTM k5 Bool S5)
      (k6 : ℕ) (S6 : Type) (_ : Finite S6) (tm6 : MultiTapeTM k6 Bool S6)
      (k7 : ℕ) (S7 : Type) (_ : Finite S7) (tm7 : MultiTapeTM k7 Bool S7)
      (k8 : ℕ) (S8 : Type) (_ : Finite S8) (tm8 : MultiTapeTM k8 Bool S8)
      (k9 : ℕ) (S9 : Type) (_ : Finite S9) (tm9 : MultiTapeTM k9 Bool S9),
      (∀ p, tm5.ComputesTidilyInTimeAndSpace (encProd encUnary encBits p) (encUnary p.1)
        (c * ((encProd encUnary encBits p).length + 1) ^ d)
        (c * ((encProd encUnary encBits p).length + 1) ^ d)) ∧
      (∀ p, tm6.ComputesTidilyInTimeAndSpace
        (encProd (encProd encUnary encBits) (encProd encBits encBits) p)
        (encProd encUnary encBits (demPrepAdv p))
        (c * ((encProd (encProd encUnary encBits) (encProd encBits encBits) p).length + 1) ^ d)
        (c * ((encProd (encProd encUnary encBits) (encProd encBits encBits) p).length + 1) ^ d)) ∧
      (∀ p, tm7.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
          (encChoiceOut encMsg) p)
        (encProd encUnary encBits (demPrepEncaps p))
        (c * ((encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
          (encChoiceOut encMsg) p).length + 1) ^ d)
        (c * ((encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
          (encChoiceOut encMsg) p).length + 1) ^ d)) ∧
      (∀ p, tm8.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
          (encChoiceOut encMsg)) (encProd encBits encBits) p)
        (encChoiceOut encMsg (demPackChoice p))
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits) p).length +
          1) ^ d)
        (c * ((encProd (encProd (encProd (encProd encUnary encBits)
          (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits) p).length +
          1) ^ d)) ∧
      (∀ p, tm9.ComputesTidilyInTimeAndSpace (encProd encUnary encBits p)
        (encProd encUnary encBits (demGuessPrep p))
        (c * ((encProd encUnary encBits p).length + 1) ^ d)
        (c * ((encProd encUnary encBits p).length + 1) ^ d)) := by
  obtain ⟨c5, d5, k5, S5, h5, tm5, htm5⟩ := Internal.NormalForm.polyTime
    (ComputableInPolyTime.fst encUnary encBits)
  obtain ⟨c6, d6, k6, S6, h6, tm6, htm6⟩ := Internal.NormalForm.polyTime
    (by rw [show demPrepAdv = fun p => (p.1.1, p.2.1) from funext demPrepAdv_eq]; fun_prop :
      ComputableInPolyTime demPrepAdv
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) (encProd encUnary encBits))
  obtain ⟨c7, d7, k7, S7, h7, tm7, htm7⟩ := Internal.NormalForm.polyTime
    (by rw [show (demPrepEncaps (Msg := Msg)) = fun p => (p.1.1.1, p.1.2.1) from
          funext demPrepEncaps_eq]
        fun_prop :
      ComputableInPolyTime (demPrepEncaps (Msg := Msg))
        (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
          (encChoiceOut encMsg)) (encProd encUnary encBits))
  obtain ⟨c8, d8, k8, S8, h8, tm8, htm8⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_demPackChoice (encMsg := encMsg))
  obtain ⟨c9, d9, k9, S9, h9, tm9, htm9⟩ :=
    Internal.NormalForm.polyTime computableInPolyTime_demGuessPrep
  let cs := [c5, c6, c7, c8, c9]
  let ds := [d5, d6, d7, d8, d9]
  let C := cs.foldl max 0
  let D := ds.foldl max 0
  refine ⟨C, D, k5, S5, h5, tm5, k6, S6, h6, tm6, k7, S7, h7, tm7, k8, S8, h8, tm8,
    k9, S9, h9, tm9, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm5 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm6 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm7 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm8 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm9 a)

private theorem computableInPolyTime_kemSelectKeyMsgFixed {Msg : Type} {encMsg : Msg ↪ List Bool}
    (bit : Bool) :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ChoiceOut Msg => kemSelectKeyMsg (p, bit))
      (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) (encKeyedInput encMsg) := by
  have hc : ComputableInPolyTime (fun p : (ℕ × List Bool) × ChoiceOut Msg => (p, bit))
      (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool) := by
    cases bit <;> fun_prop
  exact (computableInPolyTime_kemSelectKeyMsg (encMsg := encMsg)).comp hc

private theorem exists_extra_kem_glue {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ∃ (c d k10 : ℕ) (S10 : Type) (_ : Finite S10) (tm10 : MultiTapeTM k10 Bool S10)
      (k11 : ℕ) (S11 : Type) (_ : Finite S11) (tm11 : MultiTapeTM k11 Bool S11)
      (k12 : ℕ) (S12 : Type) (_ : Finite S12) (tm12 : MultiTapeTM k12 Bool S12)
      (k13 : ℕ) (S13 : Type) (_ : Finite S13) (tm13 : MultiTapeTM k13 Bool S13),
      (∀ p, tm10.ComputesTidilyInTimeAndSpace
        (encProd (encProd encUnary encBits) (encChoiceOut encMsg) p) (encBool false)
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)) ∧
      (∀ p, tm11.ComputesTidilyInTimeAndSpace
        (encProd (encProd encUnary encBits) (encChoiceOut encMsg) p)
        (encKeyedInput encMsg (kemSelectKeyMsg (p, false)))
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)) ∧
      (∀ p, tm12.ComputesTidilyInTimeAndSpace
        (encProd (encProd encUnary encBits) (encChoiceOut encMsg) p)
        (encKeyedInput encMsg (kemSelectKeyMsg (p, true)))
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)
        (c * ((encProd (encProd encUnary encBits) (encChoiceOut encMsg) p).length + 1) ^ d)) ∧
      (∀ p, tm13.ComputesTidilyInTimeAndSpace
        (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBits p)
        (encProd encUnary encBits (kemPrepareGuess ((p.1, true), p.2)))
        (c * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBits p).length + 1) ^ d)
        (c * ((encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
          encBits p).length + 1) ^ d)) := by
  obtain ⟨ca, da, k10, S10, h10, tm10, htm10⟩ := Internal.NormalForm.polyTime (by fun_prop :
    ComputableInPolyTime (fun _ : (ℕ × List Bool) × ChoiceOut Msg => false)
      (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool)
  obtain ⟨cb, db, k11, S11, h11, tm11, htm11⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_kemSelectKeyMsgFixed (encMsg := encMsg) false)
  obtain ⟨cc, dc, k12, S12, h12, tm12, htm12⟩ := Internal.NormalForm.polyTime
    (computableInPolyTime_kemSelectKeyMsgFixed (encMsg := encMsg) true)
  obtain ⟨cd, dd, k13, S13, h13, tm13, htm13⟩ := Internal.NormalForm.polyTime (by fun_prop :
    ComputableInPolyTime (fun p : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
      kemPrepareGuess ((p.1, true), p.2))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBits)
      (encProd encUnary encBits))
  let cs := [ca, cb, cc, cd]; let ds := [da, db, dc, dd]
  let C := cs.foldl max 0; let D := ds.foldl max 0
  refine ⟨C, D, k10, S10, h10, tm10, k11, S11, h11, tm11, k12, S12, h12, tm12,
    k13, S13, h13, tm13, ?_, ?_, ?_, ?_⟩
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm10 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm11 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm12 a)
  · exact fun a => computesTidily_mono_pow (mem_le_foldl_max 0 cs (by simp [cs]))
      (mem_le_foldl_max 0 ds (by simp [ds])) (htm13 a)

/-- Constructive existence of `HybridGlueBounds encMsg` for every message encoding `encMsg`. -/
theorem nonempty_hybridGlueBounds {Msg : Type} (encMsg : Msg ↪ List Bool) :
    Nonempty (HybridGlueBounds encMsg) := by
  obtain ⟨ck, dk, k0, S0, h0, tm0, k1, S1, h1, tm1, k2, S2, h2, tm2, k3, S3, h3, tm3,
    kb, Sb, hb, tmb, k4, S4, h4, tm4, htm0, htm1, htm2, htm3, htmb, htm4⟩ :=
    exists_kem_glue_bounds encMsg
  obtain ⟨cd, dd, k5, S5, h5, tm5, k6, S6, h6, tm6, k7, S7, h7, tm7, k8, S8, h8, tm8,
    k9, S9, h9, tm9, htm5, htm6, htm7, htm8, htm9⟩ :=
    exists_dem_glue_bounds encMsg
  obtain ⟨cf, df, k10, S10, h10, tm10, k11, S11, h11, tm11, k12, S12, h12, tm12,
    k13, S13, h13, tm13, htm10, htm11, htm12, htm13⟩ := exists_extra_kem_glue encMsg
  let C := max (max ck cd) cf
  let D := max (max dk dd) df
  have hck : ck ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcd : cd ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcf : cf ≤ C := le_max_right _ _
  have hdk : dk ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdd : dd ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdf : df ≤ D := le_max_right _ _
  have hpad0 : ∀ x : List Bool, ck * (x.length + 1) ^ dk ≤ C * (x.length + 1) ^ D := fun x =>
    Nat.mul_le_mul hck (Nat.pow_le_pow_right (Nat.succ_pos _) hdk)
  have hdemPack : Turing.MultiTapeTM.ComputableInTimeAndSpace demPackChoice
      (encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encChoiceOut encMsg)) (encProd encBits encBits))
      (encChoiceOut encMsg)
      (fun p => C * ((encProd (encProd (encProd (encProd encUnary encBits)
        (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits) p).length +
        1) ^ D)
      (fun p => C * ((encProd (encProd (encProd (encProd encUnary encBits)
        (encProd encBits encBits)) (encChoiceOut encMsg)) (encProd encBits encBits) p).length +
        1) ^ D) :=
    ⟨k8, S8, h8, tm8, fun a => (computesTidily_mono_pow hcd hdd (htm8 a)).computesInTimeAndSpace⟩
  exact ⟨{
    c := C, d := D, kDel := k0, StateDel := S0, tmDel := tm0
    delimit_spec := fun x => by
      rw [tm0.runFrom_eq_of_halt (tm0.initCfg x) (hpad0 x) (by rw [htm0 x]; rfl), htm0 x]
    kemUnwrapPk_spec := ⟨k1, S1, h1, tm1, fun a =>
      (computesTidily_mono_pow hck hdk (htm1 a)).computesInTimeAndSpace⟩
    kemSelectKeyMsg_spec := ⟨k2, S2, h2, tm2, fun a =>
      (computesTidily_mono_pow hck hdk (htm2 a)).computesInTimeAndSpace⟩
    kemPrepareGuess_spec := ⟨k3, S3, h3, tm3, fun a =>
      (computesTidily_mono_pow hck hdk (htm3 a)).computesInTimeAndSpace⟩
    kBit := kb, StateBit := Sb, tmBit := tmb
    kemKeepBit_spec := fun p =>
      (computesTidily_mono_pow hck hdk (htmb p)).runFrom_initCfg_eq
    kemExtractBit_spec := ⟨k4, S4, h4, tm4, fun a =>
      (computesTidily_mono_pow hck hdk (htm4 a)).computesInTimeAndSpace⟩
    demPrepFst_spec := ⟨k5, S5, h5, tm5, fun a =>
      (computesTidily_mono_pow hcd hdd (htm5 a)).computesInTimeAndSpace⟩
    demPrepAdv_spec := ⟨k6, S6, h6, tm6, fun a =>
      (computesTidily_mono_pow hcd hdd (htm6 a)).computesInTimeAndSpace⟩
    demPrepEncaps_spec := ⟨k7, S7, h7, tm7, fun a =>
      (computesTidily_mono_pow hcd hdd (htm7 a)).computesInTimeAndSpace⟩
    demPackChoicePure_spec := hdemPack.computesInTimeOn
    demGuessPrep_spec := ⟨k9, S9, h9, tm9, fun a =>
      (computesTidily_mono_pow hcd hdd (htm9 a)).computesInTimeAndSpace⟩
    kemConstFalse_spec := ⟨k10, S10, h10, tm10, fun a =>
      (computesTidily_mono_pow hcf hdf (htm10 a)).computesInTimeAndSpace⟩
    kemSelectKeyMsgFixed_spec := fun bit => match bit with
      | false => ⟨k11, S11, h11, tm11, fun a =>
        (computesTidily_mono_pow hcf hdf (htm11 a)).computesInTimeAndSpace⟩
      | true => ⟨k12, S12, h12, tm12, fun a =>
        (computesTidily_mono_pow hcf hdf (htm12 a)).computesInTimeAndSpace⟩
    kemPrepareGuessFixed_spec := ⟨k13, S13, h13, tm13, fun a =>
      (computesTidily_mono_pow hcf hdf (htm13 a)).computesInTimeAndSpace⟩
    tBool := Classical.choose exists_const_uniformBool
    uniformBool_spec := Classical.choose_spec exists_const_uniformBool
  }⟩

/-! ### Concrete scheme resource specification and reduction runtimes for IND-CPA -/

/-- Concrete `(t, ε)` resource specification for a KEM–DEM hybrid encryption scheme
`(keyGen, encaps, encryptSym)` relative to message encoding `encMsg`. It packages uniform
`ComputesInTimeOn` witnesses for `keyGen`, `encaps`, and `encryptSym` together with
`HybridGlueBounds encMsg` and exposes explicit concrete KEM/DEM reduction bounds `kemTime` and
`demTime` from `(t₁, t₂)` and scheme resource bounds. -/
structure HybridWithin {Msg : Type} (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) where
  /-- Fixed polynomial-time glue witnesses shared across the KEM and DEM reductions. -/
  glue : HybridGlueBounds encMsg
  /-- Concrete running-time bound for `keyGen n`. -/
  tKg : ℕ → ℕ
  keyGen_time : ComputesInTimeOn encUnary (encProd encBits encBits) tKg keyGen
  /-- Concrete running-time bound `tEncaps n pk.length` for `encaps n pk`. -/
  tEncaps : ℕ → ℕ → ℕ
  encaps_time : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
    (fun p => tEncaps p.1 p.2.length) (fun p => encaps p.1 p.2)
  /-- Concrete running-time bound `tEnc n k.length (encMsg m).length` for `encryptSym n k m`. -/
  tEnc : ℕ → ℕ → ℕ → ℕ
  encryptSym_time : ComputesInTimeOn (encKeyedInput encMsg) encBits
    (fun (n, (k, m)) => tEnc n k.length (encMsg m).length)
    (fun (n, (k, m)) => encryptSym n k m)

private theorem length_encUnary (n : ℕ) : (encUnary n).length = n :=
  List.length_replicate

private theorem length_encProd_bits (a b : List Bool) :
    (encProd encBits encBits (a, b)).length = 2 * a.length + 1 + b.length := by
  change (delimit (encBits a) ++ encBits b).length = 2 * a.length + 1 + b.length
  rw [List.length_append, Encoding.length_delimit]
  rfl

private theorem length_encChoiceOut_components {Msg : Type} {encMsg : Msg ↪ List Bool}
    (c : ChoiceOut Msg) :
    (encMsg c.1.1).length ≤ (encChoiceOut encMsg c).length ∧
      (encMsg c.1.2).length ≤ (encChoiceOut encMsg c).length ∧
      c.2.length ≤ (encChoiceOut encMsg c).length := by
  rcases c with ⟨⟨m₀, m₁⟩, s⟩
  have h0 : (encChoiceOut encMsg ((m₀, m₁), s)).length =
      2 * (2 * (encMsg m₀).length + 1 + (encMsg m₁).length) + 1 + s.length := by
    change (delimit (delimit (encMsg m₀) ++ encMsg m₁) ++ s).length = _
    rw [List.length_append, Encoding.length_delimit, List.length_append, Encoding.length_delimit]
  dsimp only
  omega

private theorem length_demGuessPrep_snd_le (n : ℕ) (p : List Bool) :
    (demGuessPrep (n, p)).2.length ≤ p.length + 2 := by
  have h1 := length_undelimit_add_dropDelimited_le p
  have h2 := length_undelimit_add_dropDelimited_le (undelimit p)
  dsimp only [demGuessPrep]
  rw [length_encProd_bits, length_encProd_bits]
  omega

/-- Two-variable prefix maximum of `f : ℕ → ℕ → ℕ`, monotone in both coordinates while
preserving rectangular upper bounds `∀ a ≤ A, ∀ b ≤ B, f a b ≤ t`. -/
def natMaxPrefix2 (f : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  natMaxPrefix (fun i => natMaxPrefix (f i) b) a

theorem natMaxPrefix_mono_fn {f g : ℕ → ℕ} (h : ∀ m, f m ≤ g m) (k : ℕ) :
    natMaxPrefix f k ≤ natMaxPrefix g k := by
  induction k with
  | zero => exact h 0
  | succ k ih => exact max_le (ih.trans (le_max_left _ _)) ((h (k + 1)).trans (le_max_right _ _))

theorem le_natMaxPrefix2 (f : ℕ → ℕ → ℕ) (a b : ℕ) : f a b ≤ natMaxPrefix2 f a b :=
  (le_natMaxPrefix (f a) b).trans (le_natMaxPrefix (fun i => natMaxPrefix (f i) b) a)

theorem natMaxPrefix2_mono {f : ℕ → ℕ → ℕ} {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    natMaxPrefix2 f a₁ b₁ ≤ natMaxPrefix2 f a₂ b₂ :=
  (natMaxPrefix_mono ha).trans (natMaxPrefix_mono_fn (fun _ => natMaxPrefix_mono hb) a₂)

theorem natMaxPrefix2_le_of_forall {f : ℕ → ℕ → ℕ} {A B t : ℕ}
    (h : ∀ a ≤ A, ∀ b ≤ B, f a b ≤ t) {a b : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    natMaxPrefix2 f a b ≤ t :=
  natMaxPrefix_le_of_forall (fun i hi => natMaxPrefix_le_of_forall (fun j hj => h i hi j hj) hb) ha

/-- Monotone polynomial step-cost envelope for `hybridToKEMHiddenBitDistinguisher` given glue
constants `(c, d)`, coin-flip time `tBool`, security parameter `n`, input bit-length `mx`, and
upper bounds `(tChoose, tEnc, tGuess)` for the three adversary/scheme calls. -/
def kemHiddenBitTimeFormula (c d tBool n mx tChoose tEnc tGuess : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tChoose
  let l₂ := 2 * l₁ + 2
  let l₃ := 2 * l₂ + 1 + tEnc
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tChoose + 4
  let τ₂ := 2 * (c * (l₁ + 1) ^ d) + tBool + 4
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tEnc + 4
  let τ₄ := 2 * (c * (l₃ + 1) ^ d + (2 * (c * (l₃ + 1) ^ d) + tGuess + 4)) + c * 5 ^ d + 4
  let τ₃₄ := 2 * (c * (l₂ + 1) ^ d + τ₃) + τ₄ + 4
  let τ₂₃₄ := 2 * (c * (l₁ + 1) ^ d + τ₂) + τ₃₄ + 4
  2 * (c * (l₀ + 1) ^ d + τ₁) + τ₂₃₄ + 4

private theorem kemHiddenBitTimeFormula_mono {c d tBool n : ℕ}
    {mx₁ mx₂ tc₁ tc₂ te₁ te₂ tg₁ tg₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) (htg : tg₁ ≤ tg₂) :
    kemHiddenBitTimeFormula c d tBool n mx₁ tc₁ te₁ tg₁ ≤
      kemHiddenBitTimeFormula c d tBool n mx₂ tc₂ te₂ tg₂ := by
  dsimp only [kemHiddenBitTimeFormula]
  gcongr

private theorem kemStage1_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg) {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    ComputesInTimeOn (encProd encUnary encBits) (encChoiceOut encMsg)
      (fun a => 2 * (gb.c * ((2 * a.1 + 1 + a.2.length) + 1) ^ gb.d) +
        natMaxPrefix (T₁ a.1) a.2.length + 4)
      (fun a => adversary.choose a.1 (undelimit a.2)) := by
  have hT₁m : ComputesInTime (encChoiceOut encMsg) (fun n m => natMaxPrefix (T₁ n) m)
      adversary.choose :=
    hT₁.mono fun n m => le_natMaxPrefix (T₁ n) m
  have hpre := hT₁m.preprocess gb.kemUnwrapPk_spec
  refine hpre.mono fun a => ?_
  have hl : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  have hu : (undelimit a.2).length ≤ a.2.length := by
    have := length_undelimit_add_dropDelimited_le a.2
    omega
  rw [hl]
  have hm := natMaxPrefix_mono (f := T₁ a.1) hu
  dsimp only [kemUnwrapPk]
  omega

private theorem kemStage4_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    (gb : HybridGlueBounds encMsg) {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₃ := encProd (encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg))
      encBool) encBits
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₃ encBool
      (fun a =>
        let l₃ := (encP₃ a).length
        let tg := T₂M (kemPrepareGuess a).1 (kemPrepareGuess a).2.length
        2 * (gb.c * (l₃ + 1) ^ gb.d + (2 * (gb.c * (l₃ + 1) ^ gb.d) + tg + 4)) +
          gb.c * 5 ^ gb.d + 4)
      (fun a => do
        let g ← adversary.guess a.1.1.1.1 a.1.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.1.2), a.2))
        pure (g ^^ a.1.2)) := by
  intro encP₃ T₂M
  have hT₂M : ComputesInTime encBool (fun n m => T₂M n m) (guessPair adversary) :=
    hT₂.mono fun n m => le_natMaxPrefix (T₂ n) m
  have hGuessRaw := hT₂M.preprocess gb.kemPrepareGuess_spec
  have hPair := computesInTimeOn_pair hGuessRaw
    ⟨gb.kBit, gb.StateBit, inferInstance, gb.tmBit, gb.kemKeepBit_spec⟩
  have hPost := hPair.map gb.kemExtractBit_spec (fun _ p _ => by
    have hlen : (encProd encBool encBool p).length = 4 := by
      rcases p with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> rfl
    rw [hlen]) (tf' := fun _ => gb.c * 5 ^ gb.d)
  have heq : (fun (a : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) × List Bool) =>
      (fun p : Bool × Bool => p.2 ^^ p.1) <$> (fun b => (a.1.2, b)) <$>
      guessPair adversary (kemPrepareGuess a).1 (kemPrepareGuess a).2) =
      (fun a => do
        let g ← adversary.guess a.1.1.1.1 a.1.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited a.1.1.1.2), a.2))
        pure (g ^^ a.1.2)) := by
    funext a
    rw [kemPrepareGuess_eq]
    simp [bind_pure_comp, guessPair]
  rw [← heq]
  exact hPost.mono fun _ => le_rfl

private theorem kemEnc_support_length_le {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (p₂ : ((ℕ × List Bool) × ChoiceOut Msg) × Bool) {c₂ : List Bool}
    (hc₂ : c₂ ∈ (ProbComp.eval (encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
      (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1))).support) :
    c₂.length ≤ natMaxPrefix2 (hw.tEnc p₂.1.1.1) (p₂.1.1.2.length / 2)
      (encChoiceOut encMsg p₂.1.2).length := by
  have hlen := Probability.ComputesInTimeOn.length_le hw.encryptSym_time
    (a := (p₂.1.1.1, undelimit (dropDelimited p₂.1.1.2),
      if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)) hc₂
  have hk : (undelimit (dropDelimited p₂.1.1.2)).length ≤ p₂.1.1.2.length / 2 := by
    have h1 := length_undelimit_add_dropDelimited_le p₂.1.1.2
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p₂.1.1.2)
    omega
  have hm : (encMsg (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)).length ≤
      (encChoiceOut encMsg p₂.1.2).length := by
    have hc := length_encChoiceOut_components (encMsg := encMsg) p₂.1.2
    cases p₂.2 <;> [exact hc.1; exact hc.2.1]
  exact hlen.trans ((le_natMaxPrefix2 (hw.tEnc p₂.1.1.1) _ _).trans (natMaxPrefix2_mono hk hm))

private theorem kemStage34_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₂ := encProd (encProd (encProd encUnary encBits) (encChoiceOut encMsg)) encBool
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₂ encBool
      (fun p₂ =>
        let a := p₂.1.1; let mc := (encChoiceOut encMsg p₂.1.2).length; let l₂ := (encP₂ p₂).length
        let te := TEncM a.1 (a.2.length / 2) mc; let l₃ := 2 * l₂ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
        let τ₄ := 2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d +
          (2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d) + tg + 4)) + hw.glue.c * 5 ^ hw.glue.d + 4
        2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + τ₄ + 4)
      (fun p₂ => do
        let c₂ ← encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
          (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)
        let g ← adversary.guess p₂.1.1.1 p₂.1.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₂.1.1.2), c₂))
        pure (g ^^ p₂.2)) := by
  intro encP₂ TEncM T₂M
  have hEncM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => TEncM n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hw.encryptSym_time.mono fun ⟨n, k, m⟩ => le_natMaxPrefix2 (hw.tEnc n) _ _
  have hEncPrep : ComputesInTimeOn encP₂ encBits
      (fun p₂ => 2 * (hw.glue.c * ((encP₂ p₂).length + 1) ^ hw.glue.d) +
        TEncM p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2)).length
          (encMsg (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)).length + 4)
      (fun p₂ => encryptSym p₂.1.1.1 (undelimit (dropDelimited p₂.1.1.2))
        (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)) := by
    convert hEncM.preprocess hw.glue.kemSelectKeyMsg_spec using 2
  let second : (((ℕ × List Bool) × ChoiceOut Msg) × Bool) → List Bool → ProbComp Bool :=
    fun p₂ c₂ => do
      let g ← adversary.guess p₂.1.1.1 p₂.1.2.2
        (encProd encBits encBits (dropDelimited (dropDelimited p₂.1.1.2), c₂))
      pure (g ^^ p₂.2)
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    hEncPrep (second := second)
    (kemStage4_computesInTimeOn hw.glue hT₂)
    (t₂' := fun p₂ =>
      let a := p₂.1.1; let mc := (encChoiceOut encMsg p₂.1.2).length
      let l₃ := 2 * (encP₂ p₂).length + 1 + TEncM a.1 (a.2.length / 2) mc
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + TEncM a.1 (a.2.length / 2) mc) + 2)
      2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d +
        (2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d) + tg + 4)) + hw.glue.c * 5 ^ hw.glue.d + 4)
    (fun p₂ c₂ hc₂ => by
      have hc₂le := kemEnc_support_length_le hw p₂ hc₂
      have hc₁le : (dropDelimited (dropDelimited p₂.1.1.2)).length ≤ p₂.1.1.2.length := by
        have h1 := length_undelimit_add_dropDelimited_le p₂.1.1.2
        have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p₂.1.1.2); omega
      have hsle : p₂.1.2.2.length ≤ (encChoiceOut encMsg p₂.1.2).length :=
        (length_encChoiceOut_components (encMsg := encMsg) p₂.1.2).2.2
      have hl₃ : (encProd encP₂ encBits (p₂, c₂)).length ≤
          2 * (encP₂ p₂).length + 1 +
            TEncM p₂.1.1.1 (p₂.1.1.2.length / 2) (encChoiceOut encMsg p₂.1.2).length := by
        change (delimit (encP₂ p₂) ++ c₂).length ≤ _
        rw [List.length_append, Encoding.length_delimit]
        dsimp only [TEncM] at hc₂le ⊢; omega
      have hprep : (kemPrepareGuess (p₂, c₂)).2.length ≤
          2 * (encChoiceOut encMsg p₂.1.2).length + (2 * p₂.1.1.2.length +
            TEncM p₂.1.1.1 (p₂.1.1.2.length / 2) (encChoiceOut encMsg p₂.1.2).length) + 2 := by
        rw [kemPrepareGuess_eq]
        dsimp only [TEncM] at hc₂le ⊢
        rw [length_encProd_bits, length_encProd_bits]; omega
      have hT₂le := natMaxPrefix_mono (f := T₂ p₂.1.1.1) hprep
      rw [kemPrepareGuess_eq] at hT₂le ⊢
      dsimp only [T₂M] at hT₂le ⊢; gcongr)
  refine hBind.mono fun p₂ => ?_
  have hk : (undelimit (dropDelimited p₂.1.1.2)).length ≤ p₂.1.1.2.length / 2 := by
    have h1 := length_undelimit_add_dropDelimited_le p₂.1.1.2
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p₂.1.1.2); omega
  have hm : (encMsg (if p₂.2 then p₂.1.2.1.2 else p₂.1.2.1.1)).length ≤
      (encChoiceOut encMsg p₂.1.2).length := by
    have hc := length_encChoiceOut_components (encMsg := encMsg) p₂.1.2
    cases p₂.2 <;> [exact hc.1; exact hc.2.1]
  have hte := natMaxPrefix2_mono (f := hw.tEnc p₂.1.1.1) hk hm
  dsimp only [TEncM]; gcongr

private theorem kemStage234_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    let encP₁ := encProd (encProd encUnary encBits) (encChoiceOut encMsg)
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₁ encBool
      (fun p₁ =>
        let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length
        let l₁ := (encP₁ p₁).length; let l₂ := 2 * l₁ + 2
        let te := TEncM a.1 (a.2.length / 2) mc
        let l₃ := 2 * l₂ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + hw.glue.tBool + 4
        let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
        let τ₄ := 2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d +
          (2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d) + tg + 4)) + hw.glue.c * 5 ^ hw.glue.d + 4
        let τ₃₄ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + τ₄ + 4
        2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃₄ + 4)
      (fun p₁ => do
        let b' ← ProbComp.uniform Bool
        let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
          (if b' then p₁.2.1.2 else p₁.2.1.1)
        let g ← adversary.guess p₁.1.1 p₁.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))
        pure (g ^^ b')) := by
  intro encP₁ TEncM T₂M
  have hBool := hw.glue.uniformBool_spec.preprocess hw.glue.kemConstFalse_spec
  let encP₂ := encProd encP₁ encBool
  let second : ((ℕ × List Bool) × ChoiceOut Msg) → Bool → ProbComp Bool := fun p₁ b' => do
    let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
      (if b' then p₁.2.1.2 else p₁.2.1.1)
    let g ← adversary.guess p₁.1.1 p₁.2.2
      (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))
    pure (g ^^ b')
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec hBool (second := second)
    (kemStage34_computesInTimeOn hw hT₂)
    (t₂' := fun p₁ =>
      let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length
      let l₂ := 2 * (encP₁ p₁).length + 2
      let te := TEncM a.1 (a.2.length / 2) mc
      let l₃ := 2 * l₂ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
      let τ₄ := 2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d +
        (2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d) + tg + 4)) + hw.glue.c * 5 ^ hw.glue.d + 4
      2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + τ₄ + 4)
    (fun p₁ b' _ => by
      have hl₂ : (encP₂ (p₁, b')).length = 2 * (encP₁ p₁).length + 2 := by
        change (delimit (encP₁ p₁) ++ encBool b').length = _
        have hb : (encBool b').length = 1 := by cases b' <;> rfl
        rw [List.length_append, Encoding.length_delimit, hb]
      rw [hl₂])
  exact hBind.mono fun _ => le_rfl

private theorem computesInTime_hybridToKEMHiddenBitDistinguisher {Msg : Type}
    {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) :
    ComputesInTime encBool (fun n mx => kemHiddenBitTimeFormula hw.glue.c hw.glue.d hw.glue.tBool
      n mx (natMaxPrefix (T₁ n) mx) (natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx))
      (natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) mx + (2 * mx +
        natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx)) + 2)))
      (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
  let T₂M := fun n m => natMaxPrefix (T₂ n) m
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    (kemStage1_computesInTimeOn hw.glue hT₁)
    (second := fun (a : ℕ × List Bool) (choice : ChoiceOut Msg) => do
      let b' ← ProbComp.uniform Bool
      let c₂ ← encryptSym a.1 (undelimit (dropDelimited a.2))
        (if b' then choice.1.2 else choice.1.1)
      let g ← adversary.guess a.1 choice.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.2), c₂))
      pure (g ^^ b'))
    (kemStage234_computesInTimeOn hw hT₂)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let mc := T₁M a.1 a.2.length
      let l₁ := 2 * l₀ + 1 + mc; let l₂ := 2 * l₁ + 2
      let te := TEncM a.1 (a.2.length / 2) mc; let l₃ := 2 * l₂ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + hw.glue.tBool + 4
      let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
      let τ₄ := 2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d +
        (2 * (hw.glue.c * (l₃ + 1) ^ hw.glue.d) + tg + 4)) + hw.glue.c * 5 ^ hw.glue.d + 4
      let τ₃₄ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + τ₄ + 4
      2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃₄ + 4)
    (fun a choice hc => by
      have hlen := Probability.ComputesInTimeOn.length_le hT₁ (a := (a.1, undelimit a.2)) hc
      have hu : (undelimit a.2).length ≤ a.2.length := by
        have := length_undelimit_add_dropDelimited_le a.2; omega
      have hmc : (encChoiceOut encMsg choice).length ≤ T₁M a.1 a.2.length :=
        hlen.trans ((le_natMaxPrefix (T₁ a.1) _).trans (natMaxPrefix_mono hu))
      have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hl₁ : (encProd (encProd encUnary encBits) (encChoiceOut encMsg) (a, choice)).length ≤
          2 * (2 * a.1 + 1 + a.2.length) + 1 + T₁M a.1 a.2.length := by
        change (delimit (encProd encUnary encBits a) ++ encChoiceOut encMsg choice).length ≤ _
        rw [List.length_append, Encoding.length_delimit, hl₀]; omega
      have hte := natMaxPrefix2_mono (f := hw.tEnc a.1) (le_rfl : a.2.length / 2 ≤ _) hmc
      have htg : T₂M a.1 (2 * (encChoiceOut encMsg choice).length + (2 * a.2.length +
          TEncM a.1 (a.2.length / 2) (encChoiceOut encMsg choice).length) + 2) ≤
          T₂M a.1 (2 * T₁M a.1 a.2.length + (2 * a.2.length +
            TEncM a.1 (a.2.length / 2) (T₁M a.1 a.2.length)) + 2) := by
        dsimp only [TEncM] at hte ⊢
        exact natMaxPrefix_mono (by omega)
      dsimp only [TEncM, T₂M] at htg ⊢
      gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [kemHiddenBitTimeFormula]; rw [hl₀]

/-- Concrete KEM hidden-bit reduction runtime: if `adversary` satisfies `AdversaryWithinTimeUpTo`
with input-length bound `advPkLen n ≥ kemInLen n` and ciphertext bound
`advCtLen n t₁ ≥ 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁`, then
`hybridToKEMHiddenBitDistinguisher encryptSym adversary` satisfies `Game.WithinTimeUpTo` up to
`kemInLen n` within `kemHiddenBitTimeFormula hw.glue.c hw.glue.d hw.glue.tBool n (kemInLen n) t₁
(natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁) t₂`. -/
theorem withinTimeUpTo_hybridToKEMHiddenBitDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hpk : kemInLen n ≤ advPkLen n)
    (hct : 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁) :
    Game.WithinTimeUpTo encBool kemInLen n
      (kemHiddenBitTimeFormula hw.glue.c hw.glue.d hw.glue.tBool n (kemInLen n) t₁
        (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁) t₂)
      (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  refine ⟨_, fun m hm => ?_, computesInTime_hybridToKEMHiddenBitDistinguisher hw hT₁ hT₂⟩
  have hm₁ : natMaxPrefix (T₁ n) m ≤ t₁ := natMaxPrefix_le_of_forall hT₁le (hm.trans hpk)
  have hte : natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m) ≤
      natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ :=
    natMaxPrefix2_mono (Nat.div_le_div_right hm) hm₁
  have hm₂ : natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) m + (2 * m +
      natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m)) + 2) ≤ t₂ := by
    dsimp only at hT₂le
    exact natMaxPrefix_le_of_forall hT₂le (by omega)
  exact kemHiddenBitTimeFormula_mono hm hm₁ hte hm₂

/-- Monotone polynomial step-cost envelope for `hybridToKEMDistinguisher` given glue constants
`(c, d)`, security parameter `n`, input bit-length `mx`, and upper bounds `(tChoose, tEnc, tGuess)`
for the three adversary/scheme calls. -/
def kemDistTimeFormula (c d n mx tChoose tEnc tGuess : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tChoose
  let l₂ := 2 * l₁ + 1 + tEnc
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tChoose + 4
  let τ₂ := 2 * (c * (l₁ + 1) ^ d) + tEnc + 4
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tGuess + 4
  let τ₂₃ := 2 * (c * (l₁ + 1) ^ d + τ₂) + τ₃ + 4
  2 * (c * (l₀ + 1) ^ d + τ₁) + τ₂₃ + 4

private theorem kemDistTimeFormula_mono {c d n mx₁ mx₂ tc₁ tc₂ te₁ te₂ tg₁ tg₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) (htg : tg₁ ≤ tg₂) :
    kemDistTimeFormula c d n mx₁ tc₁ te₁ tg₁ ≤ kemDistTimeFormula c d n mx₂ tc₂ te₂ tg₂ := by
  dsimp only [kemDistTimeFormula]
  gcongr

private theorem kemDistStage23_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₂ : ℕ → ℕ → ℕ}
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) (bit : Bool) :
    let encP₁ := encProd (encProd encUnary encBits) (encChoiceOut encMsg)
    let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
    let T₂M := fun n m => natMaxPrefix (T₂ n) m
    ComputesInTimeOn encP₁ encBool
      (fun p₁ =>
        let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length; let l₁ := (encP₁ p₁).length
        let te := TEncM a.1 (a.2.length / 2) mc; let l₂ := 2 * l₁ + 1 + te
        let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
        let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + te + 4
        let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + tg + 4
        2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃ + 4)
      (fun p₁ => do
        let c₂ ← encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
          (if bit then p₁.2.1.2 else p₁.2.1.1)
        adversary.guess p₁.1.1 p₁.2.2
          (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))) := by
  intro encP₁ TEncM T₂M
  have hEncM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => TEncM n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hw.encryptSym_time.mono fun ⟨n, k, m⟩ => le_natMaxPrefix2 (hw.tEnc n) _ _
  have hT₂M : ComputesInTime encBool (fun n m => T₂M n m) (guessPair adversary) :=
    hT₂.mono fun n m => le_natMaxPrefix (T₂ n) m
  have hS3raw := hT₂M.preprocess hw.glue.kemPrepareGuessFixed_spec
  let second : (ℕ × List Bool) × ChoiceOut Msg → List Bool → ProbComp Bool := fun p₁ c₂ =>
    adversary.guess p₁.1.1 p₁.2.2
      (encProd encBits encBits (dropDelimited (dropDelimited p₁.1.2), c₂))
  have hS3eq : (fun a : ((ℕ × List Bool) × ChoiceOut Msg) × List Bool =>
      guessPair adversary (kemPrepareGuess ((a.1, true), a.2)).1
        (kemPrepareGuess ((a.1, true), a.2)).2) = (fun a => second a.1 a.2) := by
    funext a
    rw [kemPrepareGuess_eq]
    dsimp only [second, guessPair]
    change adversary.guess _ (undelimit (delimit _ ++ _))
      (dropDelimited (delimit _ ++ _)) = _
    rw [Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append]
    rfl
  have hS3 : ComputesInTimeOn (encProd encP₁ encBits) encBool
      (fun a => 2 * (hw.glue.c * ((encProd encP₁ encBits a).length + 1) ^ hw.glue.d) +
        T₂M (kemPrepareGuess ((a.1, true), a.2)).1 (kemPrepareGuess ((a.1, true), a.2)).2.length +
        4)
      (fun a => second a.1 a.2) := by
    rw [← hS3eq]
    exact hS3raw
  have hEncPrep : ComputesInTimeOn encP₁ encBits
      (fun p₁ => 2 * (hw.glue.c * ((encP₁ p₁).length + 1) ^ hw.glue.d) +
        TEncM p₁.1.1 (undelimit (dropDelimited p₁.1.2)).length
          (encMsg (if bit then p₁.2.1.2 else p₁.2.1.1)).length + 4)
      (fun p₁ => encryptSym p₁.1.1 (undelimit (dropDelimited p₁.1.2))
        (if bit then p₁.2.1.2 else p₁.2.1.1)) := by
    convert hEncM.preprocess (hw.glue.kemSelectKeyMsgFixed_spec bit) using 2
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    hEncPrep (second := second) hS3
    (t₂' := fun p₁ =>
      let a := p₁.1; let mc := (encChoiceOut encMsg p₁.2).length; let l₁ := (encP₁ p₁).length
      let te := TEncM a.1 (a.2.length / 2) mc; let l₂ := 2 * l₁ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + tg + 4)
    (fun p₁ c₂ hc₂ => by
      have hc₂le := kemEnc_support_length_le hw (p₁, bit) hc₂
      have hc₁le : (dropDelimited (dropDelimited p₁.1.2)).length ≤ p₁.1.2.length := by
        have h1 := length_undelimit_add_dropDelimited_le p₁.1.2
        have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p₁.1.2); omega
      have hsle : p₁.2.2.length ≤ (encChoiceOut encMsg p₁.2).length :=
        (length_encChoiceOut_components (encMsg := encMsg) p₁.2).2.2
      have hl₂ : (encProd encP₁ encBits (p₁, c₂)).length ≤
          2 * (encP₁ p₁).length + 1 + TEncM p₁.1.1 (p₁.1.2.length / 2)
            (encChoiceOut encMsg p₁.2).length := by
        change (delimit (encP₁ p₁) ++ c₂).length ≤ _
        rw [List.length_append, Encoding.length_delimit]; dsimp only [TEncM] at hc₂le ⊢; omega
      have hprep : (kemPrepareGuess ((p₁, true), c₂)).2.length ≤
          2 * (encChoiceOut encMsg p₁.2).length + (2 * p₁.1.2.length +
            TEncM p₁.1.1 (p₁.1.2.length / 2) (encChoiceOut encMsg p₁.2).length) + 2 := by
        rw [kemPrepareGuess_eq]
        dsimp only [TEncM] at hc₂le ⊢
        rw [length_encProd_bits, length_encProd_bits]; omega
      have hT₂le := natMaxPrefix_mono (f := T₂ p₁.1.1) hprep
      rw [kemPrepareGuess_eq] at hT₂le ⊢
      dsimp only [T₂M] at hT₂le ⊢; gcongr)
  refine hBind.mono fun p₁ => ?_
  have hk : (undelimit (dropDelimited p₁.1.2)).length ≤ p₁.1.2.length / 2 := by
    have h1 := length_undelimit_add_dropDelimited_le p₁.1.2
    have h2 := length_undelimit_add_dropDelimited_le (dropDelimited p₁.1.2); omega
  have hm : (encMsg (if bit then p₁.2.1.2 else p₁.2.1.1)).length ≤
      (encChoiceOut encMsg p₁.2).length := by
    have hc := length_encChoiceOut_components (encMsg := encMsg) p₁.2
    cases bit <;> [exact hc.1; exact hc.2.1]
  have hte := natMaxPrefix2_mono (f := hw.tEnc p₁.1.1) hk hm
  dsimp only [TEncM]; gcongr

private theorem computesInTime_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ T₂ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose)
    (hT₂ : ComputesInTime encBool T₂ (guessPair adversary)) (bit : Bool) :
    ComputesInTime encBool (fun n mx => kemDistTimeFormula hw.glue.c hw.glue.d
      n mx (natMaxPrefix (T₁ n) mx) (natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx))
      (natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) mx + (2 * mx +
        natMaxPrefix2 (hw.tEnc n) (mx / 2) (natMaxPrefix (T₁ n) mx)) + 2)))
      (hybridToKEMDistinguisher encryptSym adversary bit) := by
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncM := fun n k m => natMaxPrefix2 (hw.tEnc n) k m
  let T₂M := fun n m => natMaxPrefix (T₂ n) m
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    (kemStage1_computesInTimeOn hw.glue hT₁)
    (second := fun (a : ℕ × List Bool) (choice : ChoiceOut Msg) => do
      let c₂ ← encryptSym a.1 (undelimit (dropDelimited a.2))
        (if bit then choice.1.2 else choice.1.1)
      adversary.guess a.1 choice.2
        (encProd encBits encBits (dropDelimited (dropDelimited a.2), c₂)))
    (kemDistStage23_computesInTimeOn hw hT₂ bit)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let mc := T₁M a.1 a.2.length
      let l₁ := 2 * l₀ + 1 + mc
      let te := TEncM a.1 (a.2.length / 2) mc; let l₂ := 2 * l₁ + 1 + te
      let tg := T₂M a.1 (2 * mc + (2 * a.2.length + te) + 2)
      let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + te + 4
      let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + tg + 4
      2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃ + 4)
    (fun a choice hc => by
      have hlen := Probability.ComputesInTimeOn.length_le hT₁ (a := (a.1, undelimit a.2)) hc
      have hu : (undelimit a.2).length ≤ a.2.length := by
        have := length_undelimit_add_dropDelimited_le a.2; omega
      have hmc : (encChoiceOut encMsg choice).length ≤ T₁M a.1 a.2.length :=
        hlen.trans ((le_natMaxPrefix (T₁ a.1) _).trans (natMaxPrefix_mono hu))
      have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hl₁ : (encProd (encProd encUnary encBits) (encChoiceOut encMsg) (a, choice)).length ≤
          2 * (2 * a.1 + 1 + a.2.length) + 1 + T₁M a.1 a.2.length := by
        change (delimit (encProd encUnary encBits a) ++ encChoiceOut encMsg choice).length ≤ _
        rw [List.length_append, Encoding.length_delimit, hl₀]; omega
      have hte := natMaxPrefix2_mono (f := hw.tEnc a.1) (le_rfl : a.2.length / 2 ≤ _) hmc
      have htg : T₂M a.1 (2 * (encChoiceOut encMsg choice).length + (2 * a.2.length +
          TEncM a.1 (a.2.length / 2) (encChoiceOut encMsg choice).length) + 2) ≤
          T₂M a.1 (2 * T₁M a.1 a.2.length + (2 * a.2.length +
            TEncM a.1 (a.2.length / 2) (T₁M a.1 a.2.length)) + 2) := by
        dsimp only [TEncM] at hte ⊢; exact natMaxPrefix_mono (by omega)
      dsimp only [TEncM, T₂M] at htg ⊢; gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [kemDistTimeFormula]; rw [hl₀]

/-- Concrete KEM distinguisher runtime for `hybridToKEMDistinguisher encryptSym adversary bit`. -/
theorem withinTimeUpTo_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen kemInLen : ℕ → ℕ} {advCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hpk : kemInLen n ≤ advPkLen n)
    (hct : 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤ advCtLen n t₁)
    (bit : Bool) :
    Game.WithinTimeUpTo encBool kemInLen n
      (kemDistTimeFormula hw.glue.c hw.glue.d n (kemInLen n) t₁
        (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁) t₂)
      (hybridToKEMDistinguisher encryptSym adversary bit) := by
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  refine ⟨_, fun m hm => ?_, computesInTime_hybridToKEMDistinguisher hw hT₁ hT₂ bit⟩
  have hm₁ : natMaxPrefix (T₁ n) m ≤ t₁ := natMaxPrefix_le_of_forall hT₁le (hm.trans hpk)
  have hte : natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m) ≤
      natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ :=
    natMaxPrefix2_mono (Nat.div_le_div_right hm) hm₁
  have hm₂ : natMaxPrefix (T₂ n) (2 * natMaxPrefix (T₁ n) m + (2 * m +
      natMaxPrefix2 (hw.tEnc n) (m / 2) (natMaxPrefix (T₁ n) m)) + 2) ≤ t₂ := by
    dsimp only at hT₂le
    exact natMaxPrefix_le_of_forall hT₂le (by omega)
  exact kemDistTimeFormula_mono hm hm₁ hte hm₂

/-- Monotone polynomial step-cost envelope for the first stage (`choose`) of
`hybridToDEMAdversary`. -/
def demChooseTimeFormula (c d n mx tKg tChoose tEncaps : ℕ) : ℕ :=
  let l₀ := 2 * n + 1 + mx
  let l₁ := 2 * l₀ + 1 + tKg
  let l₂ := 2 * l₁ + 1 + tChoose
  let l₃ := 2 * l₂ + 1 + tEncaps
  let τ₁ := 2 * (c * (l₀ + 1) ^ d) + tKg + 4
  let τ₂ := 2 * (c * (l₁ + 1) ^ d) + tChoose + 4
  let τ₃ := 2 * (c * (l₂ + 1) ^ d) + tEncaps + 4
  let τ₃₄ := 2 * (c * (l₂ + 1) ^ d + τ₃) + c * (l₃ + 1) ^ d + 4
  let τ₂₃₄ := 2 * (c * (l₁ + 1) ^ d + τ₂) + τ₃₄ + 4
  2 * (c * (l₀ + 1) ^ d + τ₁) + τ₂₃₄ + 4

/-- Monotone polynomial step-cost envelope for stage 2 (`guess`) of `hybridToDEMAdversary`. -/
def demGuessTimeFormula (c d n t₁Dem demCt t₂ : ℕ) : ℕ :=
  2 * (c * (2 * n + 1 + (2 * t₁Dem + demCt + 2) + 1) ^ d) + t₂ + 4

private theorem demChooseTimeFormula_mono {c d n mx₁ mx₂ kg₁ kg₂ tc₁ tc₂ te₁ te₂ : ℕ}
    (hmx : mx₁ ≤ mx₂) (hkg : kg₁ ≤ kg₂) (htc : tc₁ ≤ tc₂) (hte : te₁ ≤ te₂) :
    demChooseTimeFormula c d n mx₁ kg₁ tc₁ te₁ ≤
      demChooseTimeFormula c d n mx₂ kg₂ tc₂ te₂ := by
  dsimp only [demChooseTimeFormula]
  gcongr

private theorem demStage34_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym) :
    let encP₁ := encProd (encProd encUnary encBits) (encProd encBits encBits)
    let encP₂ := encProd encP₁ (encChoiceOut encMsg)
    let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
    ComputesInTimeOn encP₂ (encChoiceOut encMsg)
      (fun p₂ =>
        let a := p₂.1.1; let keys := p₂.1.2; let l₂ := (encP₂ p₂).length
        let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
        let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
        2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + hw.glue.c * (l₃ + 1) ^ hw.glue.d + 4)
      (fun p₂ => do
        let enc ← encaps p₂.1.1.1 p₂.1.2.1
        pure (p₂.2.1, encProd encBits encBits (enc.2, p₂.2.2))) := by
  intro encP₁ encP₂ TEncapsM
  have hEncM : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => TEncapsM p.1 p.2.length) (fun p => encaps p.1 p.2) :=
    hw.encaps_time.mono fun p => le_natMaxPrefix (hw.tEncaps p.1) p.2.length
  let second : (((ℕ × List Bool) × (List Bool × List Bool)) × ChoiceOut Msg) →
      (List Bool × List Bool) → ProbComp (ChoiceOut Msg) :=
    fun p₂ enc => pure (demPackChoice (p₂, enc))
  have hEncPrep : ComputesInTimeOn encP₂ (encProd encBits encBits)
      (fun p₂ => 2 * (hw.glue.c * ((encP₂ p₂).length + 1) ^ hw.glue.d) +
        TEncapsM p₂.1.1.1 p₂.1.2.1.length + 4)
      (fun p₂ => encaps p₂.1.1.1 p₂.1.2.1) := by
    convert hEncM.preprocess hw.glue.demPrepEncaps_spec using 1
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    hEncPrep (second := second)
    hw.glue.demPackChoicePure_spec
    (t₂' := fun p₂ => hw.glue.c * ((2 * (encP₂ p₂).length + 1 +
      TEncapsM p₂.1.1.1 p₂.1.2.1.length) + 1) ^ hw.glue.d)
    (fun p₂ enc henc => by
      have hlen := Probability.ComputesInTimeOn.length_le hw.encaps_time
        (a := (p₂.1.1.1, p₂.1.2.1)) henc
      have hle : (encProd encBits encBits enc).length ≤ TEncapsM p₂.1.1.1 p₂.1.2.1.length :=
        hlen.trans (le_natMaxPrefix (hw.tEncaps p₂.1.1.1) _)
      have hl₃ : (encProd encP₂ (encProd encBits encBits) (p₂, enc)).length ≤
          2 * (encP₂ p₂).length + 1 + TEncapsM p₂.1.1.1 p₂.1.2.1.length := by
        change (delimit (encP₂ p₂) ++ encProd encBits encBits enc).length ≤ _
        rw [List.length_append, Encoding.length_delimit]
        dsimp only [TEncapsM] at hle ⊢; omega
      dsimp only [encP₁, encP₂, encDemStageInput, TEncapsM] at hl₃ ⊢
      exact Nat.mul_le_mul_left hw.glue.c (Nat.pow_le_pow_left (by omega) hw.glue.d))
  exact hBind.mono fun _ => le_rfl

private theorem demStage234_computesInTimeOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    let encP₁ := encProd (encProd encUnary encBits) (encProd encBits encBits)
    let T₁M := fun n m => natMaxPrefix (T₁ n) m
    let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
    ComputesInTimeOn encP₁ (encChoiceOut encMsg)
      (fun p₁ =>
        let a := p₁.1; let keys := p₁.2; let l₁ := (encP₁ p₁).length
        let tc := T₁M a.1 keys.1.length; let l₂ := 2 * l₁ + 1 + tc
        let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
        let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + tc + 4
        let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
        let τ₃₄ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) +
          hw.glue.c * (l₃ + 1) ^ hw.glue.d + 4
        2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃₄ + 4)
      (fun p₁ => do
        let choice ← adversary.choose p₁.1.1 p₁.2.1
        let enc ← encaps p₁.1.1 p₁.2.1
        pure (choice.1, encProd encBits encBits (enc.2, choice.2))) := by
  intro encP₁ T₁M TEncapsM
  have hT₁M : ComputesInTime (encChoiceOut encMsg) (fun n m => T₁M n m) adversary.choose :=
    hT₁.mono fun n m => le_natMaxPrefix (T₁ n) m
  have hChoose : ComputesInTimeOn encP₁ (encChoiceOut encMsg)
      (fun p₁ => 2 * (hw.glue.c * ((encP₁ p₁).length + 1) ^ hw.glue.d) +
        T₁M p₁.1.1 p₁.2.1.length + 4)
      (fun p₁ => adversary.choose p₁.1.1 p₁.2.1) := by
    convert hT₁M.preprocess hw.glue.demPrepAdv_spec using 1
  let second : (ℕ × List Bool) × (List Bool × List Bool) → ChoiceOut Msg →
      ProbComp (ChoiceOut Msg) := fun p₁ choice => do
    let enc ← encaps p₁.1.1 p₁.2.1
    pure (choice.1, encProd encBits encBits (enc.2, choice.2))
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec hChoose (second := second)
    (demStage34_computesInTimeOn hw)
    (t₂' := fun p₁ =>
      let a := p₁.1; let keys := p₁.2; let l₁ := (encP₁ p₁).length
      let l₂ := 2 * l₁ + 1 + T₁M a.1 keys.1.length
      let te := TEncapsM a.1 keys.1.length; let l₃ := 2 * l₂ + 1 + te
      let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
      2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) + hw.glue.c * (l₃ + 1) ^ hw.glue.d + 4)
    (fun p₁ choice hc => by
      have hlen := Probability.ComputesInTimeOn.length_le hT₁ (a := (p₁.1.1, p₁.2.1)) hc
      have hmc : (encChoiceOut encMsg choice).length ≤ T₁M p₁.1.1 p₁.2.1.length :=
        hlen.trans (le_natMaxPrefix (T₁ p₁.1.1) _)
      have hl₂ : (encProd encP₁ (encChoiceOut encMsg) (p₁, choice)).length ≤
          2 * (encP₁ p₁).length + 1 + T₁M p₁.1.1 p₁.2.1.length := by
        change (delimit (encP₁ p₁) ++ encChoiceOut encMsg choice).length ≤ _
        rw [List.length_append, Encoding.length_delimit]; omega
      dsimp only [T₁M, TEncapsM] at hmc hl₂ ⊢; gcongr)
  exact hBind.mono fun _ => le_rfl

private theorem computesInTime_hybridToDEMChoose {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {adversary : AdversaryOf Msg} {T₁ : ℕ → ℕ → ℕ}
    (hT₁ : ComputesInTime (encChoiceOut encMsg) T₁ adversary.choose) :
    ComputesInTime (encChoiceOut encMsg) (fun n mx => demChooseTimeFormula hw.glue.c hw.glue.d
      n mx (hw.tKg n) (natMaxPrefix (T₁ n) (hw.tKg n / 2))
      (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2)))
      (hybridToDEMAdversary keyGen encaps adversary).choose := by
  let T₁M := fun n m => natMaxPrefix (T₁ n) m
  let TEncapsM := fun n m => natMaxPrefix (hw.tEncaps n) m
  have hBind := computesInTimeOn_bind_with hw.glue.delimit_spec
    (hw.keyGen_time.preprocess hw.glue.demPrepFst_spec)
    (second := fun (a : ℕ × List Bool) (keys : List Bool × List Bool) => do
      let choice ← adversary.choose a.1 keys.1
      let enc ← encaps a.1 keys.1
      pure (choice.1, encProd encBits encBits (enc.2, choice.2)))
    (demStage234_computesInTimeOn hw hT₁)
    (t₂' := fun a =>
      let l₀ := 2 * a.1 + 1 + a.2.length; let l₁ := 2 * l₀ + 1 + hw.tKg a.1
      let tc := T₁M a.1 (hw.tKg a.1 / 2); let l₂ := 2 * l₁ + 1 + tc
      let te := TEncapsM a.1 (hw.tKg a.1 / 2); let l₃ := 2 * l₂ + 1 + te
      let τ₂ := 2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d) + tc + 4
      let τ₃ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d) + te + 4
      let τ₃₄ := 2 * (hw.glue.c * (l₂ + 1) ^ hw.glue.d + τ₃) +
        hw.glue.c * (l₃ + 1) ^ hw.glue.d + 4
      2 * (hw.glue.c * (l₁ + 1) ^ hw.glue.d + τ₂) + τ₃₄ + 4)
    (fun a keys hkeys => by
      have hlen := Probability.ComputesInTimeOn.length_le hw.keyGen_time (a := a.1) hkeys
      have hk : keys.1.length ≤ hw.tKg a.1 / 2 := by
        rw [length_encProd_bits] at hlen; omega
      have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hl₁ : (encProd (encProd encUnary encBits) (encProd encBits encBits) (a, keys)).length ≤
          2 * (2 * a.1 + 1 + a.2.length) + 1 + hw.tKg a.1 := by
        change (delimit (encProd encUnary encBits a) ++ encProd encBits encBits keys).length ≤ _
        rw [List.length_append, Encoding.length_delimit, hl₀]; omega
      have htc : T₁M a.1 keys.1.length ≤ T₁M a.1 (hw.tKg a.1 / 2) := natMaxPrefix_mono hk
      have hte : TEncapsM a.1 keys.1.length ≤ TEncapsM a.1 (hw.tKg a.1 / 2) :=
        natMaxPrefix_mono hk
      dsimp only [T₁M, TEncapsM] at htc hte ⊢; gcongr)
  refine hBind.mono fun a => ?_
  have hl₀ : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
    change (delimit (encUnary a.1) ++ a.2).length = _
    rw [List.length_append, Encoding.length_delimit, length_encUnary]
  dsimp only [demChooseTimeFormula]; rw [hl₀]

/-- Concrete DEM adversary runtime for `hybridToDEMAdversary keyGen encaps adversary`. -/
theorem adversaryWithinTimeUpTo_hybridToDEMAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {advPkLen : ℕ → ℕ} {advCtLen demCtLen : ℕ → ℕ → ℕ} {n t₁ t₂ : ℕ}
    {adversary : AdversaryOf Msg}
    (hAdv : AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n (t₁, t₂) adversary)
    (hkg : hw.tKg n / 2 ≤ advPkLen n)
    (hct : 2 * demChooseTimeFormula hw.glue.c hw.glue.d n 0 (hw.tKg n) t₁
          (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2)) +
        demCtLen n (demChooseTimeFormula hw.glue.c hw.glue.d n 0 (hw.tKg n) t₁
          (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2))) + 2 ≤ advCtLen n t₁) :
    let tDem₁ := demChooseTimeFormula hw.glue.c hw.glue.d n 0 (hw.tKg n) t₁
      (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2))
    let tDem₂ := demGuessTimeFormula hw.glue.c hw.glue.d n tDem₁ (demCtLen n tDem₁) t₂
    AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen n (tDem₁, tDem₂)
      (hybridToDEMAdversary keyGen encaps adversary) := by
  intro tDem₁ tDem₂
  obtain ⟨⟨T₁, hT₁le, hT₁⟩, T₂, hT₂le, hT₂⟩ := hAdv
  have hm₁ : natMaxPrefix (T₁ n) (hw.tKg n / 2) ≤ t₁ := natMaxPrefix_le_of_forall hT₁le hkg
  refine ⟨⟨_, fun m hm => ?_, computesInTime_hybridToDEMChoose hw hT₁⟩, ?_⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    exact demChooseTimeFormula_mono le_rfl le_rfl hm₁ le_rfl
  · have hT₂M : ComputesInTime encBool (fun k m => natMaxPrefix (T₂ k) m) (guessPair adversary) :=
      hT₂.mono fun k m => le_natMaxPrefix (T₂ k) m
    have hPre := hT₂M.preprocess hw.glue.demGuessPrep_spec
    refine ⟨fun k m => 2 * (hw.glue.c * (2 * k + 1 + m + 1) ^ hw.glue.d) +
        natMaxPrefix (T₂ k) (m + 2) + 4, fun m hm => ?_, ?_⟩
    · dsimp only at hm hT₂le
      have hbd : m + 2 ≤ 2 * t₁ + advCtLen n t₁ + 2 := by
        dsimp only [tDem₁] at hm hct
        omega
      have hgm := natMaxPrefix_le_of_forall hT₂le hbd
      dsimp only [tDem₂, demGuessTimeFormula]; gcongr
    · have hGuessEq : (fun a : ℕ × List Bool =>
          guessPair adversary (demGuessPrep a).1 (demGuessPrep a).2) =
          (fun a => guessPair (hybridToDEMAdversary keyGen encaps adversary) a.1 a.2) := by
        funext a
        dsimp only [guessPair, demGuessPrep, hybridToDEMAdversary]
        change adversary.guess a.1 (undelimit (delimit (dropDelimited (undelimit a.2)) ++ _))
          (dropDelimited (delimit (dropDelimited (undelimit a.2)) ++ _)) = _
        rw [Encoding.undelimit_delimit_append, Encoding.dropDelimited_delimit_append]
        rfl
      dsimp only [ComputesInTime]
      rw [← hGuessEq]
      refine hPre.mono fun a => ?_
      have hl : (encProd encUnary encBits a).length = 2 * a.1 + 1 + a.2.length := by
        change (delimit (encUnary a.1) ++ a.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      have hle := length_demGuessPrep_snd_le a.1 a.2
      have hm₂ := natMaxPrefix_mono (f := T₂ a.1) hle
      dsimp only [demGuessPrep] at hm₂ ⊢
      rw [hl]; gcongr

/-! ### Section 4: Concrete IND-CPA Composition and Asymptotic Recovery -/

/-- Synthesize a `HybridWithin` certificate with explicit monotone polynomial time schedules from
uniform strict `IsPPTOn` hypotheses on `keyGen`, `encaps`, and `encryptSym`. -/
theorem nonempty_hybridWithin_of_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hKg : Probability.IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncaps : Probability.IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hEnc : Probability.IsPPTOn (encKeyedInput encMsg) encBits
      (fun p => encryptSym p.1 p.2.1 p.2.2)) :
    ∃ hw : HybridWithin encMsg keyGen encaps encryptSym,
      PolynomiallyBounded hw.tKg ∧
      (∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
        PolynomiallyBounded (fun n => hw.tEncaps n (f n))) ∧
      (∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
        PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n))) ∧
      (∀ n, Monotone (hw.tEncaps n)) ∧
      (∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂) := by
  obtain ⟨glue⟩ := nonempty_hybridGlueBounds encMsg
  obtain ⟨Tkg, hTkgPb, hTkg⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hKg
  obtain ⟨ck, dk, hck⟩ := hTkgPb.exists_le
  obtain ⟨Tea, hTeaPb, hTea⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hEncaps
  obtain ⟨ce, de, hce⟩ := hTeaPb.exists_le
  obtain ⟨Ten, hTenPb, hTen⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hEnc
  obtain ⟨cs, ds, hcs⟩ := hTenPb.exists_le
  let tKg : ℕ → ℕ := fun n => ck * (n + 1) ^ dk
  let tEncaps : ℕ → ℕ → ℕ := fun n m => ce * (2 * n + 1 + m + 1) ^ de
  let tEnc : ℕ → ℕ → ℕ → ℕ := fun n kl ml => cs * (2 * n + 1 + (2 * kl + 1 + ml) + 1) ^ ds
  have hKgM : ComputesInTimeOn encUnary (encProd encBits encBits) tKg keyGen :=
    hTkg.mono fun n => by simpa only [tKg, length_encUnary] using hck n
  have hEaM : ComputesInTimeOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => tEncaps p.1 p.2.length) (fun p => encaps p.1 p.2) :=
    hTea.mono fun p => by
      have hl : (encProd encUnary encBits p).length = 2 * p.1 + 1 + p.2.length := by
        change (delimit (encUnary p.1) ++ p.2).length = _
        rw [List.length_append, Encoding.length_delimit, length_encUnary]
      simpa only [tEncaps, hl] using hce p
  have hEnM : ComputesInTimeOn (encKeyedInput encMsg) encBits
      (fun (n, (k, m)) => tEnc n k.length (encMsg m).length)
      (fun (n, (k, m)) => encryptSym n k m) :=
    hTen.mono fun ⟨n, k, m⟩ => by
      have hl : (encKeyedInput encMsg (n, k, m)).length =
          2 * n + 1 + (2 * k.length + 1 + (encMsg m).length) := by
        change (delimit (encUnary n) ++ (delimit k ++ encMsg m)).length = _
        rw [List.length_append, List.length_append, Encoding.length_delimit,
          Encoding.length_delimit, length_encUnary]
      simpa only [tEnc, hl] using hcs (n, k, m)
  refine ⟨⟨glue, tKg, hKgM, tEncaps, hEaM, tEnc, hEnM⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [tKg]; growth_poly
  · intro f hf
    have hb : PolynomiallyBounded (fun n => 2 * n + 1 + f n + 1) := by growth_poly
    exact (PolynomiallyBounded.const ce).mul (hb.pow de)
  · intro f g hf hg
    have hb : PolynomiallyBounded (fun n => 2 * n + 1 + (2 * f n + 1 + g n) + 1) := by
      growth_poly
    exact (PolynomiallyBounded.const cs).mul (hb.pow ds)
  · intro n a b hab; dsimp only [tEncaps]; gcongr
  · intro n k₁ k₂ m₁ m₂ hk hm; dsimp only [tEnc]; gcongr

namespace HybridWithin

variable {Msg : Type} {encMsg : Msg ↪ List Bool}
variable {keyGen : ℕ → ProbComp (List Bool × List Bool)}
variable {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
variable {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}

/-- Reduction runtime transformer for `hybridToKEMHiddenBitDistinguisher`. -/
def kemHiddenBitTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  kemHiddenBitTimeFormula hw.glue.c hw.glue.d hw.glue.tBool n (kemInLen n) r.1
    (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) r.1) r.2

/-- Reduction runtime transformer for `hybridToKEMDistinguisher`. -/
def kemDistTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ :=
  kemDistTimeFormula hw.glue.c hw.glue.d n (kemInLen n) r.1
    (natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) r.1) r.2

/-- Stage-1 reduction runtime transformer for `hybridToDEMAdversary`. -/
def demChooseTime (hw : HybridWithin encMsg keyGen encaps encryptSym) (n t₁ : ℕ) : ℕ :=
  demChooseTimeFormula hw.glue.c hw.glue.d n 0 (hw.tKg n) t₁
    (natMaxPrefix (hw.tEncaps n) (hw.tKg n / 2))

/-- Combined two-stage reduction runtime transformer `(tDem₁, tDem₂)` for
`hybridToDEMAdversary`. -/
def demTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (demCtLen : ℕ → ℕ → ℕ) (n : ℕ) (r : ℕ × ℕ) : ℕ × ℕ :=
  let tDem₁ := hw.demChooseTime n r.1
  (tDem₁, demGuessTimeFormula hw.glue.c hw.glue.d n tDem₁ (demCtLen n tDem₁) r.2)

/-- Canonical public-key length bound covering both the KEM input bound and `keyGen` output. -/
def hybridPkLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (kemInLen n) (hw.tKg n / 2)

/-- Canonical challenge-ciphertext length bound covering both KEM and DEM hybrid reductions. -/
def hybridCtLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (kemInLen : ℕ → ℕ) (demCtLen : ℕ → ℕ → ℕ) (n t₁ : ℕ) : ℕ :=
  max (2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁)
    (2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2)

private theorem polynomiallyBounded_natMaxPrefix {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
    (hMono : ∀ n, Monotone (f n)) (hfg : PolynomiallyBounded (fun n => f n (g n))) :
    PolynomiallyBounded (fun n => natMaxPrefix (f n) (g n)) :=
  hfg.mono (Filter.Eventually.of_forall fun n =>
    natMaxPrefix_le_of_forall (fun _ hm => hMono n hm) le_rfl)

private theorem polynomiallyBounded_natMaxPrefix2 {f : ℕ → ℕ → ℕ → ℕ} {g₁ g₂ : ℕ → ℕ}
    (hMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → f n k₁ m₁ ≤ f n k₂ m₂)
    (hf : PolynomiallyBounded (fun n => f n (g₁ n) (g₂ n))) :
    PolynomiallyBounded (fun n => natMaxPrefix2 (f n) (g₁ n) (g₂ n)) :=
  hf.mono (Filter.Eventually.of_forall fun n =>
    natMaxPrefix2_le_of_forall (fun k hk m hm => hMono n k (g₁ n) m (g₂ n) hk hm) le_rfl le_rfl)

private theorem polynomiallyBounded_kemHiddenBitTimeFormula {c d tBool : ℕ}
    {mx tc te tg : ℕ → ℕ} (hmx : PolynomiallyBounded mx) (htc : PolynomiallyBounded tc)
    (hte : PolynomiallyBounded te) (htg : PolynomiallyBounded tg) :
    PolynomiallyBounded
      (fun n => kemHiddenBitTimeFormula c d tBool n (mx n) (tc n) (te n) (tg n)) := by
  dsimp only [kemHiddenBitTimeFormula]
  have h1 : PolynomiallyBounded (fun n => 2 * n + 1 + mx n) := by growth_poly
  have h2 : PolynomiallyBounded (fun n => 2 * (2 * n + 1 + mx n) + 1 + tc n) := by growth_poly
  have h3 : PolynomiallyBounded
      (fun n => 2 * (2 * (2 * n + 1 + mx n) + 1 + tc n) + 2) := by growth_poly
  have h4 : PolynomiallyBounded
      (fun n => 2 * (2 * (2 * (2 * n + 1 + mx n) + 1 + tc n) + 2) + 1 + te n) := by growth_poly
  growth_poly

private theorem polynomiallyBounded_kemDistTimeFormula {c d : ℕ}
    {mx tc te tg : ℕ → ℕ} (hmx : PolynomiallyBounded mx) (htc : PolynomiallyBounded tc)
    (hte : PolynomiallyBounded te) (htg : PolynomiallyBounded tg) :
    PolynomiallyBounded (fun n => kemDistTimeFormula c d n (mx n) (tc n) (te n) (tg n)) := by
  dsimp only [kemDistTimeFormula]
  have h1 : PolynomiallyBounded (fun n => 2 * n + 1 + mx n) := by growth_poly
  have h2 : PolynomiallyBounded (fun n => 2 * (2 * n + 1 + mx n) + 1 + tc n) := by growth_poly
  have h3 : PolynomiallyBounded
      (fun n => 2 * (2 * (2 * n + 1 + mx n) + 1 + tc n) + 1 + te n) := by growth_poly
  growth_poly

private theorem polynomiallyBounded_demChooseTimeFormula {c d : ℕ}
    {mx kg tc te : ℕ → ℕ} (hmx : PolynomiallyBounded mx) (hkg : PolynomiallyBounded kg)
    (htc : PolynomiallyBounded tc) (hte : PolynomiallyBounded te) :
    PolynomiallyBounded (fun n => demChooseTimeFormula c d n (mx n) (kg n) (tc n) (te n)) := by
  dsimp only [demChooseTimeFormula]
  have h1 : PolynomiallyBounded (fun n => 2 * n + 1 + mx n) := by growth_poly
  have h2 : PolynomiallyBounded (fun n => 2 * (2 * n + 1 + mx n) + 1 + kg n) := by growth_poly
  have h3 : PolynomiallyBounded
      (fun n => 2 * (2 * (2 * n + 1 + mx n) + 1 + kg n) + 1 + tc n) := by growth_poly
  have h4 : PolynomiallyBounded
      (fun n => 2 * (2 * (2 * (2 * n + 1 + mx n) + 1 + kg n) + 1 + tc n) + 1 + te n) := by
    growth_poly
  growth_poly

theorem polynomiallyBounded_demChooseTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    {t₁ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) :
    PolynomiallyBounded (fun n => hw.demChooseTime n (t₁ n)) := by
  have hdiv : PolynomiallyBounded (fun n => hw.tKg n / 2) :=
    hKg.mono (Filter.Eventually.of_forall fun n => Nat.div_le_self _ _)
  exact polynomiallyBounded_demChooseTimeFormula (PolynomiallyBounded.const 0) hKg ht₁
    (polynomiallyBounded_natMaxPrefix hEaMono (hEa hdiv))

theorem polynomiallyBounded_demTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => (hw.demTime demCtLen n (t₁ n, t₂ n)).1) ∧
      PolynomiallyBounded (fun n => (hw.demTime demCtLen n (t₁ n, t₂ n)).2) := by
  have hc := hw.polynomiallyBounded_demChooseTime hKg hEaMono hEa ht₁
  refine ⟨hc, ?_⟩
  have hct := hdemCt hc
  dsimp only [demTime, demGuessTimeFormula]
  have hb : PolynomiallyBounded
      (fun n => 2 * n + 1 + (2 * hw.demChooseTime n (t₁ n) +
        demCtLen n (hw.demChooseTime n (t₁ n)) + 2) + 1) :=
    ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
      (PolynomiallyBounded.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hc).add hct).add (PolynomiallyBounded.const 2))).add
      (PolynomiallyBounded.const 1)
  exact ((PolynomiallyBounded.const 2).mul
    ((PolynomiallyBounded.const hw.glue.c).mul (hb.pow hw.glue.d))).add
    (ht₂.add (PolynomiallyBounded.const 4))

theorem polynomiallyBounded_kemHiddenBitTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => hw.kemHiddenBitTime kemInLen n (t₁ n, t₂ n)) := by
  have hdiv : PolynomiallyBounded (fun n => kemInLen n / 2) :=
    hkem.mono (Filter.Eventually.of_forall fun n => Nat.div_le_self _ _)
  exact polynomiallyBounded_kemHiddenBitTimeFormula hkem ht₁
    (polynomiallyBounded_natMaxPrefix2 hEnMono (hEn hdiv ht₁)) ht₂

theorem polynomiallyBounded_kemDistTime (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen)
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {t₁ t₂ : ℕ → ℕ} (ht₁ : PolynomiallyBounded t₁) (ht₂ : PolynomiallyBounded t₂) :
    PolynomiallyBounded (fun n => hw.kemDistTime kemInLen n (t₁ n, t₂ n)) := by
  have hdiv : PolynomiallyBounded (fun n => kemInLen n / 2) :=
    hkem.mono (Filter.Eventually.of_forall fun n => Nat.div_le_self _ _)
  exact polynomiallyBounded_kemDistTimeFormula hkem ht₁
    (polynomiallyBounded_natMaxPrefix2 hEnMono (hEn hdiv ht₁)) ht₂

theorem polynomiallyBounded_hybridPkLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen) (hKg : PolynomiallyBounded hw.tKg) :
    PolynomiallyBounded (hw.hybridPkLen kemInLen) :=
  hkem.max (hKg.mono (Filter.Eventually.of_forall fun _ => Nat.div_le_self _ _))

theorem polynomiallyBounded_hybridCtLen (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen : ℕ → ℕ} (hkem : PolynomiallyBounded kemInLen)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    (hKg : PolynomiallyBounded hw.tKg) (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => hw.hybridCtLen kemInLen demCtLen n (f n)) := by
  have hdiv : PolynomiallyBounded (fun n => kemInLen n / 2) :=
    hkem.mono (Filter.Eventually.of_forall fun n => Nat.div_le_self _ _)
  have hkemSide : PolynomiallyBounded
      (fun n => 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) (f n)) :=
    (PolynomiallyBounded.const 2 |>.mul hkem).add
      (polynomiallyBounded_natMaxPrefix2 hEnMono (hEn hdiv hf))
  have hc := hw.polynomiallyBounded_demChooseTime hKg hEaMono hEa hf
  have hdemSide : PolynomiallyBounded
      (fun n => 2 * hw.demChooseTime n (f n) + demCtLen n (hw.demChooseTime n (f n)) + 2) :=
    ((PolynomiallyBounded.const 2 |>.mul hc).add (hdemCt hc)).add (PolynomiallyBounded.const 2)
  exact hkemSide.max hdemSide

end HybridWithin

/-- Concrete `(t, ε)` KEM–DEM IND-CPA composition theorem (`2 * εKEM + εDEM` over
`Game.IndistinguishableWithin`), mapping any adversary satisfying
`AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n r` to a single hidden-bit KEM distinguisher
within `hw.kemHiddenBitTime kemInLen n r` and a one-time DEM adversary within
`hw.demTime demCtLen n r`. -/
theorem hybrid_indistinguishableWithin_two_mul {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen advPkLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁, 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤
      advCtLen n t₁)
    (hctDem : ∀ n t₁, 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤
      advCtLen n t₁)
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval)
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg advPkLen advCtLen)
      (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r) +
        εDem n (hw.demTime demCtLen n r)) := by
  intro n r adversary hAdv
  have hKemBd := hKem n (hw.kemHiddenBitTime kemInLen n r)
    (hybridToKEMHiddenBitDistinguisher encryptSym adversary)
    (withinTimeUpTo_hybridToKEMHiddenBitDistinguisher hw hAdv (hpk n) (hctKem n r.1))
  have hDemBd := hDem n (hw.demTime demCtLen n r)
    (hybridToDEMAdversary keyGen encaps adversary)
    (adversaryWithinTimeUpTo_hybridToDEMAdversary hw hAdv (hkg n) (hctDem n r.1))
  calc
    Game.advantage (game keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval
        (game keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval
      ≤ 2 * Game.advantage
          (kemRealGame keyGen encaps
            (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n).eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n).eval +
        Game.advantage
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n).eval
          (demKeyGame keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps adversary) true n).eval :=
      advantage_hybridGame_le_two_mul keyLen keyGen encaps encryptSym adversary n
    _ ≤ 2 * εKem n (hw.kemHiddenBitTime kemInLen n r) + εDem n (hw.demTime demCtLen n r) := by
      gcongr

/-- Two-distinguisher concrete `(t, ε)` KEM–DEM IND-CPA composition theorem
(`εKEM₀ + εKEM₁ + εDEM` over `Game.IndistinguishableWithin`). -/
theorem hybrid_indistinguishableWithin {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen advPkLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁, 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤
      advCtLen n t₁)
    (hctDem : ∀ n t₁, 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤
      advCtLen n t₁)
    {εKem₀ εKem₁ : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem₀ : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem₀)
    (hKem₁ : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem₁)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval)
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg advPkLen advCtLen)
      (fun n r => εKem₀ n (hw.kemDistTime kemInLen n r) +
        εKem₁ n (hw.kemDistTime kemInLen n r) + εDem n (hw.demTime demCtLen n r)) := by
  intro n r adversary hAdv
  have hKem0 := hKem₀ n (hw.kemDistTime kemInLen n r)
    (hybridToKEMDistinguisher encryptSym adversary false)
    (withinTimeUpTo_hybridToKEMDistinguisher hw hAdv (hpk n) (hctKem n r.1) false)
  have hKem1 := hKem₁ n (hw.kemDistTime kemInLen n r)
    (hybridToKEMDistinguisher encryptSym adversary true)
    (withinTimeUpTo_hybridToKEMDistinguisher hw hAdv (hpk n) (hctKem n r.1) true)
  have hDemBd := hDem n (hw.demTime demCtLen n r)
    (hybridToDEMAdversary keyGen encaps adversary)
    (adversaryWithinTimeUpTo_hybridToDEMAdversary hw hAdv (hkg n) (hctDem n r.1))
  calc
    Game.advantage (game keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval
        (game keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval
      ≤ Game.advantage
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary false) n).eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMDistinguisher encryptSym adversary false) n).eval +
        Game.advantage
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary true) n).eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMDistinguisher encryptSym adversary true) n).eval +
        Game.advantage
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n).eval
          (demKeyGame keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps adversary) true n).eval :=
      advantage_hybridGame_le keyLen keyGen encaps encryptSym adversary n
    _ ≤ εKem₀ n (hw.kemDistTime kemInLen n r) + εKem₁ n (hw.kemDistTime kemInLen n r) +
        εDem n (hw.demTime demCtLen n r) := by
      gcongr

/-- Concrete `(t, ε)` KEM–DEM IND-CPA composition under an admissibility predicate `valid` that
depends only on `(n, m₀, m₁)` (independent of `pk`). -/
theorem hybrid_indistinguishableWithin_restrict {Msg : Type} {encMsg : Msg ↪ List Bool}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (hvalid : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    {kemInLen advPkLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁, 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤
      advCtLen n t₁)
    (hctDem : ∀ n t₁, 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤
      advCtLen n t₁)
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGameOn valid keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGameOn valid keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval)
      (fun adversary n =>
        (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval)
      (fun n r adversary => AdversaryWithinTimeUpTo encMsg advPkLen advCtLen n r
        (adversary.restrict valid))
      (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r) +
        εDem n (hw.demTime demCtLen n r)) := by
  intro n r adversary hAdv
  let advR := adversary.restrict valid
  have hKemBd := hKem n (hw.kemHiddenBitTime kemInLen n r)
    (hybridToKEMHiddenBitDistinguisher encryptSym advR)
    (withinTimeUpTo_hybridToKEMHiddenBitDistinguisher hw hAdv (hpk n) (hctKem n r.1))
  have hDemBd := hDem n (hw.demTime demCtLen n r)
    (hybridToDEMAdversary keyGen encaps advR)
    (adversaryWithinTimeUpTo_hybridToDEMAdversary hw hAdv (hkg n) (hctDem n r.1))
  have hEq0 := eval_demKeyGame_hybridToDEMAdversary_restrict keyLen valid hvalid
    keyGen encaps encryptSym adversary false n
  have hEq1 := eval_demKeyGame_hybridToDEMAdversary_restrict keyLen valid hvalid
    keyGen encaps encryptSym adversary true n
  calc
    Game.advantage (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary false n).eval
        (gameOn valid keyGen (hybridEncrypt encaps encryptSym) adversary true n).eval
      = Game.advantage (game keyGen (hybridEncrypt encaps encryptSym) advR false n).eval
          (game keyGen (hybridEncrypt encaps encryptSym) advR true n).eval := by
        rw [← eval_game_restrict valid keyGen (hybridEncrypt encaps encryptSym) adversary false n,
          ← eval_game_restrict valid keyGen (hybridEncrypt encaps encryptSym) adversary true n]
    _ ≤ 2 * Game.advantage
          (kemRealGame keyGen encaps (hybridToKEMHiddenBitDistinguisher encryptSym advR) n).eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMHiddenBitDistinguisher encryptSym advR) n).eval +
        Game.advantage
          (demKeyGameOn valid keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps advR) false n).eval
          (demKeyGameOn valid keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps advR) true n).eval := by
        rw [← hEq0, ← hEq1]
        exact advantage_hybridGame_le_two_mul keyLen keyGen encaps encryptSym advR n
    _ ≤ 2 * εKem n (hw.kemHiddenBitTime kemInLen n r) + εDem n (hw.demTime demCtLen n r) := by
        gcongr

/-- Unconditional-DEM concrete `(t, ε)` KEM–DEM IND-CPA bound for the variable-key-length one-time
pad `otpKeyWordEncrypt keyLen`, achieving zero DEM loss (`2 * εKEM`). -/
theorem hybrid_otpWord_indistinguishableWithin {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hw : HybridWithin encBits keyGen encaps (otpKeyWordEncrypt keyLen))
    {kemInLen advPkLen : ℕ → ℕ} {demCtLen advCtLen : ℕ → ℕ → ℕ}
    (hpk : ∀ n, kemInLen n ≤ advPkLen n)
    (hkg : ∀ n, hw.tKg n / 2 ≤ advPkLen n)
    (hctKem : ∀ n t₁, 2 * kemInLen n + natMaxPrefix2 (hw.tEnc n) (kemInLen n / 2) t₁ ≤
      advCtLen n t₁)
    (hctDem : ∀ n t₁, 2 * hw.demChooseTime n t₁ + demCtLen n (hw.demChooseTime n t₁) + 2 ≤
      advCtLen n t₁)
    {εKem : ℕ → ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt keyLen)) adversary false n).eval)
      (fun adversary n =>
        (game keyGen (hybridEncrypt encaps (otpKeyWordEncrypt keyLen)) adversary true n).eval)
      (AdversaryWithinTimeUpTo encBits advPkLen advCtLen)
      (fun n r => 2 * εKem n (hw.kemHiddenBitTime kemInLen n r)) := by
  have hDem0 : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary true n).eval)
      (AdversaryWithinTimeUpTo encBits (fun _ => 0) demCtLen) (fun _ _ => 0) :=
    fun n _ adversary _ => (advantage_demKeyGame_otpKeyWordEncrypt_eq_zero keyLen n adversary).le
  simpa only [add_zero] using
    hybrid_indistinguishableWithin_two_mul hw hpk hkg hctKem hctDem hKem hDem0

/-- Asymptotic `INDCPAOf` recovery from concrete `Game.IndistinguishableWithin` KEM and DEM bounds
with polynomially bounded resource schedules and negligible error bounds. -/
theorem hybrid_indcpaOf_of_concrete {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (hKg : PolynomiallyBounded hw.tKg)
    (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {kemInLen : ℕ → ℕ} (hkemLen : PolynomiallyBounded kemInLen)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGame keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGame keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem)
    (hneglKem : ∀ {T : ℕ → ℕ}, PolynomiallyBounded T → Negligible (fun n => εKem n (T n)))
    (hneglDem : ∀ {T₁ T₂ : ℕ → ℕ}, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => εDem n (T₁ n, T₂ n))) :
    INDCPAOf encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  let advPkLen := hw.hybridPkLen kemInLen
  let advCtLen := hw.hybridCtLen kemInLen demCtLen
  have hConcrete := hybrid_indistinguishableWithin_two_mul hw
    (advPkLen := advPkLen) (advCtLen := advCtLen)
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _) hKem hDem
  refine Game.IndistinguishableWithin.indistinguishable
    (PolyResource := fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    hConcrete (fun adversary hAdv => ?_) (fun r ⟨hr₁, hr₂⟩ => ?_)
  · obtain ⟨t₁, t₂, ht₁, ht₂, hwt⟩ := hAdv.exists_adversaryWithinTimeUpTo
      (hw.polynomiallyBounded_hybridPkLen hkemLen hKg)
      (fun hf => hw.polynomiallyBounded_hybridCtLen hkemLen hdemCt hKg hEaMono hEa hEnMono hEn hf)
    exact ⟨fun n => (t₁ n, t₂ n), ⟨ht₁, ht₂⟩, hwt⟩
  · have hkt := hw.polynomiallyBounded_kemHiddenBitTime hkemLen hEnMono hEn hr₁ hr₂
    have ⟨hd₁, hd₂⟩ := hw.polynomiallyBounded_demTime hdemCt hKg hEaMono hEa hr₁ hr₂
    exact ((hneglKem hkt).const_mul 2).add (hneglDem hd₁ hd₂)

/-- Asymptotic `INDCPAOn` recovery from concrete `Game.IndistinguishableWithin` KEM and DEM bounds
under a poly-time `pk`-independent validity predicate `valid`. -/
theorem hybrid_indcpaOn_of_concrete {Msg : Type} {encMsg : Msg ↪ List Bool}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (hvalid : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hvalidPoly : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : ℕ × List Bool × Msg × Msg => valid x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encChallengePairInput encMsg) encBool)
    {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hw : HybridWithin encMsg keyGen encaps encryptSym)
    (hKg : PolynomiallyBounded hw.tKg)
    (hEaMono : ∀ n, Monotone (hw.tEncaps n))
    (hEa : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded (fun n => hw.tEncaps n (f n)))
    (hEnMono : ∀ n k₁ k₂ m₁ m₂, k₁ ≤ k₂ → m₁ ≤ m₂ → hw.tEnc n k₁ m₁ ≤ hw.tEnc n k₂ m₂)
    (hEn : ∀ {f g : ℕ → ℕ}, PolynomiallyBounded f → PolynomiallyBounded g →
      PolynomiallyBounded (fun n => hw.tEnc n (f n) (g n)))
    {kemInLen : ℕ → ℕ} (hkemLen : PolynomiallyBounded kemInLen)
    {demCtLen : ℕ → ℕ → ℕ}
    (hdemCt : ∀ {f : ℕ → ℕ}, PolynomiallyBounded f →
      PolynomiallyBounded (fun n => demCtLen n (f n)))
    {εKem : ℕ → ℕ → ℝ≥0} {εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemRealGame keyGen encaps D n).eval)
      (fun D n => (kemIdealGame keyLen keyGen encaps D n).eval)
      (fun n t => Game.WithinTimeUpTo encBool kemInLen n t) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun adversary n => (demKeyGameOn valid keyLen encryptSym adversary false n).eval)
      (fun adversary n => (demKeyGameOn valid keyLen encryptSym adversary true n).eval)
      (AdversaryWithinTimeUpTo encMsg (fun _ => 0) demCtLen) εDem)
    (hneglKem : ∀ {T : ℕ → ℕ}, PolynomiallyBounded T → Negligible (fun n => εKem n (T n)))
    (hneglDem : ∀ {T₁ T₂ : ℕ → ℕ}, PolynomiallyBounded T₁ → PolynomiallyBounded T₂ →
      Negligible (fun n => εDem n (T₁ n, T₂ n))) :
    INDCPAOn valid encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  let advPkLen := hw.hybridPkLen kemInLen
  let advCtLen := hw.hybridCtLen kemInLen demCtLen
  have hConcrete := hybrid_indistinguishableWithin_restrict valid hvalid hw
    (advPkLen := advPkLen) (advCtLen := advCtLen)
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _) hKem hDem
  refine Game.IndistinguishableWithin.indistinguishable
    (PolyResource := fun r : ℕ → ℕ × ℕ =>
      PolynomiallyBounded (fun n => (r n).1) ∧ PolynomiallyBounded (fun n => (r n).2))
    hConcrete (fun adversary hAdv => ?_) (fun r ⟨hr₁, hr₂⟩ => ?_)
  · obtain ⟨t₁, t₂, ht₁, ht₂, hwt⟩ := (hAdv.restrict hvalidPoly).exists_adversaryWithinTimeUpTo
      (hw.polynomiallyBounded_hybridPkLen hkemLen hKg)
      (fun hf => hw.polynomiallyBounded_hybridCtLen hkemLen hdemCt hKg hEaMono hEa hEnMono hEn hf)
    exact ⟨fun n => (t₁ n, t₂ n), ⟨ht₁, ht₂⟩, hwt⟩
  · have hkt := hw.polynomiallyBounded_kemHiddenBitTime hkemLen hEnMono hEn hr₁ hr₂
    have ⟨hd₁, hd₂⟩ := hw.polynomiallyBounded_demTime hdemCt hKg hEaMono hEa hr₁ hr₂
    exact ((hneglKem hkt).const_mul 2).add (hneglDem hd₁ hd₂)

/-! ### Section 5: Concrete IND-CCA2 Query/Time Bounds and Composition -/

/-- Concrete two-phase decryption-query budget for `WordCCA2Adversary`: at security parameter
`n`, Phase 1 (`choose`) makes at most `q.1` decryption queries and Phase 2 (`guess`) makes at most
`q.2` decryption queries. -/
def CCA2WithinQueries (n : ℕ) (q : ℕ × ℕ) (adversary : WordCCA2Adversary) : Prop :=
  (∀ pk, (adversary.choose n pk).IsQueryBounded q.1) ∧
    ∀ state ct, (adversary.guess n state ct).IsQueryBounded q.2

private theorem isQueryBounded_hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (n : ℕ) (key ctK : List Bool) (req : Unit × List Bool) :
    (hybridKEMCCAHandler E ctSpace F decBound n key ctK req).IsQueryBounded 1 := by
  dsimp only [hybridKEMCCAHandler]
  split_ifs
  · exact .pure _ 1
  · have hQ : (List.take (decBound n (undelimit req.2)) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), undelimit req.2)).IsQueryBounded 1 := by
      dsimp only [ProbOracleComp.IsQueryBounded]
      rw [OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query ((), undelimit req.2)
    exact OracleComp.IsCostBounded.bind hQ (fun _ => .pure _ 0)
  · exact .pure _ 1

private theorem isQueryBounded_hybridDEMHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (sk ctK : List Bool) (req : Unit × List Bool) :
    (hybridDEMHandler E ctSpace decaps decBound n sk ctK req).IsQueryBounded 1 := by
  dsimp only [hybridDEMHandler]
  split_ifs
  · dsimp only [ProbOracleComp.IsQueryBounded]
    rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query (true, dropDelimited req.2)
  · exact .pure _ 1
  · exact .pure _ 1

/-- `hybridToKEMCCAHiddenBit` forwards at most `q.1 + q.2` KEM decapsulation queries on every
challenge input when `CCA2WithinQueries n q adversary` holds. -/
theorem isQueryBounded_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} {n : ℕ} {q : ℕ × ℕ}
    (hQ : CCA2WithinQueries n q adversary) (inp : List Bool) :
    (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary n inp).IsQueryBounded (q.1 + q.2) := by
  have hH := isQueryBounded_hybridKEMCCAHandler E ctSpace F decBound n
    (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp))
  dsimp only [hybridToKEMCCAHiddenBit, hybridToKEMCCA, hybridKEMCCAContinuation]
  have h1 := ProbOracleComp.IsQueryBounded.simulate hH (hQ.1 (undelimit inp))
  have hCont : ∀ (bit : Bool) (choice : ChoiceOut (List Bool)),
      (if ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true then
        do
        let ctD ← ProbOracleComp.sample (E.encrypt n (F n (undelimit (dropDelimited inp)))
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
        let ct := encProd encBits encBits (dropDelimited (dropDelimited inp), ctD)
        ProbOracleComp.simulate (fun req : Unit × List Bool => if (req.2 == ct) = true then pure []
          else hybridKEMCCAHandler E ctSpace F decBound n
            (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp)) req)
          (adversary.guess n (ChoiceOut.state choice) ct)
      else pure false).IsQueryBounded q.2 := by
    intro bit choice
    by_cases hc :
        ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true
    · simp only [hc, ↓reduceIte]
      have hS := ProbOracleComp.IsQueryBounded.sample
        (spec := fun _ : Unit × List Bool => List Bool)
        (E.encrypt n (F n (undelimit (dropDelimited inp)))
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
      have hG : ∀ ctD : List Bool, (ProbOracleComp.simulate
          (fun req : Unit × List Bool => if (req.2 == encProd encBits encBits
              (dropDelimited (dropDelimited inp), ctD)) = true then pure []
            else hybridKEMCCAHandler E ctSpace F decBound n
              (F n (undelimit (dropDelimited inp))) (dropDelimited (dropDelimited inp)) req)
          (adversary.guess n (ChoiceOut.state choice)
            (encProd encBits encBits (dropDelimited (dropDelimited inp), ctD)))).IsQueryBounded
          q.2 := fun ctD =>
        ProbOracleComp.IsQueryBounded.simulate
          (fun req => by split_ifs <;> [exact .pure _ 1; exact hH req]) (hQ.2 _ _)
      rw [← Nat.zero_add q.2]
      exact OracleComp.IsCostBounded.bind hS hG
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact .pure false q.2
  have hSamp := ProbOracleComp.IsQueryBounded.sample
    (spec := fun _ : Unit × List Bool => List Bool) ($ᵗ Bool)
  rw [← Nat.zero_add (q.1 + q.2)]
  refine OracleComp.IsCostBounded.bind hSamp fun bit => ?_
  rw [← Nat.add_zero (q.1 + q.2)]
  exact OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.bind h1 (hCont bit))
    (fun _ => .pure _ 0)

/-- `hybridToOneTimeCCAAdversary` makes at most `q.1 + q.2 + 1` oracle queries (up to `q.1 + q.2`
decryption queries plus `1` encryption challenge query) when `CCA2WithinQueries n q adversary`
holds. -/
theorem isQueryBounded_hybridToOneTimeCCAAdversary (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : WordCCA2Adversary} {n : ℕ} {q : ℕ × ℕ}
    (hQ : CCA2WithinQueries n q adversary) (inp : List Bool) :
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound
      adversary n inp).IsQueryBounded (q.1 + q.2 + 1) := by
  dsimp only [hybridToOneTimeCCAAdversary, hybridDEMContinuation]
  rw [← Nat.zero_add (q.1 + q.2 + 1)]
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (keyGen n))
    fun keys => ?_
  rw [← Nat.zero_add (q.1 + q.2 + 1)]
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample (encaps n keys.1))
    fun encapsulated => ?_
  have h1 := ProbOracleComp.IsQueryBounded.simulate
    (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
    (hQ.1 keys.1)
  have hRest : ∀ choice : ChoiceOut (List Bool),
      (if ((ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n) = true then
        do
        let ct ← List.take (ctBound n) <$> ProbOracleComp.query
          (false, encProd encBits encBits (ChoiceOut.msg₀ choice, ChoiceOut.msg₁ choice))
        ProbOracleComp.simulate
          (hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
          (adversary.guess n (ChoiceOut.state choice)
            (encProd encBits encBits (encapsulated.2, ct)))
      else pure false).IsQueryBounded (q.2 + 1) := by
    intro choice
    split_ifs
    · have hChal : (List.take (ctBound n) <$> ProbOracleComp.query
          (spec := fun _ : Bool × List Bool => List Bool) (false, encProd encBits encBits
            (ChoiceOut.msg₀ choice, ChoiceOut.msg₁ choice))).IsQueryBounded 1 := by
        dsimp only [ProbOracleComp.IsQueryBounded]
        rw [OracleComp.isCostBounded_map_iff]
        exact ProbOracleComp.IsQueryBounded.query _
      have h2 := fun ct : List Bool => ProbOracleComp.IsQueryBounded.simulate
        (isQueryBounded_hybridDEMHandler E ctSpace decaps decBound n keys.2 encapsulated.2)
        (hQ.2 (ChoiceOut.state choice) (encProd encBits encBits (encapsulated.2, ct)))
      rw [Nat.add_comm q.2 1]
      exact OracleComp.IsCostBounded.bind hChal h2
    · exact .pure false (q.2 + 1)
  rw [show q.1 + q.2 + 1 = q.1 + (q.2 + 1) by omega]
  exact OracleComp.IsCostBounded.bind h1 hRest

/-- Pure query-bounded concrete IND-CCA2 KEM–DEM composition theorem over
`Game.IndistinguishableWithin` (`2 * εKEM (q₁ + q₂) + εDEM (q₁ + q₂ + 1)`). -/
theorem hybridCCA_indistinguishableWithin_queries (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n q D => ∀ inp, (D n inp).IsQueryBounded q) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (fun n q D => (D n []).IsQueryBounded q) εDem) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.IndistinguishableWithin
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval)
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval)
      CCA2WithinQueries
      (fun n q => 2 * εKem n (q.1 + q.2) + εDem n (q.1 + q.2 + 1)) := by
  intro encaps' decaps' n q adversary hQ
  have hKemBd := hKem n (q.1 + q.2) (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary)
    (isQueryBounded_hybridToKEMCCAHiddenBit E ctSpace F decBound hQ)
  have hDemBd := hDem n (q.1 + q.2 + 1)
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound decBound adversary)
    (isQueryBounded_hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound decBound
      hQ [])
  have hDem0 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    false n (hct n) (hdec n)
  have hDem1 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    true n (hct n) (hdec n)
  calc
    Game.advantage (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval
      ≤ 2 * Game.advantage
          (kemCCARealGame ctSpace keyGen encaps decaps
            (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval
          (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
            (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval +
        Game.advantage
          (E.ccaOneTimeGame (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
            ctBound decBound adversary) false n).eval
          (E.ccaOneTimeGame (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
            ctBound decBound adversary) true n).eval := by
        simpa only [← hDem0, ← hDem1] using
          advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound
            adversary n (hlaw n) (hcorrect n) (hbound n)
    _ ≤ 2 * εKem n (q.1 + q.2) + εDem n (q.1 + q.2 + 1) := by
        gcongr

/-- Combined concrete `(t, q)` resource predicate for `WordCCA2Adversary` tracking oracle
runtimes and query budgets of the KEM-CCA and 1-time DEM-CCA reductions (`Game.WithinOracleTimeUpTo`
and `Game.WithinTimeAndQueries`). -/
def CCA2WithinTimeAndQueries (E : SymmetricCipher) (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (n : ℕ) (r : (ℕ × ℕ) × (ℕ × ℕ)) (adversary : WordCCA2Adversary) : Prop :=
  let (kemRes, demRes) := r
  let (tKem, qKem) := kemRes
  Game.WithinOracleTimeUpTo encBool kemInLen n tKem
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) ∧
    (∀ inp, inp.length ≤ kemInLen n →
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary n inp).IsQueryBounded qKem) ∧
    Game.WithinTimeAndQueries encBool n demRes
      (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound adversary)

/-- Lift explicit query bounds `CCA2WithinQueries` and reduction oracle runtimes `(tKem, tDem)` to
`CCA2WithinTimeAndQueries` with exact query budgets `q.1 + q.2` and `q.1 + q.2 + 1`. -/
theorem CCA2WithinTimeAndQueries.of_withinOracleTime_and_queries (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    {n tKem tDem : ℕ} {q : ℕ × ℕ} {adversary : WordCCA2Adversary}
    (hTKem : Game.WithinOracleTimeUpTo encBool kemInLen n tKem
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary))
    (hTDem : Game.WithinOracleTime encBool n tDem
      (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound decBound adversary))
    (hQ : CCA2WithinQueries n q adversary) :
    CCA2WithinTimeAndQueries E ctSpace F keyGen encaps decaps ctBound decBound kemInLen
      n ((tKem, q.1 + q.2), (tDem, q.1 + q.2 + 1)) adversary :=
  ⟨hTKem, fun inp _ => isQueryBounded_hybridToKEMCCAHiddenBit E ctSpace F decBound hQ inp,
    hTDem, isQueryBounded_hybridToOneTimeCCAAdversary E ctSpace keyGen encaps decaps ctBound
      decBound hQ []⟩

/-- Every strict-PPT `WordCCA2Adversary` admits polynomially bounded `(tKem, qKem, tDem, qDem)`
schedules satisfying `CCA2WithinTimeAndQueries`. -/
theorem exists_cca2WithinTimeAndQueries_of_isPPT (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (hkemLen : PolynomiallyBounded kemInLen)
    (hctSpace : Turing.MultiTapeTM.ComputableInPolyTime (fun p => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hF : Turing.MultiTapeTM.ComputableInPolyTime (fun p => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hKg : Probability.IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncaps : Probability.IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hDecaps : Turing.MultiTapeTM.ComputableInPolyTime (fun p => decaps p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (Turing.MultiTapeTM.encOption encBits))
    (hctBound : Turing.MultiTapeTM.ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : Turing.MultiTapeTM.ComputableInPolyTime (fun p => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT) :
    ∃ tKem qKem tDem qDem : ℕ → ℕ,
      PolynomiallyBounded tKem ∧ PolynomiallyBounded qKem ∧
      PolynomiallyBounded tDem ∧ PolynomiallyBounded qDem ∧
      ∀ n, CCA2WithinTimeAndQueries E ctSpace F keyGen encaps decaps ctBound decBound kemInLen
        n ((tKem n, qKem n), (tDem n, qDem n)) adversary := by
  have hKemPPT := isOraclePPT_hybridToKEMCCAHiddenBit E hctSpace hF hdecBound hA
  have hDemPPT := isOraclePPT_hybridToOneTimeCCAAdversary E hctSpace hKg hEncaps hDecaps hctBound
    hdecBound hA
  obtain ⟨Tkem, hTkemPb, hTkem⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hKemPPT
  obtain ⟨ck, dk, hck⟩ := hTkemPb.exists_le
  obtain ⟨Tdem, hTdemPb, hTdem⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mp hDemPPT
  obtain ⟨cd, dd, hcd⟩ := hTdemPb.exists_le
  obtain ⟨Qkem, _, hQkemPb, hQkem⟩ := hKemPPT.exists_computable_queryBound
  obtain ⟨dqk, hQkemEv⟩ := hQkemPb
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hQkemEv
  let cqk := max 1 (natMaxPrefix Qkem N)
  have hcqk : ∀ m, Qkem m ≤ cqk * (m + 1) ^ dqk := fun m => by
    rcases le_or_gt N m with hm | hm
    · have h1 : Qkem m ≤ m ^ dqk := hN m hm
      have h2 : m ^ dqk ≤ (m + 1) ^ dqk := Nat.pow_le_pow_left (Nat.le_succ m) dqk
      have h3 : (m + 1) ^ dqk ≤ cqk * (m + 1) ^ dqk :=
        Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      exact h1.trans (h2.trans h3)
    · have h1 : Qkem m ≤ natMaxPrefix Qkem N :=
        (le_natMaxPrefix Qkem m).trans (natMaxPrefix_mono hm.le)
      have h2 : cqk ≤ cqk * (m + 1) ^ dqk :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos m))
      exact h1.trans ((le_max_right _ _).trans h2)
  obtain ⟨Qdem, _, hQdemPb, hQdem⟩ := hDemPPT.exists_computable_queryBound
  let tKem : ℕ → ℕ := fun n => ck * (n + kemInLen n + 1) ^ dk
  let qKem : ℕ → ℕ := fun n => cqk * (n + kemInLen n + 1) ^ dqk
  let tDem : ℕ → ℕ := fun n => cd * (n + 1) ^ dd
  let qDem : ℕ → ℕ := fun n => Qdem n
  have hLin : PolynomiallyBounded (fun n => n + kemInLen n + 1) := by growth_poly
  have htKem : PolynomiallyBounded tKem := (PolynomiallyBounded.const ck).mul (hLin.pow dk)
  have hqKem : PolynomiallyBounded qKem := (PolynomiallyBounded.const cqk).mul (hLin.pow dqk)
  have htDem : PolynomiallyBounded tDem := by dsimp only [tDem]; growth_poly
  refine ⟨tKem, qKem, tDem, qDem, htKem, hqKem, htDem, hQdemPb, fun n => ?_⟩
  refine ⟨⟨Tkem, fun m hm => ?_, hTkem⟩, fun inp hinp => ?_,
    ⟨Tdem, fun m hm => ?_, hTdem⟩, ?_⟩
  · exact (hck (n, m)).trans (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk))
  · exact (hQkem n inp).1.mono ((hcqk (n + inp.length)).trans
      (Nat.mul_le_mul_left cqk (Nat.pow_le_pow_left (by omega) dqk)))
  · dsimp only at hm
    exact (hcd (n, m)).trans (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) dd))
  · simpa only [qDem, List.length_nil, Nat.add_zero] using (hQdem n []).1

/-- Concrete `(t, q, ε)` KEM–DEM IND-CCA2 composition theorem over `Game.IndistinguishableWithin`,
lifting concrete KEM-CCA (`Game.WithinOracleTimeUpTo` + query bound) and 1-time DEM-CCA
(`Game.WithinTimeAndQueries`) bounds to `cca2GameOn`. -/
theorem hybridCCA_indistinguishableWithin (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n r D => Game.WithinOracleTimeUpTo encBool kemInLen n r.1 D ∧
        ∀ inp, inp.length ≤ kemInLen n → (D n inp).IsQueryBounded r.2) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (Game.WithinTimeAndQueries encBool) εDem) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    Game.IndistinguishableWithin
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval)
      (fun adversary n => (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n)
        encBits keyGen (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval)
      (CCA2WithinTimeAndQueries E ctSpace F keyGen encaps' decaps' ctBound decBound kemInLen)
      (fun n r => 2 * εKem n r.1 + εDem n r.2) := by
  intro encaps' decaps' n r adversary ⟨hTKem, hQKem, hDemW⟩
  have hKemBd := hKem n r.1 (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary)
    ⟨hTKem, hQKem⟩
  have hDemBd := hDem n r.2
    (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound decBound adversary)
    hDemW
  have hDem0 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    false n (hct n) (hdec n)
  have hDem1 := eval_hybridDEMGame E ctSpace keyGen encaps' decaps' ctBound decBound adversary
    true n (hct n) (hdec n)
  calc
    Game.advantage (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n).eval
        (cca2GameOn (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n).eval
      ≤ 2 * Game.advantage
          (kemCCARealGame ctSpace keyGen encaps decaps
            (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval
          (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
            (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n).eval +
        Game.advantage
          (E.ccaOneTimeGame (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
            ctBound decBound adversary) false n).eval
          (E.ccaOneTimeGame (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
            ctBound decBound adversary) true n).eval := by
        simpa only [← hDem0, ← hDem1] using
          advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound
            adversary n (hlaw n) (hcorrect n) (hbound n)
    _ ≤ 2 * εKem n r.1 + εDem n r.2 := by
        gcongr

/-- Asymptotic `INDCCA2On` recovery from concrete KEM-CCA and 1-time DEM-CCA
`Game.IndistinguishableWithin` bounds with negligible error under polynomially bounded resource
schedules. -/
theorem hybridCCA_indcca2On_of_concrete (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ) (kemInLen : ℕ → ℕ)
    (hkemLen : PolynomiallyBounded kemInLen)
    (hctSpace : Turing.MultiTapeTM.ComputableInPolyTime (fun p => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hF : Turing.MultiTapeTM.ComputableInPolyTime (fun p => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hKg : Probability.IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hEncaps : Probability.IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hDecaps : Turing.MultiTapeTM.ComputableInPolyTime (fun p => decaps p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (Turing.MultiTapeTM.encOption encBits))
    (hctBound : Turing.MultiTapeTM.ComputableInPolyTime ctBound encUnary encUnary)
    (hdecBound : Turing.MultiTapeTM.ComputableInPolyTime (fun p => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hlaw : ∀ n, PMF.map (F n) (BitString.uniformList (keyLen n)) = (E.keyGen n).eval)
    (hcorrect : ∀ n, ∀ keys ∈ (keyGen n).eval.support,
      ∀ kc ∈ (encaps n keys.1).eval.support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ n, ∀ keys ∈ (keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : ∀ n, E.CiphertextLengthLE n (ctBound n))
    (hdec : ∀ n, ∀ k ∈ (E.keyGen n).eval.support, ∀ ct,
      (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encBits
        (E.decrypt n k ct)).length ≤ decBound n ct)
    {εKem εDem : ℕ → ℕ × ℕ → ℝ≥0}
    (hKem : Game.IndistinguishableWithin
      (fun D n => (kemCCARealGame ctSpace keyGen encaps decaps D n).eval)
      (fun D n => (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps D n).eval)
      (fun n r D => Game.WithinOracleTimeUpTo encBool kemInLen n r.1 D ∧
        ∀ inp, inp.length ≤ kemInLen n → (D n inp).IsQueryBounded r.2) εKem)
    (hDem : Game.IndistinguishableWithin
      (fun D n => (E.ccaOneTimeGame D false n).eval)
      (fun D n => (E.ccaOneTimeGame D true n).eval)
      (Game.WithinTimeAndQueries encBool) εDem)
    (hneglKem : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => εKem n (T n, Q n)))
    (hneglDem : ∀ {T Q : ℕ → ℕ}, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => εDem n (T n, Q n))) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => Option.map (F n) (decaps n sk ct)
    INDCCA2On (fun n _ m0 m1 => m0.length == n && m1.length == n) encBits encBits
      keyGen (hybridEncrypt encaps' E.encrypt) (hybridDecrypt ctSpace decaps' E.decrypt) := by
  intro encaps' decaps'
  have hEncaps' : Probability.IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps' p.1 p.2) := by
    dsimp only [encaps']
    exact hEncaps.map_with (by fun_prop)
  have hDecaps' : Turing.MultiTapeTM.ComputableInPolyTime (fun p => decaps' p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (Turing.MultiTapeTM.encOption encBits) := by
    dsimp only [decaps']
    have : (fun p : ℕ × List Bool × List Bool => Option.map (F p.1) (decaps p.1 p.2.1 p.2.2)) =
        fun p => Option.elim (decaps p.1 p.2.1 p.2.2) none (fun k => some (F p.1 k)) := by
      funext p; cases decaps p.1 p.2.1 p.2.2 <;> rfl
    rw [this]
    exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput hDecaps
      (by fun_prop) (by fun_prop)
  have hConcrete := hybridCCA_indistinguishableWithin E ctSpace keyLen F keyGen encaps decaps
    ctBound decBound kemInLen hlaw hcorrect hbound hct hdec hKem hDem
  refine Game.IndistinguishableWithin.indistinguishable
    (PolyResource := fun r : ℕ → (ℕ × ℕ) × (ℕ × ℕ) =>
      PolynomiallyBounded (fun n => (r n).1.1) ∧ PolynomiallyBounded (fun n => (r n).1.2) ∧
      PolynomiallyBounded (fun n => (r n).2.1) ∧ PolynomiallyBounded (fun n => (r n).2.2))
    hConcrete (fun adversary hAdv => ?_) (fun r ⟨htk, hqk, htd, hqd⟩ => ?_)
  · obtain ⟨tKem, qKem, tDem, qDem, htk, hqk, htd, hqd, hwt⟩ :=
      exists_cca2WithinTimeAndQueries_of_isPPT E ctSpace F keyGen encaps' decaps' ctBound
        decBound kemInLen hkemLen hctSpace hF hKg hEncaps' hDecaps' hctBound hdecBound hAdv
    exact ⟨fun n => ((tKem n, qKem n), (tDem n, qDem n)), ⟨htk, hqk, htd, hqd⟩, hwt⟩
  · exact ((hneglKem htk hqk).const_mul 2).add (hneglDem htd hqd)

end Cslib.Crypto.Encryption
