/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Amplification
public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Counting
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Almost uniform samplers give FPRAS for one-bit self-reducible families

The sampling-to-counting estimator of `Cslib.Complexity.SelfReducible.estimate` is a strict
probabilistic polynomial-time program whenever the sampler is, so for a one-bit self-reducible
witness family a fully polynomial almost uniform sampler yields a fully polynomial randomized
approximation scheme for the number of witnesses
[Jerrum, Valiant and Vazirani][JerrumValiantVazirani1986],
[Sinclair, Lecture 4, Section 4.2.1][Sinclair2025].

Each reduction step fixes one witness bit. Jerrum, Valiant and Vazirani allow a block of bits
at each step in their general self-reduction.

The estimator runs `len x` levels. Each level calls the sampler `2 N` times on the current
instance, which is no longer than `x`, with accuracy `M` in unary, where `M` and `N` are
polynomial in `len x`, `p` and `t`. Its state is the current instance with a numerator and
denominator in binary, each at most `N ^ i` after `i` levels, so every reachable state has
encoded length polynomial in that of `(x, p, t)`
(`Cslib.Probability.IsPPTOn.iterateWith_spec`).

## Main results

* `Cslib.Complexity.SelfReducible.isPPTOn_estimate`: the estimator is strict PPT.
* `Cslib.Complexity.SelfReducible.isFPRAS_of_isFPAUS`: **an FPAUS gives an FPRAS**.
* `Cslib.Complexity.SelfReducible.mem_FPRAS_of_mem_FPAUS`: the class form.

## References

* [M. R. Jerrum, L. G. Valiant, V. V. Vazirani, *Random generation of combinatorial structures from
  a uniform distribution*][JerrumValiantVazirani1986]
* [A. Sinclair, *CS294 Partition Functions*, Lecture 4, Section 4.2.1][Sinclair2025]
-/

public section

namespace Cslib.Complexity.SelfReducible

open Cslib.Probability Turing.MultiTapeTM

/-- The estimator input `(inst, prec, trials)`, with `prec` and `trials` in unary. -/
private structure EstInput (α : Type) where
  /-- Self-reducible instance `x`. -/
  inst : α
  /-- Unary precision parameter `p`. -/
  prec : ℕ
  /-- Unary failure parameter `t`. -/
  trials : ℕ

/-- Encoding of `EstInput α` matching `encProd enc (encProd encUnary encUnary)`. -/
private enc_structure encInput (α : Type) (enc : α ↪ List Bool) : EstInput α where
  inst : enc, prec : encUnary, trials : encUnary

/-- The estimator state `(inst, num, den)`, with numerator and denominator in binary. -/
private structure EstState (α : Type) where
  /-- Current reduced instance `y`. -/
  inst : α
  /-- Binary numerator `num`. -/
  num : ℕ
  /-- Binary denominator `den`. -/
  den : ℕ

/-- Encoding of `EstState α` matching `encProd enc (encProd encNat encNat)`. -/
private enc_structure encState (α : Type) (enc : α ↪ List Bool) : EstState α where
  inst : enc, num : encNat, den : encNat

variable {α : Type} {enc : α ↪ List Bool} {W : α → Finset (List Bool)}
  (R : SelfReducible enc W)

private def EstState.toTuple (s : EstState α) : State α := (s.inst, s.num, s.den)

private def EstState.ofTuple (s : State α) : EstState α := ⟨s.1, s.2.1, s.2.2⟩

private def estNext (N : ℕ) (s : EstState α) (c₀ c₁ : ℕ) : EstState α :=
  ⟨R.child s.inst (decide (c₀ < c₁)), s.num * N, s.den * max (max c₀ c₁) 1⟩

private noncomputable def estStep (S : α → ℕ → ProbComp (Option (List Bool)))
    (ℓ p t : ℕ) (s : EstState α) : ProbComp (EstState α) := do
  let c₀ ← OracleComp.countTrue (sampleCount ℓ p t)
    (startsWith false <$> S s.inst (tolerance ℓ p))
  (R.estNext (sampleCount ℓ p t) s c₀) <$> OracleComp.countTrue (sampleCount ℓ p t)
    (startsWith true <$> S s.inst (tolerance ℓ p))

private theorem estStep_eq (S : α → ℕ → ProbComp (Option (List Bool))) (ℓ p t : ℕ)
    (s : EstState α) :
    R.estStep S ℓ p t s = EstState.ofTuple <$> R.step S ℓ p t s.toTuple := by
  simp only [estStep, step, next, EstState.ofTuple, EstState.toTuple, map_bind, Functor.map_map]
  rfl

private theorem iterate_estStep_eq (S : α → ℕ → ProbComp (Option (List Bool))) (ℓ p t : ℕ) :
    ∀ (k : ℕ) (s : EstState α),
      OracleComp.iterate k (R.estStep S ℓ p t) s =
        EstState.ofTuple <$> OracleComp.iterate k (R.step S ℓ p t) s.toTuple
  | 0, _ => by simp [OracleComp.iterate, EstState.ofTuple, EstState.toTuple]
  | k + 1, s => by
    rw [OracleComp.iterate, OracleComp.iterate, iterate_estStep_eq S ℓ p t k s,
      map_bind, bind_map_left]
    congr 1
    funext s'
    exact R.estStep_eq S ℓ p t (EstState.ofTuple s')

/-! ### Deterministic parts -/

private theorem computableInPolyTime_tolerance :
    ComputableInPolyTime (fun a : EstInput α => tolerance (R.len a.inst) a.prec)
      (encInput α enc) encUnary := by
  have _ := R.len_polytime
  polytime [tolerance]

private theorem computableInPolyTime_sampleCount :
    ComputableInPolyTime (fun a : EstInput α => sampleCount (R.len a.inst) a.prec a.trials)
      (encInput α enc) encUnary := by
  have _ := R.len_polytime
  polytime [sampleCount, tolerance]

private theorem computableInPolyTime_startsWith (b : Bool) :
    ComputableInPolyTime (startsWith b) (encSilentOption encBits) encBool := by
  cases b <;> polytime [startsWith]

private theorem sampleCount_pos (ℓ p t : ℕ) : 0 < sampleCount ℓ p t := by
  unfold sampleCount tolerance
  positivity

/-! ### Probabilistic polynomial time -/

variable {S : α → ℕ → ProbComp (Option (List Bool))}

/-- The sampler call of one level, on the captured input and the current state. -/
private theorem isPPTOn_sample
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S))
    (b : Bool) :
    IsPPTOn (encProd (encInput α enc) (encState α enc)) encBool
      (fun r : EstInput α × EstState α =>
        startsWith b <$> S r.2.inst (tolerance (R.len r.1.inst) r.1.prec)) := by
  have _ := R.computableInPolyTime_tolerance
  exact (hS.preprocess (by polytime : ComputableInPolyTime
      (fun r : EstInput α × EstState α => (r.2.inst, tolerance (R.len r.1.inst) r.1.prec))
      (encProd (encInput α enc) (encState α enc)) (encProd enc encUnary))).map
    (computableInPolyTime_startsWith b)

/-- One level of the estimator is strict PPT on the captured input and the current state. -/
private theorem isPPTOn_step
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encProd (encInput α enc) (encState α enc)) (encState α enc)
      (fun r : EstInput α × EstState α =>
        R.estStep S (R.len r.1.inst) r.1.prec r.1.trials r.2) := by
  have hsc := R.computableInPolyTime_sampleCount
  have hN : ComputableInPolyTime
      (fun r : EstInput α × EstState α => sampleCount (R.len r.1.inst) r.1.prec r.1.trials)
      (encProd (encInput α enc) (encState α enc)) encUnary := by realize_ppt
  exact IsPPTOn.bind_with (IsPPTOn.countTrue (R.isPPTOn_sample hS false) hN)
    (IsPPTOn.map_with ((IsPPTOn.countTrue (R.isPPTOn_sample hS true) hN).preprocess (.fst _ _))
      (by realize_ppt [estNext]))

private theorem isPPTOn_estimate_struct
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encInput α enc) (encProd encNat encNat)
      (fun a : EstInput α => R.estimate S a.inst a.prec a.trials) := by
  set N : EstInput α → ℕ := fun a => sampleCount (R.len a.inst) a.prec a.trials with hN_def
  have _ := R.len_polytime
  have _ := R.computableInPolyTime_sampleCount
  have hpowc : ComputableInPolyTime (fun a : EstInput α => N a ^ R.len a.inst) (encInput α enc)
      encNat := by polytime [N]
  have hloop := IsPPTOn.iterateWith_spec (input := encInput α enc)
    (stateEncoding := encState α enc)
    (step := fun a => R.estStep S (R.len a.inst) a.prec a.trials)
    (by polytime : ComputableInPolyTime (fun a : EstInput α => R.len a.inst)
      (encInput α enc) encUnary)
    (by polytime : ComputableInPolyTime (fun a : EstInput α => (⟨a.inst, 1, 1⟩ : EstState α))
      (encInput α enc) (encState α enc))
    (R.isPPTOn_step hS)
    (fun a i s => R.len s.inst + i = R.len a.inst ∧ (enc s.inst).length ≤ (enc a.inst).length ∧
      s.num ≤ N a ^ i ∧ s.den ≤ N a ^ i)
    (fun _ => ⟨by simp, le_rfl, by simp, by simp⟩)
    (fun a i s _ ⟨hlen, henc, hnum, hden⟩ _ hs' => by
      rw [R.estStep_eq, ProbComp.eval_map, PMF.mem_support_map_iff] at hs'
      obtain ⟨s₀, hs₀, rfl⟩ := hs'
      obtain ⟨c₀, c₁, hc₀, hc₁, rfl⟩ := R.mem_support_step hs₀
      have hpos : 0 < R.len s.inst := by omega
      simp only [EstState.ofTuple, EstState.toTuple, next, pow_succ, R.len_child s.inst hpos]
      exact ⟨by omega, (R.length_child_le s.inst hpos _).trans henc, Nat.mul_le_mul hnum le_rfl,
        Nat.mul_le_mul hden (max_le (max_le hc₀ hc₁) (sampleCount_pos _ _ _))⟩)
    (by growth_poly : PolyBounded (fun a => (encInput α enc a).length)
      (fun a => 3 * (encInput α enc a).length + 4 * (encNat (N a ^ R.len a.inst)).length + 2))
    (fun a i s hi ⟨_, henc, hnum, hden⟩ => by
      have hmono : N a ^ i ≤ N a ^ R.len a.inst :=
        Nat.pow_le_pow_right (sampleCount_pos _ _ _) hi
      have h1 := length_encNat_mono (hnum.trans hmono)
      have h2 := length_encNat_mono (hden.trans hmono)
      enc_len [encInput_apply, encState_apply])
  have hmap : IsPPTOn (encInput α enc) (encProd encNat encNat)
      (fun a : EstInput α =>
        (fun s : EstState α => (if [] ∈ W s.inst then s.num else 0, s.den)) <$>
          OracleComp.iterate (R.len a.inst) (R.estStep S (R.len a.inst) a.prec a.trials)
            ⟨a.inst, 1, 1⟩) := by
    refine hloop.1.map ?_
    have _ := R.nil_mem_polytime
    rw [show (fun s : EstState α => (if [] ∈ W s.inst then s.num else 0, s.den)) =
      fun s => (if decide ([] ∈ W s.inst) = true then s.num else 0, s.den) by simp]
    polytime
  convert hmap using 1
  funext a
  simp only [estimate, R.iterate_estStep_eq, Functor.map_map, EstState.ofTuple, EstState.toTuple]
  rfl

/-- **The sampling-to-counting estimator is strict PPT** on the instance and the unary parameters
`p` and `t`, with the estimate written in binary. The state invariant: after `i` levels the
current instance is no longer than `x`, and the numerator and denominator are at most `N ^ i`. -/
theorem isPPTOn_estimate
    (hS : IsPPTOn (encProd enc encUnary) (encSilentOption encBits) (Function.uncurry S)) :
    IsPPTOn (encProd enc (encProd encUnary encUnary)) (encProd encNat encNat)
      (Function.uncurry fun x => Function.uncurry (R.estimate S x)) :=
  (R.isPPTOn_estimate_struct hS).preprocess
    (by polytime : ComputableInPolyTime
      (fun a : α × ℕ × ℕ => (⟨a.1, a.2.1, a.2.2⟩ : EstInput α))
      (encProd enc (encProd encUnary encUnary)) (encInput α enc))

/-- **An almost uniform sampler gives an approximate counter**: for a one-bit self-reducible
witness family, a fully polynomial almost uniform sampler `S` yields a fully polynomial randomized
approximation scheme for the number of witnesses. The estimator uses bounded retries to handle
explicit generator failures as in [JerrumValiantVazirani1986, Theorem 6.4]. -/
theorem isFPRAS_of_isFPAUS (hS : IsFPAUS enc W S) :
    IsFPRAS enc (fun x => (W x).card) (R.estimate (retrySampler S)) :=
  ⟨R.isPPTOn_estimate hS.isPPTOn_retrySampler,
    fun x _ t hp => R.approxWithin_estimate hS.closeTo_retrySampler x hp t⟩

include R in
/-- **The class form**: a one-bit self-reducible witness family with a fully polynomial almost
uniform sampler has a fully polynomial randomized approximation scheme for its witness counts. -/
theorem mem_FPRAS_of_mem_FPAUS (hW : W ∈ FPAUS enc) : (fun x => (W x).card) ∈ FPRAS enc :=
  let ⟨S, hS⟩ := hW
  ⟨R.estimate (retrySampler S), R.isFPRAS_of_isFPAUS hS⟩

end Cslib.Complexity.SelfReducible
