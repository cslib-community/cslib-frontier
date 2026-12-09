/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional `DSPACE(n)` lower bounds against uniform `{NOT, AND, OR, XOR}` circuits

Following [SibgatullinWilliams2026] and [Shalunov2025], combining the
`O(√(g log g) + log |enc|)`-space evaluator for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits
(`Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_eval_unboundedXorCircuit`) with
space-bounded composition (`ComputableInTimeAndSpace.comp_space`) and configuration-counting time
bounds (`ComputableInTimeAndSpace.exists_time_two_pow`) proves that any language decided by a
`u(n)`-space-uniform family of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate
count `s(n)` (`∀ᶠ n in atTop, (C n).size ≤ s n`) — with **no** bound on gate fan-ins or total wire
count — belongs to
`DSPACE encBits (fun n => u n + √(s n · (⌊log₂ (s n)⌋ + 1)) + ⌊log₂ n⌋ + 1)`
(`SpaceUniformUnboundedXorSize_subset_DSPACE`).

Together with the deterministic space hierarchy theorem (`Cslib.Complexity.DSPACE_ssubset_DSPACE`,
[Stearns, Hartmanis and Lewis][StearnsHartmanisLewis1965]) and the budgeted space diagonalization
(`Cslib.Complexity.spaceDiagonal`), this yields unconditional separations of linear deterministic
space `DSPACE(n)` from `o(n)`-space-uniform (and in particular `L`-uniform) unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits of eventual size `n² / (⌊log₂ n⌋ + 1)²` and `⌊n ^ (2 - ε)⌋₊` for
every `ε > 0`, witnessed explicitly by `{x | spaceDiagonal (fun n => 4 * n) x = true}`.

## Source → Lean mapping

* **Uniform circuit classes**: `SpaceUniformUnboundedXorSize u s` formalizes languages decided by
  single-output `Circuit Unbounded.extSignature n 1` families under
  `Unbounded.extInterpretation (modGate 2)` of eventual gate count
  `∀ᶠ n in atTop, (C n).size ≤ s n` whose binary encoding
  `encUnary n ↦ Unbounded.encExtCircuit 1 ⟨n, C n⟩` is generated on a deterministic `MultiTapeTM`
  in space `O(u n)` (with no fan-in or wire-count bound); `LUniformUnboundedXorSize s` specializes
  to `ComputableInLogSpace` generators. Requiring `∀ᶠ n in atTop, (C n).size ≤ s n` (rather than a
  pointwise bound at `n = 0`, where `Wire 0 0` is uninhabited so every `0`-input circuit has size at
  least `1`) ensures bounds with `s 0 = 0` do not collapse the classes to `∅`, and makes
  non-membership assert the genuine infinitely-often lower bound
  `∃ᶠ n in atTop, s n < (C n).size`.
* **Uniform space simulation**: `SpaceUniformUnboundedXorSize_subset_DSPACE` and
  `LUniformUnboundedXorSize_subset_DSPACE` lift `computableInSpace_eval_unboundedXorCircuit` to
  `DSPACE encBits`.
* **Unconditional `DSPACE` separations & explicit diagonal witness**:
  `SpaceUniformUnboundedXorSize_ssubset_DSPACE`,
  `SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`,
  `LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`, and
  `setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_sq_div_log2_sq` (and its
  `rpow_sub` / `L`-uniform variants), combining the simulation with
  `Cslib.Complexity.DSPACE_ssubset_DSPACE` and `Cslib.Complexity.spaceDiagonal`.
* **Scope**: uniformity is explicit full-circuit generation in space `O(u n)`
  (`encUnary n ↦ Unbounded.encExtCircuit 1 ⟨n, C n⟩`) rather than `DLOGTIME` direct-connection
  uniformity; the gate basis is unbounded-fan-in `{NOT, AND, OR, XOR}` with arbitrary fan-in and
  wire count.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize`:
  `u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count `s`.
* `Cslib.Complexity.UnboundedCircuitSpace.LUniformUnboundedXorSize`:
  logspace-uniform (`ComputableInLogSpace`) unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of
  eventual gate count `s`.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_subset_DSPACE`:
  `SpaceUniformUnboundedXorSize u s ⊆ DSPACE encBits (u + √(s log s) + log n + 1)`.
* `Cslib.Complexity.UnboundedCircuitSpace.LUniformUnboundedXorSize_subset_DSPACE`:
  `LUniformUnboundedXorSize s ⊆ DSPACE encBits (√(s log s) + log n + 1)`.
* `Cslib.Complexity.UnboundedCircuitSpace.SpaceUniformUnboundedXorSize_ssubset_DSPACE`:
  general space-constructible `S` separation.
* `SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`:
  `DSPACE(n)` strictly contains `o(n)`-space-uniform `{NOT, AND, OR, XOR}` circuits of eventual
  size `n² / (⌊log₂ n⌋ + 1)²` and `⌊n ^ (2 - ε)⌋₊`.
* `LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id`,
  `LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id`:
  `L`-uniform linear-space circuit lower bounds.
* `setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_sq_div_log2_sq`:
  explicit diagonal separating language in `DSPACE(n)`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM Filter

/-! ### 1. Uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuit classes -/

/-- **`u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count
`s`**: languages `L : Language Bool` decided by a family of single-output unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits `C n` satisfying `∀ᶠ n in atTop, (C n).size ≤ s n` whose binary
description `1^n ↦ ⟨n, C n⟩` (from `encUnary` to `Unbounded.encExtCircuit 1`) is computable by a
deterministic multitape Turing machine in space `O(u n)` (with no bound on gate fan-ins or total
wire count). The eventual size bound prevents size functions with `s 0 = 0` from collapsing the
class to `∅`, so non-membership asserts the genuine infinitely-often lower bound
`∃ᶠ n in atTop, s n < (C n).size`. -/
@[expose] def SpaceUniformUnboundedXorSize (u s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (c₁ c₂ : ℕ) (t : ℕ → ℕ),
    ComputableInTimeAndSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) t (fun n => c₁ * u n + c₂) ∧
    (∀ n, (C n).Computes (Unbounded.extInterpretation (modGate 2)) (single (L.slice n))) ∧
    ∀ᶠ n in atTop, (C n).size ≤ s n}

/-- **`L`-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count `s`**:
languages decided by a logspace-uniform (`ComputableInLogSpace`) family of single-output
unbounded-fan-in `{NOT, AND, OR, XOR}` circuits satisfying `∀ᶠ n in atTop, (C n).size ≤ s n`. -/
@[expose] def LUniformUnboundedXorSize (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1),
    ComputableInLogSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) ∧
    (∀ n, (C n).Computes (Unbounded.extInterpretation (modGate 2)) (single (L.slice n))) ∧
    ∀ᶠ n in atTop, (C n).size ≤ s n}

/-- Every `L`-uniform circuit family is `(⌊log₂ n⌋ + 1)`-space-uniform. -/
theorem LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize (s : ℕ → ℕ) :
    LUniformUnboundedXorSize s ⊆ SpaceUniformUnboundedXorSize (fun n => Nat.log2 n + 1) s := by
  rintro L ⟨C, ⟨t, c, hgen⟩, hC, hsize⟩
  refine ⟨C, c, 0, t, hgen.mono (fun _ => le_rfl) fun n => ?_, hC, hsize⟩
  simp only [encUnary_apply, List.length_replicate, Nat.add_zero, le_rfl]

/-- `SpaceUniformUnboundedXorSize` is monotone in both the uniformity space and gate count. -/
theorem SpaceUniformUnboundedXorSize_mono {u₁ u₂ s₁ s₂ : ℕ → ℕ}
    (hu : ∀ n, u₁ n ≤ u₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    SpaceUniformUnboundedXorSize u₁ s₁ ⊆ SpaceUniformUnboundedXorSize u₂ s₂ := by
  rintro L ⟨C, c₁, c₂, t, hgen, hC, hsize⟩
  exact ⟨C, c₁, c₂, t,
    hgen.mono (fun _ => le_rfl) fun n => Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (hu n)) c₂,
    hC, hsize.mono fun n hn => hn.trans (hs n)⟩

/-! ### 2. Space-bounded simulation of uniform `{NOT, AND, OR, XOR}` circuits -/

private theorem log2_output_le_of_space {f : ℕ → Σ n, Circuit Unbounded.extSignature n 1}
    {t s : ℕ → ℕ}
    (hf : ComputableInTimeAndSpace f encUnary (Unbounded.encExtCircuit 1) t s) :
    ∃ K, ∀ n, Nat.log2 ((Unbounded.encExtCircuit 1 (f n)).length + 1) ≤
      K * (s n + Nat.log2 n + 1) := by
  have hf' : ComputableInTimeAndSpace f encUnary (Unbounded.encExtCircuit 1) t
      (fun n => s (encUnary n).length) :=
    hf.mono (fun _ => le_rfl) fun n => by simp
  obtain ⟨c, k, State, hfin, tm, htm⟩ := hf'.exists_time_two_pow
  refine ⟨c + Nat.log2 (c + 1) + 4, fun n => ?_⟩
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt_of_runsInTime (htm n).2.1
  have hout_le : (Unbounded.encExtCircuit 1 (f n)).length ≤
      (n + 2) * c * 2 ^ (c * s n) := by
    rw [← output_haltsAt (htm n).1 hu]
    refine (tm.length_output_runFrom_le _ u).trans ?_
    simpa only [_root_.Turing.MultiTapeNTM.initCfg, Cfg.init, List.length_nil, Nat.zero_add,
      encUnary_apply, List.length_replicate] using hu_le
  have hlt1 : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
    have := Nat.lt_log2_self (n := n)
    rw [pow_succ']
    omega
  have hlt2 : c + 1 ≤ 2 ^ (Nat.log2 (c + 1) + 1) := (Nat.lt_log2_self (n := c + 1)).le
  have hprod : (Unbounded.encExtCircuit 1 (f n)).length + 1 <
      2 ^ (Nat.log2 n + 2 + (Nat.log2 (c + 1) + 1) + c * s n + 1) := by
    have h1 : (n + 2) * c * 2 ^ (c * s n) + 1 ≤
        (2 ^ (Nat.log2 n + 2) * 2 ^ (Nat.log2 (c + 1) + 1)) * 2 ^ (c * s n) := by
      have hmul := Nat.mul_le_mul hlt1 (show c ≤ 2 ^ (Nat.log2 (c + 1) + 1) by omega)
      have hmul2 := Nat.mul_le_mul_right (2 ^ (c * s n)) hmul
      have hpos : 1 ≤ 2 ^ (c * s n) := Nat.one_le_two_pow
      have hpos2 : 1 ≤ 2 ^ (Nat.log2 n + 2) := Nat.one_le_two_pow
      have hgap : (n + 2) * c + 1 ≤ (n + 2) * (c + 1) := by nlinarith
      have hmul3 := Nat.mul_le_mul hlt1 hlt2
      have hmul4 := Nat.mul_le_mul_right (2 ^ (c * s n)) (hgap.trans hmul3)
      nlinarith
    have hpow : (2 ^ (Nat.log2 n + 2) * 2 ^ (Nat.log2 (c + 1) + 1)) * 2 ^ (c * s n) =
        2 ^ (Nat.log2 n + 2 + (Nat.log2 (c + 1) + 1) + c * s n) := by
      rw [← pow_add, ← pow_add]
    have hlt := Nat.pow_lt_pow_right Nat.one_lt_two
      (Nat.lt_succ_self (Nat.log2 n + 2 + (Nat.log2 (c + 1) + 1) + c * s n))
    omega
  have hlog_lt := (Nat.log2_lt (Nat.succ_ne_zero _)).mpr hprod
  nlinarith

/-- Space-bounded instance formatter: given a `u`-space generator for a circuit family `C`, formats
each input `x` into `⟨x.length, C x.length, fun i => x[i.val]⟩` in space `O(u |x| + log |x| + 1)`
and returns a linear upper bound `K_mid` on the log-length of the encoded circuit instance. -/
private theorem computableInBigO_unboundedXorInstance {u : ℕ → ℕ}
    {C : ∀ n, Circuit Unbounded.extSignature n 1} {c₁ c₂ : ℕ} {tgen : ℕ → ℕ}
    (hgen : ComputableInTimeAndSpace
      (fun n => (⟨n, C n⟩ : Σ n, Circuit Unbounded.extSignature n 1))
      encUnary (Unbounded.encExtCircuit 1) tgen (fun n => c₁ * u n + c₂)) :
    let inst : List Bool → Σ n, Circuit Unbounded.extSignature n 1 × BitString n :=
      fun x => ⟨x.length, C x.length, fun i => x[i.val]⟩
    ∃ (tInst : List Bool → ℕ) (cInst K_mid : ℕ),
      ComputableInTimeAndSpace inst encBits encUnboundedXorCircuitValue tInst
        (fun x => cInst * (u x.length + Nat.log2 x.length + 1 + (Nat.log2 x.length + 1) + 1)) ∧
      (∀ x, Nat.log2 (encUnboundedXorCircuitValue (inst x)).length ≤
        (K_mid + 4) * (u x.length + Nat.log2 x.length + 1)) ∧
      (∀ x, (encNat ((encUnboundedXorCircuitValue (inst x)).length + 1)).length ≤
        (K_mid + 7) * (u x.length + Nat.log2 x.length + 1)) := by
  intro inst
  let gen : ℕ → Σ n, Circuit Unbounded.extSignature n 1 := fun n => ⟨n, C n⟩
  obtain ⟨Klen, hKlen⟩ := log2_output_le_of_space hgen
  obtain ⟨tlen, clen, hlen⟩ := ComputableInLogSpace.bitsLength
  obtain ⟨cA, hcirc⟩ := hlen.comp_space hgen
  have hframeT : ComputableInTimeAndSpace
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => Unbounded.encExtCircuit 1 c)
      (Unbounded.encExtCircuit 1) (encDelimited encBits) _ (fun _ => 0) :=
    Encodings.frameT.computableInTimeAndSpace fun c => by
      rw [encDelimited_apply, encBits_apply, Encodings.frameT_run]
  obtain ⟨cB, hframed⟩ := hcirc.comp_space hframeT
  have hinst_enc (x : List Bool) :
      encUnboundedXorCircuitValue (inst x) =
        encDelimited encBits (Unbounded.encExtCircuit 1 (gen x.length)) ++ encBits x := by
    simp only [inst, gen, encUnboundedXorCircuitValue_apply, encProd_apply, encDelimited_apply,
      encBits_apply]
    congr 1
    exact List.ofFn_getElem
  set K_mid := Klen * (c₁ + c₂ + 1) + 2
  have hm_log (x : List Bool) :
      Nat.log2 ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1) ≤
        Klen * ((c₁ + c₂ + 1) * (u x.length + Nat.log2 x.length + 1)) :=
    (hKlen x.length).trans (Nat.mul_le_mul_left Klen (by nlinarith))
  have hlog_circ (x : List Bool) :
      (encNat ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1)).length ≤
        K_mid * (u x.length + Nat.log2 x.length + 1) := by
    have h3 : (encNat ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1)).length ≤
        Nat.log2 ((Unbounded.encExtCircuit 1 (gen x.length)).length + 1) + 2 :=
      length_encNat_le_log2_add_two (Nat.le_succ _)
    have := hm_log x
    dsimp only [K_mid]
    nlinarith
  set K_fr := cB * (cA * (clen + c₁ + c₂ + 5) + K_mid + 4)
  obtain ⟨tfr, hframed_clean⟩ : ∃ tfr, ComputableInTimeAndSpace
      (fun x : List Bool => Unbounded.encExtCircuit 1 (gen x.length))
      encBits (encDelimited encBits) tfr
      (fun x => K_fr * (u x.length + Nat.log2 x.length + 1)) := by
    refine ⟨_, hframed.mono (fun _ => le_rfl) fun x => ?_⟩
    have hx : (encNat (x.length + 1)).length ≤ Nat.log2 x.length + 2 :=
      length_encNat_le_log2_add_two le_rfl
    have hc := hlog_circ x
    dsimp only [Function.comp_apply, encBits_apply, encUnary_apply, K_fr]
    rw [List.length_replicate, Nat.mul_assoc]
    refine Nat.mul_le_mul_left cB ?_
    have hmul := Nat.mul_le_mul_left cA
      (show clen * (Nat.log2 x.length + 1) + (c₁ * u x.length + c₂) +
          (encNat (x.length + 1)).length + (encNat (x.length + 1)).length + 1 ≤
          (clen + c₁ + c₂ + 5) * (u x.length + Nat.log2 x.length + 1) by nlinarith)
    nlinarith
  have hframed_bigO : ComputableInBigO
      (fun x : List Bool => Unbounded.encExtCircuit 1 (gen x.length))
      encBits (encDelimited encBits) tfr (fun x => u x.length + Nat.log2 x.length + 1) :=
    ComputableInBigO.of_bounds hframed_clean (.refl _) (.of_le_linear K_fr 0 fun _ => by omega)
  obtain ⟨tid, cid, hid_c⟩ := ComputableInLogSpace.id (encIn := encBits)
  have hid_bigO : ComputableInBigO (fun x : List Bool => x) encBits encBits tid
      (fun x => Nat.log2 x.length + 1) :=
    ComputableInBigO.of_bounds hid_c (.refl tid) (.of_le_linear cid 0 fun _ => by simp)
  obtain ⟨cInst, hinst_comp⟩ := hframed_bigO.append hid_bigO hinst_enc
  have hlog_inst (x : List Bool) :
      Nat.log2 (encUnboundedXorCircuitValue (inst x)).length ≤
        (K_mid + 4) * (u x.length + Nat.log2 x.length + 1) := by
    have hlen_eq : (encUnboundedXorCircuitValue (inst x)).length =
        2 * (Unbounded.encExtCircuit 1 (gen x.length)).length + 1 + x.length := by
      simp only [hinst_enc, List.length_append, encDelimited_apply, length_delimit, encBits_apply]
    set m := (Unbounded.encExtCircuit 1 (gen x.length)).length + 1
    have h1 : 2 ^ (Nat.log2 m + 1) ≤ 2 ^ (Nat.log2 m + Nat.log2 x.length + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ^ (Nat.log2 x.length + 1) ≤ 2 ^ (Nat.log2 m + Nat.log2 x.length + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have hlt_pow : (encUnboundedXorCircuitValue (inst x)).length <
        2 ^ (Nat.log2 m + Nat.log2 x.length + 4) := by
      have h8 : 2 ^ (Nat.log2 m + Nat.log2 x.length + 4) =
          8 * 2 ^ (Nat.log2 m + Nat.log2 x.length + 1) := by
        rw [show Nat.log2 m + Nat.log2 x.length + 4 =
          (Nat.log2 m + Nat.log2 x.length + 1) + 3 by omega, pow_add]
        ring
      have hm_lt : (Unbounded.encExtCircuit 1 (gen x.length)).length + 1 < 2 ^ (Nat.log2 m + 1) :=
        Nat.lt_log2_self
      have hx_lt : x.length < 2 ^ (Nat.log2 x.length + 1) := Nat.lt_log2_self
      omega
    have hlog_lt : Nat.log2 (encUnboundedXorCircuitValue (inst x)).length ≤
        Nat.log2 m + Nat.log2 x.length + 3 :=
      Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr hlt_pow)
    have := hm_log x
    dsimp only [K_mid]
    nlinarith
  refine ⟨_, cInst, K_mid, hinst_comp, hlog_inst, fun x => ?_⟩
  have h2 : (encNat ((encUnboundedXorCircuitValue (inst x)).length + 1)).length ≤
      Nat.log2 (encUnboundedXorCircuitValue (inst x)).length + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have := hlog_inst x
  nlinarith

/-- **Core uniform simulation** (following [SibgatullinWilliams2026] and [Shalunov2025]): every
`u`-space-uniform family of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of eventual gate count
`s` (`∀ᶠ n in atTop, (C n).size ≤ s n`) is decided in deterministic space
`O(u n + √(s n · (⌊log₂ (s n)⌋ + 1)) + ⌊log₂ n⌋ + 1)` with no restriction on gate fan-ins or wire
count. -/
theorem SpaceUniformUnboundedXorSize_subset_DSPACE (u s : ℕ → ℕ) :
    SpaceUniformUnboundedXorSize u s ⊆
      DSPACE encBits
        (fun n => u n + Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n + 1) := by
  rintro L ⟨C, c₁, c₂, tgen, hgen, hC, hsize⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsize
  let inst (x : List Bool) : Σ n, Circuit Unbounded.extSignature n 1 × BitString n :=
    ⟨x.length, C x.length, fun i => x[i.val]⟩
  obtain ⟨tInst, cInst, K_mid, hinst_comp, hlog_inst, hlog_inst_enc⟩ :=
    computableInBigO_unboundedXorInstance hgen
  obtain ⟨tEval, cEval, hEval⟩ := computableInSpace_eval_unboundedXorCircuit
  obtain ⟨cComp, hAll⟩ := hinst_comp.comp_space hEval
  have hfn_eq (x : List Bool) :
      ((fun z : Σ n, Circuit Unbounded.extSignature n 1 × BitString n =>
        z.2.1.eval (Unbounded.extInterpretation (modGate 2)) z.2.2 0) ∘ inst) x =
        indicator L x := by
    have hcomp := congrFun (hC x.length (fun i : Fin x.length => x[i.val])) 0
    simp only [Function.comp_apply, inst, single, Language.slice] at hcomp ⊢
    rw [hcomp, List.ofFn_getElem, Bool.eq_iff_iff]
    simp only [indicator, decide_eq_true_eq]
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => h⟩
    · exact ⟨fun hx => absurd hx h, False.elim⟩
  set M := (Finset.range N).sup (fun n => (C n).size)
  set S_M := Nat.sqrt (M * (Nat.log2 M + 1))
  set Ctot := cComp * (3 * cInst + cEval * (K_mid + S_M + 7) + K_mid + 12)
  have hAll_ex : ∃ tAll, ComputableInTimeAndSpace
      ((fun z : Σ n, Circuit Unbounded.extSignature n 1 × BitString n =>
        z.2.1.eval (Unbounded.extInterpretation (modGate 2)) z.2.2 0) ∘ inst)
      encBits encBool tAll
      (fun x => Ctot * (u x.length + Nat.sqrt (s x.length * (Nat.log2 (s x.length) + 1)) +
        Nat.log2 x.length + 1) + Ctot) := by
    refine ⟨_, hAll.mono (fun _ => le_rfl) fun x => ?_⟩
    have hsqrt_le : Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1)) ≤
        Nat.sqrt (s x.length * (Nat.log2 (s x.length) + 1)) + S_M := by
      have hmono {a b : ℕ} (hab : a ≤ b) :
          Nat.sqrt (a * (Nat.log2 a + 1)) ≤ Nat.sqrt (b * (Nat.log2 b + 1)) :=
        Nat.sqrt_le_sqrt (Nat.mul_le_mul hab (Nat.add_le_add_right
          (by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right hab) 1))
      by_cases hge : N ≤ x.length
      · exact (hmono (hN x.length hge)).trans (Nat.le_add_right _ _)
      · exact (hmono (Finset.le_sup (f := fun m => (C m).size)
          (Finset.mem_range.mpr (by omega)))).trans (Nat.le_add_left _ _)
    have hl1 : (encNat (x.length + 1)).length ≤ Nat.log2 x.length + 2 :=
      length_encNat_le_log2_add_two le_rfl
    have hl2 := hlog_inst x
    have hl3 := hlog_inst_enc x
    set R := u x.length + Nat.sqrt (s x.length * (Nat.log2 (s x.length) + 1)) +
      Nat.log2 x.length + 1
    have h1m := Nat.mul_le_mul_left cInst
      (show u x.length + Nat.log2 x.length + 1 + (Nat.log2 x.length + 1) + 1 ≤ 3 * R by
        dsimp only [R]; omega)
    have h2m := Nat.mul_le_mul_left cEval
      (show Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1)) +
          Nat.log2 (encUnboundedXorCircuitValue (inst x)).length + 1 ≤ (K_mid + S_M + 7) * R by
        dsimp only [R]; nlinarith)
    have hsum :
        cInst * (u x.length + Nat.log2 x.length + 1 + (Nat.log2 x.length + 1) + 1) +
        cEval * (Nat.sqrt ((C x.length).size * (Nat.log2 (C x.length).size + 1)) +
          Nat.log2 (encUnboundedXorCircuitValue (inst x)).length + 1) +
        (encNat (x.length + 1)).length +
        (encNat ((encUnboundedXorCircuitValue (inst x)).length + 1)).length + 1 ≤
        (3 * cInst + cEval * (K_mid + S_M + 7) + K_mid + 12) * R := by
      dsimp only [R] at h1m h2m ⊢
      nlinarith
    have htot := Nat.mul_le_mul_left cComp hsum
    dsimp only [inst, encBits_apply, Ctot, R] at htot ⊢
    exact htot.trans (by rw [← Nat.mul_assoc]; exact Nat.le_add_right _ _)
  obtain ⟨tAll, kF, QF, hfinF, tmF, htmF⟩ := hAll_ex
  refine mem_DSPACE_iff.mpr ⟨Ctot, Ctot, tAll, kF, QF, hfinF, tmF, fun x => ?_⟩
  have hx := htmF x
  exact ⟨by rw [← hfn_eq x]; exact hx.1, hx.2.1, hx.2.2⟩

/-- **`L`-uniform corollary**: any language decided by an `L`-uniform family of unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits of eventual gate count `s n` (`∀ᶠ n in atTop, (C n).size ≤ s n`)
belongs to `DSPACE encBits (fun n => Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n + 1)`. -/
theorem LUniformUnboundedXorSize_subset_DSPACE (s : ℕ → ℕ) :
    LUniformUnboundedXorSize s ⊆
      DSPACE encBits (fun n => Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n + 1) := by
  refine (LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize s).trans ?_
  refine (SpaceUniformUnboundedXorSize_subset_DSPACE _ s).trans ?_
  exact DSPACE_mono_of_le_mul_add (C := 3) fun n => by omega

/-! ### 3. Unconditional `DSPACE` uniform circuit lower bounds -/

private theorem eventually_combined_dom {u s S : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    ∀ c, ∀ᶠ n in atTop,
      c * (u n + Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + Nat.log2 n + 1) + c ≤ S n := by
  intro c
  filter_upwards [hu (4 * c + 1), hs (2 * (4 * c + 1) ^ 2), hlog (4 * c + 1)] with n h1 h2 h3
  have hsqrt : (4 * c + 1) * Nat.sqrt (s n * (Nat.log2 (s n) + 1)) + (4 * c + 1) ≤ S n := by
    refine (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp ?_
    have hsq : Nat.sqrt (s n * (Nat.log2 (s n) + 1)) ^ 2 ≤ s n * (Nat.log2 (s n) + 1) := by
      simpa only [sq] using Nat.sqrt_le _
    have hmul := Nat.mul_le_mul_left (2 * (4 * c + 1) ^ 2) hsq
    rcases le_total ((4 * c + 1) * Nat.sqrt (s n * (Nat.log2 (s n) + 1))) (4 * c + 1) with
      hle | hle <;> nlinarith
  nlinarith

/-- **General space-constructible uniform `{NOT, AND, OR, XOR}` circuit lower bound**:
for any space-constructible `S` with `⌊log₂ n⌋ = o(S n)`, any uniformity space `u = o(S)`, and
any gate bound `s` with `s(n) · (⌊log₂ (s n)⌋ + 1) = o(S(n)²)`, `DSPACE(S)` strictly contains
`SpaceUniformUnboundedXorSize u s`. -/
theorem SpaceUniformUnboundedXorSize_ssubset_DSPACE {u s S : ℕ → ℕ}
    (hS : SpaceConstructible S)
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    SpaceUniformUnboundedXorSize u s ⊂ DSPACE encBits S := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog 1)
  have hS' : SpaceConstructible (fun n => S n + Nat.log2 N) :=
    hS.add (spaceConstructible_const (Nat.log2 N))
  have hlog' : ∀ n, Nat.log2 n ≤ S n + Nat.log2 N := fun n => by
    rcases le_or_gt N n with hn | hn
    · have := hN n hn; omega
    · rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact (Nat.log_mono_right hn.le).trans (Nat.le_add_left _ _)
  have hEq : DSPACE encBits (fun n => S n + Nat.log2 N) = DSPACE encBits S :=
    Set.Subset.antisymm
      (DSPACE_mono_of_le_mul_add (C := 1 + Nat.log2 N) fun n => by
        nlinarith [Nat.zero_le (S n * Nat.log2 N)])
      (DSPACE_mono fun n => Nat.le_add_right _ _)
  exact (SpaceUniformUnboundedXorSize_subset_DSPACE u s).trans_ssubset
    (lt_of_lt_of_eq (DSPACE_ssubset_DSPACE hS' hlog' fun c =>
      (eventually_combined_dom hu hlog hs c).mono fun _ h => h.trans (Nat.le_add_right _ _)) hEq)

/-- **Explicit separating diagonal witness** for uniform `{NOT, AND, OR, XOR}` circuits. -/
theorem setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize {u s S : ℕ → ℕ}
    (hlog_le : ∀ n, Nat.log2 n ≤ S n)
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ S n)
    (hlog : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ S n)
    (hs : ∀ c, ∀ᶠ n in atTop, c * (s n * (Nat.log2 (s n) + 1)) + c ≤ S n ^ 2) :
    {x | spaceDiagonal (fun n => 4 * S n) x = true} ∉ SpaceUniformUnboundedXorSize u s := by
  intro hmem
  exact setOf_spaceDiagonal_notMem_DSPACE
    (G := fun n => 4 * S n) (fun n => Nat.mul_le_mul_left 4 (hlog_le n))
    (fun c => (eventually_combined_dom hu hlog hs c).mono fun _ h => by omega)
    (SpaceUniformUnboundedXorSize_subset_DSPACE u s hmem)

private theorem eventually_log2_o_id : ∀ c, ∀ᶠ n in atTop, c * Nat.log2 n + c ≤ n := by
  intro c
  have h1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 1
    (show (0 : ℝ) < (c + 1 : ℕ) by positivity) one_pos
  filter_upwards [h1] with n hn
  simp only [add_zero, pow_one, Real.rpow_one, ← Nat.log2_eq_log_two] at hn
  cast_nlinarith

private theorem eventually_sq_div_log2_sq_dom_id :
    ∀ c, ∀ᶠ n in atTop,
      c * ((n ^ 2 / (Nat.log2 n + 1) ^ 2) *
        (Nat.log2 (n ^ 2 / (Nat.log2 n + 1) ^ 2) + 1)) + c ≤ n ^ 2 := by
  have hlog2 : ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ Nat.log2 n := fun k =>
    (Nat.eventually_le_log k one_lt_two).mono fun _ => by simp only [Nat.log2_eq_log_two, imp_self]
  have hsq_vs_log : ∀ᶠ n in atTop, (Nat.log2 n + 1) ^ 2 ≤ n :=
    (Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 2 one_pos one_pos).mono
      fun n h' => by
        simp only [add_zero, one_mul, Real.rpow_one, ← Nat.log2_eq_log_two] at h'
        exact_mod_cast h'
  intro c
  filter_upwards [hlog2 (8 * c + 8), hsq_vs_log, eventually_ge_atTop (4 * c + 4)]
    with n hL hL2 hnmin
  set L := Nat.log2 n + 1
  set t := n ^ 2 / L ^ 2 with ht
  have hLpos : 0 < L := Nat.succ_pos _
  have hL_ge : 8 * c + 9 ≤ L := by omega
  have ht_le_sq : t ≤ n ^ 2 := Nat.div_le_self _ _
  have hlogt : Nat.log2 t + 1 ≤ 2 * L := by
    have := Nat.log2_le_two_mul_log2_add_one (by omega) ht_le_sq
    dsimp only [L]; omega
  have ht_log : t * (Nat.log2 t + 1) ≤ 2 * (n ^ 2 / L) := by
    have ht_mul_L : t * L ≤ n ^ 2 / L := by
      rw [ht, sq L, ← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self _ L
    linarith [Nat.mul_le_mul_left t hlogt]
  have hc_mul : (c + 1) * (2 * (n ^ 2 / L)) ≤ n ^ 2 := by
    linarith [Nat.mul_le_mul_right (n ^ 2 / L) (show 2 * (c + 1) ≤ L by omega),
      Nat.mul_div_le (n ^ 2) L]
  have hsdiv : c ≤ n ^ 2 / L := (Nat.le_div_iff_mul_le hLpos).mpr
    ((Nat.mul_le_mul_right _ (by omega)).trans
      ((sq L).symm.trans_le (hL2.trans (Nat.le_self_pow (by decide) _))))
  nlinarith [Nat.mul_le_mul_left c ht_log]

private theorem eventually_rpow_sub_dom_id {ε : ℝ} (hε : 0 < ε) :
    ∀ c : ℕ, ∀ᶠ n : ℕ in atTop,
      c * (⌊(n : ℝ) ^ (2 - ε)⌋₊ * (Nat.log2 ⌊(n : ℝ) ^ (2 - ε)⌋₊ + 1)) + c ≤ n ^ 2 := by
  let α : ℝ := max 1 (2 - ε)
  have hα2 : α < 2 := max_lt (by norm_num) (by linarith)
  have hδ : 0 < 2 - α := sub_pos.mpr hα2
  intro c
  let K : ℝ := (4 * c + 2 : ℕ)
  have hK : 0 < K := by positivity
  have hlog_rpowK := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 2 1 hK hδ
  filter_upwards [eventually_ge_atTop (4 * c + 2), hlog_rpowK] with n hn hKbd
  have hKbd' : K * ((Nat.log 2 n : ℝ) + 2) ≤ (n : ℝ) ^ (2 - α) := by
    simpa only [add_zero, pow_one, Nat.cast_ofNat] using hKbd
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnR0 : (0 : ℝ) < n := by positivity
  set m := ⌊(n : ℝ) ^ (2 - ε)⌋₊ with hm
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ α :=
    (Nat.floor_le (Real.rpow_nonneg hnR0.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le hnR1 (le_max_right 1 (2 - ε)))
  have hm_le_sq : m ≤ n ^ 2 := by
    exact_mod_cast (hm_le_rpow.trans (Real.rpow_le_rpow_of_exponent_le hnR1 hα2.le)).trans_eq
      (Real.rpow_two _)
  have hlogR : ((Nat.log2 m : ℝ) + 1) ≤ 2 * ((Nat.log 2 n : ℝ) + 2) := by
    have hlog_sq := Nat.log2_le_two_mul_log2_add_one (by omega) hm_le_sq
    simp only [Nat.log2_eq_log_two] at hlog_sq ⊢
    exact_mod_cast (by omega : Nat.log 2 m + 1 ≤ 2 * (Nat.log 2 n + 2))
  have hnat_bd : 2 * c * (m * (Nat.log2 m + 1)) ≤ n ^ 2 := by
    have hK_le : (2 : ℝ) * (2 * (c : ℝ)) ≤ K := by dsimp only [K]; cast_linarith
    rw [← @Nat.cast_le ℝ]
    push_cast
    calc (2 : ℝ) * c * ((m : ℝ) * ((Nat.log2 m : ℝ) + 1))
        ≤ 2 * c * ((n : ℝ) ^ α * (2 * ((Nat.log 2 n : ℝ) + 2))) := by gcongr
      _ = (n : ℝ) ^ α * ((2 * (2 * (c : ℝ))) * ((Nat.log 2 n : ℝ) + 2)) := by ring
      _ ≤ (n : ℝ) ^ α * (K * ((Nat.log 2 n : ℝ) + 2)) := by gcongr
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (2 - α) := by gcongr
      _ = (n : ℝ) ^ 2 := by rw [← Real.rpow_add hnR0, add_sub_cancel, Real.rpow_two]
  rcases Nat.eq_zero_or_pos (m * (Nat.log2 m + 1)) with hz | hpos
  · rw [hz, Nat.mul_zero, Nat.zero_add]; nlinarith
  · nlinarith

/-! ### 4. Headline `DSPACE(n)` uniform `{NOT, AND, OR, XOR}` circuit lower bounds -/

/-- **Unconditional `DSPACE(n)` uniform circuit lower bound (`n² / (⌊log₂ n⌋ + 1)²` gates)**
(following [SibgatullinWilliams2026] and [Shalunov2025]): for any uniformity space `u = o(n)`,
`DSPACE(n)` strictly contains `u`-space-uniform unbounded-fan-in `{NOT, AND, OR, XOR}` circuits of
size `n² / (⌊log₂ n⌋ + 1)²` (with arbitrary fan-in and up to `Θ(n⁴ / log⁴ n)` wires). -/
theorem SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) :
    SpaceUniformUnboundedXorSize u (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) :=
  SpaceUniformUnboundedXorSize_ssubset_DSPACE spaceConstructible_id
    hu eventually_log2_o_id eventually_sq_div_log2_sq_dom_id

/-- **Subquadratic-exponent `DSPACE(n)` uniform circuit lower bound** (following
[SibgatullinWilliams2026] and [Shalunov2025]): for every `ε > 0` and `u = o(n)`, `DSPACE(n)`
strictly contains `u`-space-uniform `{NOT, AND, OR, XOR}` circuits of size `⌊n ^ (2 - ε)⌋₊`. -/
theorem SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) {ε : ℝ} (hε : 0 < ε) :
    SpaceUniformUnboundedXorSize u (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) ⊂
      DSPACE encBits (fun n => n) :=
  SpaceUniformUnboundedXorSize_ssubset_DSPACE spaceConstructible_id
    hu eventually_log2_o_id (eventually_rpow_sub_dom_id hε)

/-- **`L`-uniform `DSPACE(n)` separation at `n² / (⌊log₂ n⌋ + 1)²` gates** (following
[SibgatullinWilliams2026] and [Shalunov2025]). -/
theorem LUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id :
    LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) ⊂
      DSPACE encBits (fun n => n) :=
  (LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize _).trans_ssubset
    (SpaceUniformUnboundedXorSize_sq_div_log2_sq_ssubset_DSPACE_id fun c =>
      (eventually_log2_o_id (2 * c)).mono fun _ hn => by nlinarith)

/-- **`L`-uniform `DSPACE(n)` separation at `⌊n ^ (2 - ε)⌋₊` gates** (`∀ ε > 0`; following
[SibgatullinWilliams2026] and [Shalunov2025]). -/
theorem LUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id {ε : ℝ} (hε : 0 < ε) :
    LUniformUnboundedXorSize (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) ⊂
      DSPACE encBits (fun n => n) :=
  (LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize _).trans_ssubset
    (SpaceUniformUnboundedXorSize_rpow_sub_ssubset_DSPACE_id
      (fun c => (eventually_log2_o_id (2 * c)).mono fun _ hn => by nlinarith) hε)

/-- **Explicit separating language in `DSPACE(n)`** (`setOf_spaceDiagonal_id_mem_DSPACE`):
`{x | spaceDiagonal (fun n => 4 * n) x = true}` is outside
`SpaceUniformUnboundedXorSize u (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2)` for every `u = o(n)`. -/
theorem setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_sq_div_log2_sq {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) :
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      SpaceUniformUnboundedXorSize u (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) :=
  setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize Nat.log2_le_self hu eventually_log2_o_id
    eventually_sq_div_log2_sq_dom_id

/-- **Explicit separating language in `DSPACE(n)`** at `⌊n ^ (2 - ε)⌋₊` gates (`∀ ε > 0`). -/
theorem setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_rpow_sub {u : ℕ → ℕ}
    (hu : ∀ c, ∀ᶠ n in atTop, c * u n + c ≤ n) {ε : ℝ} (hε : 0 < ε) :
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      SpaceUniformUnboundedXorSize u (fun n => ⌊(n : ℝ) ^ (2 - ε)⌋₊) :=
  setOf_spaceDiagonal_notMem_SpaceUniformUnboundedXorSize Nat.log2_le_self hu eventually_log2_o_id
    (eventually_rpow_sub_dom_id hε)

/-- **Explicit separating language in `DSPACE(n)`** for `L`-uniform `{NOT, AND, OR, XOR}` circuits
of size `n² / (⌊log₂ n⌋ + 1)²`. -/
theorem setOf_spaceDiagonal_id_notMem_LUniformUnboundedXorSize_sq_div_log2_sq :
    {x | spaceDiagonal (fun n => 4 * n) x = true} ∉
      LUniformUnboundedXorSize (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) :=
  fun h => setOf_spaceDiagonal_id_notMem_SpaceUniformUnboundedXorSize_sq_div_log2_sq
    (fun c => (eventually_log2_o_id (2 * c)).mono fun _ hn => by nlinarith)
    (LUniformUnboundedXorSize_subset_SpaceUniformUnboundedXorSize _ h)

end Cslib.Complexity.UnboundedCircuitSpace
