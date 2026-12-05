/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.MerkleDamgard.Concrete
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
public import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security tests for Schnorr ROM signatures and Merkle–Damgård

Instantiates the conditional concrete `(t, ε)` Merkle–Damgård collision-resistance transfers
(`Cslib.Crypto.exists_merkleDamgard_cr_concrete`,
`Cslib.Crypto.exists_lengthStrengthenedMD_cr_concrete`) and the conditional concrete `(t, q, ε)`
Schnorr ROM EUF-CMA transfers
(`Cslib.Crypto.PrimeOrderGroupFamily.exists_schnorrNativeROM_eufCma_concrete_of_machine`,
`PrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le_concrete`),
together with both fully instantiated finite-time premises (`xorCompress_cr_zero` and
`d23_dl_zero`, assuming zero unproven hypotheses), parametric transfers (parameterized over `hCR`
or `hDL`), numerical 128-bit/256-bit parameter checks (`ε_DL = 2^(-256)` as an input constant),
boundary cases (`q = 0`, overflow fallback), and explicit non-vacuity refutations.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteSchnorrMerkle

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Merkle–Damgård concrete instantiations and non-vacuity -/

/-- Explicit `2n → n` XOR compression function for Merkle–Damgård concrete tests. -/
def xorCompress (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

private theorem length_xorCompress (k x : List Bool) (_ : x.length = 2 * k.length) :
    (xorCompress k x).length = k.length := by
  simp [xorCompress]

private theorem computableInPolyTime_xorCompress :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorCompress p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorCompress padOrTake
  polytime

-- Numerical 256-bit parameter check: `2^60` runtime easily stays below the `2^128` block cap.
example : (2 ^ 60 + 256 / 2) / 256 + 1 < 2 ^ (256 / 2) := by norm_num

-- Overflow boundary at `n = 2`, `t = 4`: `lengthStrengthenedMD` triggers the `≤ 1` fallback.
example : ¬ ((4 + 2 / 2) / 2 + 1 < 2 ^ (2 / 2)) := by norm_num

-- Fully instantiated finite-time concrete CR premise on `xorCompress` (`t = 0` => `0`):
-- no `WithinTimeUpTo` adversary can emit a delimited output pair in `0` steps (`length ≥ 1`).
private noncomputable def xorCrZeroBound (_ t : ℕ) : ℝ≥0 :=
  if t = 0 then 0 else 1

private theorem xorCompress_cr_zero :
    Game.SuccWithin (fun adv n => (collisionGame xorCompress validCompressionInput adv n).eval)
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) xorCrZeroBound := by
  intro n t adv ⟨T, hTle, hcomp⟩
  dsimp only [xorCrZeroBound]
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    have hzero : (collisionGame xorCompress validCompressionInput adv n).eval true = 0 := by
      simp only [collisionGame, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
        PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun k => ?_
      by_cases hk : (BitString.uniformList n) k = 0
      · simp [hk]
      · have hlenk : k.length = n := by
          have hk' : k ∈ (BitString.uniformList n).support := hk
          obtain ⟨bs, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk'
          simp
        have hT := hTle k.length (hlenk ▸ le_rfl)
        have hinner : (∑' a : List Bool × List Bool,
            (ProbComp.eval (adv n k)) a *
              (PMF.pure (isCollision xorCompress validCompressionInput n k a.1 a.2)) true) =
            0 := by
          refine tsum_eq_zero_iff.mpr fun a => ?_
          by_cases ha : (ProbComp.eval (adv n k)) a = 0
          · simp [ha]
          · have hlen := ComputesInTimeOn.length_le hcomp (n, k) ha
            dsimp only at hlen
            rw [length_encProd] at hlen
            omega
        rw [hinner, mul_zero]
    simp [Game.succProbability, hzero]
  · split_ifs
    exact Game.succProbability_le_one _

-- Unconditional concrete `xorCompress` instantiations (all premises proved, none assumed):
noncomputable example :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      Game.SuccWithin
        (fun adv n => (collisionGame (merkleDamgard xorCompress) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t => if 2 ≤ n then xorCrZeroBound n (Φ n t) else 1) := by
  obtain ⟨Φ, hmono, _, hwithin, _⟩ :=
    exists_merkleDamgard_cr_concrete computableInPolyTime_xorCompress length_xorCompress
      xorCompress_cr_zero
  exact ⟨Φ, hmono, hwithin⟩

noncomputable example :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      Game.SuccWithin
        (fun adv n =>
          (collisionGame (lengthStrengthenedMD xorCompress) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t =>
          if (t + n / 2) / n + 1 < 2 ^ (n / 2) then xorCrZeroBound n (Φ n t) else 1) := by
  obtain ⟨Φ, hmono, _, hwithin, _⟩ :=
    exists_lengthStrengthenedMD_cr_concrete computableInPolyTime_xorCompress length_xorCompress
      xorCompress_cr_zero
  exact ⟨Φ, hmono, hwithin⟩

-- Parametric conditional transfer examples (instantiating `h = xorCompress`; `hCR` assumed):
noncomputable example {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun adv n => (collisionGame xorCompress validCompressionInput adv n).eval)
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε) :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      Game.SuccWithin
        (fun adv n => (collisionGame (merkleDamgard xorCompress) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t => if 2 ≤ n then ε n (Φ n t) else 1) := by
  obtain ⟨Φ, hmono, _, hwithin, _⟩ :=
    exists_merkleDamgard_cr_concrete computableInPolyTime_xorCompress length_xorCompress hCR
  exact ⟨Φ, hmono, hwithin⟩

noncomputable example {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun adv n => (collisionGame xorCompress validCompressionInput adv n).eval)
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε) :
    ∃ Φ : ℕ → ℕ → ℕ,
      (∀ n, Monotone (Φ n)) ∧
      Game.SuccWithin
        (fun adv n =>
          (collisionGame (lengthStrengthenedMD xorCompress) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun n t => if (t + n / 2) / n + 1 < 2 ^ (n / 2) then ε n (Φ n t) else 1) := by
  obtain ⟨Φ, hmono, _, hwithin, _⟩ :=
    exists_lengthStrengthenedMD_cr_concrete computableInPolyTime_xorCompress length_xorCompress hCR
  exact ⟨Φ, hmono, hwithin⟩

-- Non-vacuity witness for concrete Merkle–Damgård: `xorCompress` fails `ε = 1 / 2` at `n = 2`,
-- because `([], [false, false])` is a deterministic polynomial-time collision on `merkleDamgard`.
private noncomputable def xorBadFinder : CollisionFinder :=
  fun _ _ => pure ([], [false, false])

private theorem computableInPolyTime_xorBadFinder :
    ComputableInPolyTime (fun _ : ℕ × List Bool => ([], [false, false]))
      (encProd encUnary encBits) (encProd encBits encBits) := by
  fun_prop

theorem not_merkleDamgard_xorCompress_half :
    ¬ Game.SuccWithin
        (fun adv n => (collisionGame (merkleDamgard xorCompress) (fun _ _ => true) adv n).eval)
        (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro hwithin
  obtain ⟨T₀, hT₀, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    computableInPolyTime_xorBadFinder.isPPTOn
  obtain ⟨c, d, hle⟩ := hT₀.exists_le
  let T : ℕ → ℕ → ℕ := fun n m => c * (2 * n + 2 + m + 1) ^ d
  have hT_le : ∀ m ≤ 2, T 2 m ≤ c * (2 * 2 + 2 + 2 + 1) ^ d := fun m hm =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hcomp' : ComputesInTime (encProd encBits encBits) T xorBadFinder := by
    refine hcomp.mono fun ⟨n, k⟩ => (hle (n, k)).trans ?_
    refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hbound := hwithin 2 (c * (2 * 2 + 2 + 2 + 1) ^ d) xorBadFinder ⟨T, hT_le, hcomp'⟩
  have heval : (collisionGame (merkleDamgard xorCompress) (fun _ _ => true) xorBadFinder 2).eval =
      PMF.pure true := by
    have hpad : ∀ b0 b1 : Bool,
        merkleDamgard xorCompress [b0, b1] [] =
          merkleDamgard xorCompress [b0, b1] [false, false] := by
      intro b0 b1
      cases b0 <;> cases b1 <;> rfl
    have hne : ([] != [false, false]) = true := rfl
    simp only [collisionGame, xorBadFinder, isCollision, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, pure_bind]
    rw [show BitString.uniformList 2 = PMF.map List.ofFn (PMF.uniformOfFintype (Fin 2 → Bool))
      from rfl, PMF.bind_map]
    simp only [Function.comp_def, hne, Bool.true_and, Bool.and_true]
    rw [show (fun bs : Fin 2 → Bool => PMF.pure (merkleDamgard xorCompress (List.ofFn bs) [] ==
        merkleDamgard xorCompress (List.ofFn bs) [false, false])) = fun _ => PMF.pure true from
      funext fun bs => by simp [hpad (bs 0) (bs 1)], PMF.bind_const]
  have hsucc : Game.succProbability
      (collisionGame (merkleDamgard xorCompress) (fun _ _ => true) xorBadFinder 2).eval = 1 := by
    rw [Game.succProbability, heval, PMF.pure_apply_self, ENNReal.toNNReal_one]
  rw [hsucc] at hbound
  rw [← NNReal.coe_le_coe] at hbound
  push_cast at hbound
  norm_num at hbound

/-! ### Schnorr ROM concrete bounds, numerical parameters, and non-vacuity -/

/-- Fixed Schnorr group description (`p = 23`, `q = 11`, `g = 2`) for concrete tests. -/
def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem width3_poly : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary := by
  fun_prop

private theorem width3_le_d23 (_ : ℕ) : 2 ^ 3 ≤ schnorrGroups.order d23 := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  omega

-- Concrete 128-bit security parameter check: `n = 128`, `m = 128`, `q = 2^20`, `ε_DL = 2^(-256)`.
example : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) < 1 / 2 ^ 80 := by
  have hcoe : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) =
      √(1048577 * (1 / 2 ^ 256 : ℝ)) +
        ((3 * 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) +
        ((2 * (2 ^ 20) ^ 2 + 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) := by
    simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast
    norm_num
  have hsqrt : √(1048577 * (1 / 2 ^ 256 : ℝ)) ≤ 1 / 2 ^ 117 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · norm_num
  rw [hcoe]
  norm_num at hsqrt ⊢
  linarith

-- Boundary case `q = 0` (zero signing/hash queries): statistical error only `(1/2^n + 1/2^m)`.
example (n m : ℕ) :
    schnorrConcreteError 0 n m 0 = 1 / 2 ^ n + 1 / 2 ^ m := by
  simp [schnorrConcreteError]

-- Fully instantiated finite-time DL bound on `d23` (`t = 0` => `1 / 11`):
-- within `0` steps, any `WithinDiscreteLogTime` adversary outputs `[]` (`ofBits [] = 0`).
private noncomputable def d23DlZeroBound (_ t : ℕ) : ℝ≥0 :=
  if t = 0 then (1 / 11 : ℝ≥0) else 1

private theorem d23_dl_zero :
    Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
      (WithinDiscreteLogTime schnorrGroups (fun _ => d23)) d23DlZeroBound := by
  intro n t adv ⟨T, hTle, hcomp⟩
  dsimp only [d23DlZeroBound]
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte]
    have hprob : (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23) adv n true) ≤
        ((1 / 11 : ℝ≥0) : ℝ≥0∞) := by
      simp only [discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        PMF.bind_apply]
      have hzero : ∀ α : ZMod (schnorrGroups.order d23), α ≠ 0 →
          (ProbComp.eval (adv n
            (d23, schnorrGroups.encode d23 (α • schnorrGroups.generator d23)))).bind
              (fun out => PMF.pure (decide ((ofBits out : ZMod (schnorrGroups.order d23)) = α)))
              true = 0 := by
        intro α hα
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun out => ?_
        by_cases hout : (ProbComp.eval (adv n
            (d23, schnorrGroups.encode d23 (α • schnorrGroups.generator d23)))) out = 0
        · simp [hout]
        · have hlen := hcomp.length_le
            (n, d23, schnorrGroups.encode d23 (α • schnorrGroups.generator d23)) hout
          have hT := hTle (α • schnorrGroups.generator d23)
          dsimp only at hT
          have hnil : out = [] := List.eq_nil_of_length_eq_zero (by
            simp only [encBits_apply] at hlen
            omega)
          simp [hnil, ofBits, hα.symm]
      calc (∑' α : ZMod (schnorrGroups.order d23),
            (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))) α *
              ((ProbComp.eval (adv n (d23, schnorrGroups.encode d23
                (α • schnorrGroups.generator d23)))).bind
                  (fun out => PMF.pure (decide
                    ((ofBits out : ZMod (schnorrGroups.order d23)) = α)))) true)
          = (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))) 0 *
              ((ProbComp.eval (adv n (d23, schnorrGroups.encode d23
                ((0 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)))).bind
                  (fun out => PMF.pure (decide
                    ((ofBits out : ZMod (schnorrGroups.order d23)) = 0)))) true := by
            rw [tsum_eq_single (0 : ZMod (schnorrGroups.order d23))]
            intro α hα
            rw [hzero α hα, mul_zero]
        _ ≤ (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))) 0 * 1 :=
            mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) (by positivity)
        _ = ((1 / 11 : ℝ≥0) : ℝ≥0∞) := by
            have hord : schnorrGroups.order d23 = 11 := rfl
            simp [PMF.uniformOfFintype_apply, hord]
    rw [Game.succProbability]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top hprob).trans_eq (ENNReal.toNNReal_coe (r := _))
  · split_ifs
    exact Game.succProbability_le_one _

-- Fully instantiated Schnorr transfers on `d23` using `d23_dl_zero` (zero assumed `hDL`),
-- followed by parametric `hDL` transfer instantiations (`hpk`, `machine`, `hDL` explicit):
noncomputable example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) :
    ∃ C D : ℕ,
      let Φ : ℕ → ℕ × ℕ → ℕ := fun n r =>
        C * (n + (schnorrGroups.encDesc d23).length + pkLen n + r.1 + r.2 + pkLen n + 1) ^ D
      Game.SuccWithin
        (fun adv n => wordEufCmaGame (encBitString 3)
          (schnorrGroups.schnorrNativeROMScheme n d23 3) (adv n))
        (WithinMachineTimeAndQueries machine pkLen)
        (fun n r => schnorrConcreteError r.2 n 3 (d23DlZeroBound n (Φ n r))) :=
  schnorrGroups.exists_schnorrNativeROM_eufCma_concrete_of_machine width3_poly width3_le_d23 hpk
    machine d23_dl_zero

noncomputable example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n)
    {n t q : ℕ} {adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hadv : WithinSchnorrTimeAndQueries pkLen n (t, q) adv) :
    ∃ C D : ℕ,
      let t_DL := C * (n + (schnorrGroups.encDesc d23).length + pkLen n + t + q + pkLen n + 1) ^ D
      Game.succProbability (wordEufCmaGame (encBitString 3)
        (schnorrGroups.schnorrNativeROMScheme n d23 3) (adv n)) ≤
        schnorrConcreteError q n 3 (d23DlZeroBound n t_DL) :=
  schnorrGroups.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le_concrete
    width3_poly width3_le_d23 hpk d23_dl_zero hadv

noncomputable example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) {ε_DL : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
      (WithinDiscreteLogTime schnorrGroups (fun _ => d23)) ε_DL) :
    ∃ C D : ℕ,
      let Φ : ℕ → ℕ × ℕ → ℕ := fun n r =>
        C * (n + (schnorrGroups.encDesc d23).length + pkLen n + r.1 + r.2 + pkLen n + 1) ^ D
      Game.SuccWithin
        (fun adv n => wordEufCmaGame (encBitString 3)
          (schnorrGroups.schnorrNativeROMScheme n d23 3) (adv n))
        (WithinMachineTimeAndQueries machine pkLen)
        (fun n r => schnorrConcreteError r.2 n 3 (ε_DL n (Φ n r))) :=
  schnorrGroups.exists_schnorrNativeROM_eufCma_concrete_of_machine width3_poly width3_le_d23 hpk
    machine hDL

noncomputable example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n)
    {ε_DL : ℕ → ℕ → ℝ≥0}
    (hDL : Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
      (WithinDiscreteLogTime schnorrGroups (fun _ => d23)) ε_DL)
    {n t q : ℕ} {adv : ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool)}
    (hadv : WithinSchnorrTimeAndQueries pkLen n (t, q) adv) :
    ∃ C D : ℕ,
      let t_DL := C * (n + (schnorrGroups.encDesc d23).length + pkLen n + t + q + pkLen n + 1) ^ D
      Game.succProbability (wordEufCmaGame (encBitString 3)
        (schnorrGroups.schnorrNativeROMScheme n d23 3) (adv n)) ≤
        schnorrConcreteError q n 3 (ε_DL n t_DL) :=
  schnorrGroups.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le_concrete
    width3_poly width3_le_d23 hpk hDL hadv

-- Non-vacuity witness: `WithinDiscreteLogTime` rejects any bound `< 1 / 11` on fixed `d23`.
theorem not_withinDiscreteLogTime_d23_below_order :
    ¬ Game.SuccWithin (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23))
        (WithinDiscreteLogTime schnorrGroups (fun _ => d23)) (fun _ _ => (1 / 12 : ℝ≥0)) := by
  intro hDL
  obtain ⟨T, -, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (PrimeOrderGroupFixture.guessZero_isPPT schnorrGroups)
  let bound := Finset.univ.sup fun α : ZMod (schnorrGroups.order d23) =>
    T (0, d23, schnorrGroups.encode d23 (α • schnorrGroups.generator d23))
  have ht : ∀ u : schnorrGroups.Carrier d23, T (0, d23, schnorrGroups.encode d23 u) ≤ bound := by
    intro u
    obtain ⟨α, rfl⟩ := schnorrGroups.smul_generator_surjective d23 u
    exact Finset.le_sup (f := fun α : ZMod (schnorrGroups.order d23) =>
      T (0, d23, schnorrGroups.encode d23 (α • schnorrGroups.generator d23))) (Finset.mem_univ α)
  have hbound := hDL 0 bound (PrimeOrderGroupFixture.guessZero schnorrGroups)
    ⟨fun n p => T (n, p), ht, hcomp⟩
  have hsucc := PrimeOrderGroupFixture.succProbability_discreteLogGame_guessZero schnorrGroups d23 0
  have hord : schnorrGroups.order d23 = 11 := rfl
  rw [hsucc, hord] at hbound
  rw [← NNReal.coe_le_coe] at hbound
  push_cast at hbound
  norm_num at hbound

end CslibFrontierTests.Crypto.ConcreteSchnorrMerkle
