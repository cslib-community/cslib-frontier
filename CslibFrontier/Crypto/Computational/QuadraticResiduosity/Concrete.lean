/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Uniform

/-!
# Concrete security of quadratic residuosity

This module develops finite-resource concrete security (`Cslib.Crypto.Game.IndistinguishableWithin`
and `Cslib.Crypto.Game.SuccWithin`) on top of `qrRealGame`, `qrIdealGame`, and
`QuadraticResiduosityHard` in `CslibFrontier/Crypto/Computational/QuadraticResiduosity.lean`.

It provides:
* general and length-indexed halting-time concrete-to-asymptotic bridges
  (`QuadraticResiduosityHard.of_indistinguishableWithin`,
  `QuadraticResiduosityHard.of_computesInTimeWithin`) to `QuadraticResiduosityHard setup`;
* a concrete QR-to-factoring reduction step (`modulusFactoring_succWithin_of_qr`) via
  `factorToQR`;
* the Jacobi-sign games `jacobiPosGame` and `jacobiNegGame`, together with the certified `IsPPTOn`
  Jacobi-symbol distinguisher `jacobiSignDistinguisher` achieving exact advantage `1` between
  `qrRealGame` (or `jacobiPosGame`) and `jacobiNegGame`;
* the Euler-criterion distinguisher `qrFactorDistinguisher` separating `qrRealGame` (`QR_N`) from
  `qrIdealGame` (`QNR_N^{+1}`) with exact advantage `1` when prime factors are known, refuting
  concrete `IndistinguishableWithin` and asymptotic `QuadraticResiduosityHard setup`.

## Main definitions

* `Cslib.Crypto.jacobiPosGame`, `Cslib.Crypto.jacobiNegGame`: concrete distinguishing games over
  units with Jacobi symbol `+1` (`jacobiPosSet`) and `-1` (`jacobiNegSet`).
* `Cslib.Crypto.jacobiSignDistinguisher`: polynomial-time Jacobi-symbol test
  `decide (jacobiSym (y : ℤ) N = 1)`.
* `Cslib.Crypto.qrFactorDistinguisher`: setup-indexed distinguisher `factorToQR` driven by a
  candidate factoring map.

## Main results

* `Cslib.Crypto.QuadraticResiduosityHard.of_indistinguishableWithin`,
  `Cslib.Crypto.QuadraticResiduosityHard.of_computesInTimeWithin`: concrete-to-asymptotic bridges.
* `Cslib.Crypto.modulusFactoring_succWithin_of_qr`: concrete QR-to-factoring reduction step.
* `Cslib.Crypto.isPPTOn_jacobiSignDistinguisher`,
  `Cslib.Crypto.advantage_qrReal_jacobiNeg_jacobiSignDistinguisher`,
  `Cslib.Crypto.not_qrReal_jacobiNeg_indistinguishableWithin`,
  `Cslib.Crypto.not_jacobiPos_jacobiNeg_indistinguishableWithin`: exact `1`-advantage Jacobi
  separation.
* `Cslib.Crypto.isPPTOn_qrFactorDistinguisher`, `Cslib.Crypto.advantage_qrFactorDistinguisher`,
  `Cslib.Crypto.not_qr_indistinguishableWithin_of_factors`,
  `Cslib.Crypto.not_quadraticResiduosityHard_of_polytime_factors`: concrete and certified `IsPPTOn`
  refutations of `qrRealGame` vs `qrIdealGame` from prime factors.
* `Cslib.Crypto.mem_jacobiPosSet_iff_qr_or_positiveNonresidues`: characterizes `jacobiPosSet` via
  squares and CRT/Legendre nonresidues.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

section Bridges

/-- **Concrete-to-asymptotic QR bridge.** If concrete QR indistinguishability holds for
`(Within, ε)`, every `IsPPTOn` distinguisher admits a `PolyResource` schedule, and `ε` is
negligible on `PolyResource` schedules, then `QuadraticResiduosityHard setup` holds. -/
theorem QuadraticResiduosityHard.of_indistinguishableWithin {setup : ℕ → PMF ModulusDesc}
    {Resource : Type*} (PolyResource : (ℕ → Resource) → Prop)
    {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) Within ε)
    (hsched : ∀ distinguisher,
      IsPPTOn encModulusChallengeInput encBool (fun input => distinguisher input.1 input.2) →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) distinguisher)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    QuadraticResiduosityHard setup :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- **Length-indexed halting-time concrete QR security implies asymptotic
`QuadraticResiduosityHard setup`.** -/
theorem QuadraticResiduosityHard.of_computesInTimeWithin {setup : ℕ → PMF ModulusDesc}
    {ε : ℕ → (ℕ → ℕ) → ℝ≥0}
    (h : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup)
      (fun _ t D => ComputesInTimeOn encModulusChallengeInput encBool
        (fun input => t (encModulusChallengeInput input).length)
        (fun input => D input.1 input.2)) ε)
    (hneg : ∀ t : ℕ → ℕ, PolynomiallyBounded t → Negligible (fun n => ε n t)) :
    QuadraticResiduosityHard setup := by
  intro D hD
  obtain ⟨s, hs, hcomp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hD
  obtain ⟨c, d, hle⟩ := hs.exists_le
  let t : ℕ → ℕ := fun len => c * (len + 1) ^ d
  have ht : PolynomiallyBounded t :=
    (PolynomiallyBounded.const c).mul ((PolynomiallyBounded.id.add (.const 1)).pow d)
  refine negligible_of_le (hneg t ht) fun n => ?_
  exact h n t D (hcomp.mono fun input => hle input)

/-- **Concrete QR-to-factoring reduction.** Under any resource mapping `mapRes` showing that
running `factorToQR F` fits inside `QRWithin n (mapRes n r)` whenever `F` fits inside
`FactorWithin n r`, concrete QR indistinguishability with bound `ε` implies concrete factoring
`SuccWithin` security with the same bound `ε`. -/
theorem modulusFactoring_succWithin_of_qr {setup : ℕ → PMF ModulusDesc}
    {QRResource FactorResource : Type*}
    {QRWithin : ℕ → QRResource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {FactorWithin : ℕ → FactorResource → (ℕ → ℕ → ProbComp (ℕ × ℕ)) → Prop}
    {ε : ℕ → QRResource → ℝ≥0}
    (hqr : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) QRWithin ε)
    (mapRes : ℕ → FactorResource → QRResource)
    (hwithin : ∀ n r F, FactorWithin n r F → QRWithin n (mapRes n r) (factorToQR F)) :
    Game.SuccWithin (modulusFactoringGame (fun k => (setup k).map ModulusDesc.modulus))
      FactorWithin (fun n r => ε n (mapRes n r)) := by
  intro n r F hw
  rw [← advantage_qrGame_factorToQR setup F n]
  exact hqr n (mapRes n r) (factorToQR F) (hwithin n r F hw)

end Bridges

section JacobiSeparation

private instance (d : ModulusDesc) : NeZero (d.p * d.q) :=
  ⟨by have := d.one_lt_mul; omega⟩

private instance (d : ModulusDesc) : NeZero d.p := ⟨d.prime_p.ne_zero⟩
private instance (d : ModulusDesc) : NeZero d.q := ⟨d.prime_q.ne_zero⟩

/-- Every valid `ModulusDesc` has at least `1` in `jacobiPosSet d.p d.q`. -/
noncomputable instance (d : ModulusDesc) : Nonempty (jacobiPosSet d.p d.q) :=
  ⟨⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, jacobiSymbol_eq_one_of_isSquare d.p d.q (by simp)⟩⟩⟩

private theorem crt_fst_legendreSym {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hcop : p.Coprime q)
    (x : (ZMod (p * q))ˣ) (u : (ZMod p)ˣ)
    (hu : (ZMod.unitsChineseRemainder hcop x).1 = u) :
    legendreSym p ((x : ZMod (p * q)).val : ℤ) = legendreSym p ((u : ZMod p).val : ℤ) := by
  have hmod : (((x : ZMod (p * q)).val : ℤ)) ≡ ((u : ZMod p).val : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [hu] using ZMod.natCast_val_eq_unitsChineseRemainder_fst hcop x
  exact (legendreSym.mod p _).trans (by rw [hmod, ← legendreSym.mod p _])

private theorem crt_snd_legendreSym {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hcop : p.Coprime q)
    (x : (ZMod (p * q))ˣ) (v : (ZMod q)ˣ)
    (hv : (ZMod.unitsChineseRemainder hcop x).2 = v) :
    legendreSym q ((x : ZMod (p * q)).val : ℤ) = legendreSym q ((v : ZMod q).val : ℤ) := by
  have hmod : (((x : ZMod (p * q)).val : ℤ)) ≡ ((v : ZMod q).val : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [hv] using ZMod.natCast_val_eq_unitsChineseRemainder_snd hcop x
  exact (legendreSym.mod q _).trans (by rw [hmod, ← legendreSym.mod q _])

/-- Every valid `ModulusDesc` has an element in `jacobiNegSet d.p d.q`. -/
noncomputable instance (d : ModulusDesc) : Nonempty (jacobiNegSet d.p d.q) := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  have hp2 : d.p ≠ 2 := by have := d.two_lt_p; omega
  obtain ⟨g, hg⟩ :=
    quadraticChar_exists_neg_one (F := ZMod d.p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  let u : (ZMod d.p)ˣ := Units.mk0 g hg0
  let x : (ZMod (d.p * d.q))ˣ := (ZMod.unitsChineseRemainder hcop).symm (u, 1)
  have hx := (ZMod.unitsChineseRemainder hcop).apply_symm_apply (u, 1)
  have hp_leg : legendreSym d.p ((x : ZMod (d.p * d.q)).val : ℤ) = -1 := by
    have h1 := crt_fst_legendreSym hcop x u (congrArg Prod.fst hx)
    simpa [u, legendreSym, ZMod.natCast_zmod_val, hg] using h1
  have hq_leg : legendreSym d.q ((x : ZMod (d.p * d.q)).val : ℤ) = 1 := by
    have h2 := crt_snd_legendreSym hcop x 1 (congrArg Prod.snd hx)
    have h1q : Fact (1 < d.q) := ⟨by have := d.two_lt_q; omega⟩
    rw [h2, Units.val_one, ZMod.val_one, Nat.cast_one, legendreSym.at_one]
  refine ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
  unfold jacobiSymbol
  rw [hp_leg, hq_leg]
  norm_num

/-- Positive-Jacobi-symbol game: sample `d ← setup n` and a uniform `y ∈ jacobiPosSet d.p d.q`,
then give `(N, y)` to the distinguisher. -/
noncomputable def jacobiPosGame (setup : ℕ → PMF ModulusDesc)
    (adversary : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let y ← PMF.uniformOfFintype (jacobiPosSet d.p d.q)
  ProbComp.eval (adversary n (d.p * d.q, y.val.val.val))

/-- Negative-Jacobi-symbol game: sample `d ← setup n` and a uniform `y ∈ jacobiNegSet d.p d.q`,
then give `(N, y)` to the distinguisher. -/
noncomputable def jacobiNegGame (setup : ℕ → PMF ModulusDesc)
    (adversary : ℕ → ℕ × ℕ → ProbComp Bool) (n : ℕ) : Game := do
  let d ← setup n
  let y ← PMF.uniformOfFintype (jacobiNegSet d.p d.q)
  ProbComp.eval (adversary n (d.p * d.q, y.val.val.val))

/-- Polynomial-time Jacobi-symbol distinguisher: decides `jacobiSym (y : ℤ) N = 1` on `(N, y)`.
-/
def jacobiSignDistinguisher : ℕ → ℕ × ℕ → ProbComp Bool :=
  fun _ Ny => pure (decide (jacobiSym (Ny.2 : ℤ) Ny.1 = 1))

/-- `jacobiSignDistinguisher` is uniformly `IsPPTOn` via
`ComputableInPolyTime.binary_jacobiSym'`. -/
theorem isPPTOn_jacobiSignDistinguisher :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => jacobiSignDistinguisher input.1 input.2) := by
  have hjac : ComputableInPolyTime
      (fun input : ℕ × ℕ × ℕ => jacobiSym (input.2.2 : ℤ) input.2.1)
      encModulusChallengeInput encIntBin :=
    ComputableInPolyTime.binary_jacobiSym' (by fun_prop) (by fun_prop)
  have hdec : ComputableInPolyTime
      (fun input : ℕ × ℕ × ℕ => decide (jacobiSym (input.2.2 : ℤ) input.2.1 = 1))
      encModulusChallengeInput encBool := by
    have heq : ComputableInPolyTime (fun z : ℤ => decide (z = (1 : ℤ))) encIntBin encBool := by
      fun_prop
    exact heq.comp hjac
  exact hdec.isPPTOn

/-- In `qrRealGame`, `jacobiSignDistinguisher` outputs `true` with probability `1`. -/
theorem qrRealGame_jacobiSignDistinguisher (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    qrRealGame setup jacobiSignDistinguisher n = PMF.pure true := by
  simp only [qrRealGame, PMF.monad_bind_eq_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  have hsq : IsSquare y.val := (Finset.mem_filter.mp y.property).2
  simp only [jacobiSignDistinguisher, ProbComp.eval_pure]
  rw [← jacobiSymbol_eq_jacobiSym d.p d.q y.val, jacobiSymbol_eq_one_of_isSquare d.p d.q hsq]
  rfl

/-- In `jacobiPosGame`, `jacobiSignDistinguisher` outputs `true` with probability `1`. -/
theorem jacobiPosGame_jacobiSignDistinguisher (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    jacobiPosGame setup jacobiSignDistinguisher n = PMF.pure true := by
  simp only [jacobiPosGame, PMF.monad_bind_eq_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  have hpos : jacobiSymbol d.p d.q y.val = 1 := (Finset.mem_filter.mp y.property).2
  simp only [jacobiSignDistinguisher, ProbComp.eval_pure]
  rw [← jacobiSymbol_eq_jacobiSym d.p d.q y.val, hpos]
  rfl

/-- In `jacobiNegGame`, `jacobiSignDistinguisher` outputs `false` with probability `1`. -/
theorem jacobiNegGame_jacobiSignDistinguisher (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    jacobiNegGame setup jacobiSignDistinguisher n = PMF.pure false := by
  simp only [jacobiNegGame, PMF.monad_bind_eq_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
  refine PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
  have hneg : jacobiSymbol d.p d.q y.val = -1 := (Finset.mem_filter.mp y.property).2
  simp only [jacobiSignDistinguisher, ProbComp.eval_pure]
  rw [← jacobiSymbol_eq_jacobiSym d.p d.q y.val, hneg]
  rfl

/-- `jacobiSignDistinguisher` separates `qrRealGame` from `jacobiNegGame` with exact advantage `1`.
-/
theorem advantage_qrReal_jacobiNeg_jacobiSignDistinguisher
    (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    Game.advantage (qrRealGame setup jacobiSignDistinguisher n)
      (jacobiNegGame setup jacobiSignDistinguisher n) = 1 := by
  rw [qrRealGame_jacobiSignDistinguisher, jacobiNegGame_jacobiSignDistinguisher]
  simp [Game.advantage, Game.succProbability]

/-- `jacobiSignDistinguisher` separates `jacobiPosGame` from `jacobiNegGame` with exact advantage
`1`. -/
theorem advantage_jacobiPos_jacobiNeg_jacobiSignDistinguisher
    (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    Game.advantage (jacobiPosGame setup jacobiSignDistinguisher n)
      (jacobiNegGame setup jacobiSignDistinguisher n) = 1 := by
  rw [jacobiPosGame_jacobiSignDistinguisher, jacobiNegGame_jacobiSignDistinguisher]
  simp [Game.advantage, Game.succProbability]

/-- Over any resource predicate `Within` admitting `jacobiSignDistinguisher`, concrete
indistinguishability between `qrRealGame` and `jacobiNegGame` fails for any budget `ε n r < 1`. -/
theorem not_qrReal_jacobiNeg_indistinguishableWithin {setup : ℕ → PMF ModulusDesc}
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r jacobiSignDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (qrRealGame setup) (jacobiNegGame setup) Within ε := by
  intro hind
  have hbad := advantage_qrReal_jacobiNeg_jacobiSignDistinguisher setup n ▸
    hind n r jacobiSignDistinguisher hw
  exact not_lt_of_ge hbad hε

/-- Over any resource predicate `Within` admitting `jacobiSignDistinguisher`, concrete
indistinguishability between `jacobiPosGame` and `jacobiNegGame` fails for any budget `ε n r < 1`.
-/
theorem not_jacobiPos_jacobiNeg_indistinguishableWithin {setup : ℕ → PMF ModulusDesc}
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r jacobiSignDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (jacobiPosGame setup) (jacobiNegGame setup) Within ε := by
  intro hind
  have hbad := advantage_jacobiPos_jacobiNeg_jacobiSignDistinguisher setup n ▸
    hind n r jacobiSignDistinguisher hw
  exact not_lt_of_ge hbad hε

/-- Asymptotic indistinguishability fails between `qrRealGame` and `jacobiNegGame` against uniform
PPT distinguishers (`jacobiSignDistinguisher`). -/
theorem not_qrReal_jacobiNeg_indistinguishable (setup : ℕ → PMF ModulusDesc) :
    ¬ Game.Indistinguishable (qrRealGame setup) (jacobiNegGame setup)
      (fun adversary => IsPPTOn encModulusChallengeInput encBool
        (fun input => adversary input.1 input.2)) := by
  intro hind
  have hneg := hind jacobiSignDistinguisher isPPTOn_jacobiSignDistinguisher
  simp only [advantage_qrReal_jacobiNeg_jacobiSignDistinguisher] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Asymptotic indistinguishability fails between `jacobiPosGame` and `jacobiNegGame` against
uniform PPT distinguishers (`jacobiSignDistinguisher`). -/
theorem not_jacobiPos_jacobiNeg_indistinguishable (setup : ℕ → PMF ModulusDesc) :
    ¬ Game.Indistinguishable (jacobiPosGame setup) (jacobiNegGame setup)
      (fun adversary => IsPPTOn encModulusChallengeInput encBool
        (fun input => adversary input.1 input.2)) := by
  intro hind
  have hneg := hind jacobiSignDistinguisher isPPTOn_jacobiSignDistinguisher
  simp only [advantage_jacobiPos_jacobiNeg_jacobiSignDistinguisher] at hneg
  exact not_negligible_const one_ne_zero hneg

end JacobiSeparation

section PrimeFactorAttack

/-- Setup-indexed QR distinguisher driving `factorToQR` with a deterministic candidate factoring
map `factors : ℕ → ℕ → ℕ × ℕ`. -/
def qrFactorDistinguisher (factors : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ → ProbComp Bool :=
  factorToQR (fun n N => pure (factors n N))

/-- `qrFactorDistinguisher factors` is `IsPPTOn` whenever `factors` is computable in polynomial
time from the unary security parameter and binary modulus. -/
theorem isPPTOn_qrFactorDistinguisher {factors : ℕ → ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => factors p.1 p.2)
      (encProd encUnary encNat) (encProd encNat encNat)) :
    IsPPTOn encModulusChallengeInput encBool
      (fun input => qrFactorDistinguisher factors input.1 input.2) :=
  isPPTOn_factorToQR hf.isPPTOn

/-- In `qrRealGame`, `qrFactorDistinguisher factors` outputs `true` with probability `1` whenever
`factors n d.modulus` returns nontrivial factors of `d.modulus` for every `d` in the support of
`setup n`. -/
theorem qrRealGame_qrFactorDistinguisher (setup : ℕ → PMF ModulusDesc)
    (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    qrRealGame setup (qrFactorDistinguisher factors) n = PMF.pure true := by
  rw [qrFactorDistinguisher, qrRealGame_factorToQR]
  refine PMF.bind_eq_pure_of_forall_mem_support fun N hN => ?_
  rw [PMF.mem_support_map_iff] at hN
  obtain ⟨d, hd, rfl⟩ := hN
  obtain ⟨ha, hb, hab⟩ := hfac d hd
  simp [ProbComp.eval_pure, ha, hb, hab]

/-- In `qrIdealGame`, `qrFactorDistinguisher factors` always outputs `false` regardless of
`factors`. -/
theorem qrIdealGame_qrFactorDistinguisher (setup : ℕ → PMF ModulusDesc)
    (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ) :
    qrIdealGame setup (qrFactorDistinguisher factors) n = PMF.pure false :=
  qrIdealGame_factorToQR setup (fun n N => pure (factors n N)) n

/-- When `factors n d.modulus` returns nontrivial factors of every supported modulus at `n`,
`qrFactorDistinguisher factors` achieves exact QR distinguishing advantage `1`. -/
theorem advantage_qrFactorDistinguisher (setup : ℕ → PMF ModulusDesc)
    (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    Game.advantage (qrRealGame setup (qrFactorDistinguisher factors) n)
      (qrIdealGame setup (qrFactorDistinguisher factors) n) = 1 := by
  rw [qrRealGame_qrFactorDistinguisher setup factors n hfac,
    qrIdealGame_qrFactorDistinguisher]
  simp [Game.advantage, Game.succProbability]

/-- **Concrete QR refutation from prime-factor recovery.** Over any resource predicate `Within`
admitting `qrFactorDistinguisher factors` at `(n, r)`, concrete QR indistinguishability fails for
any error budget `ε n r < 1`. -/
theorem not_qr_indistinguishableWithin_of_factors {setup : ℕ → PMF ModulusDesc}
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ℕ × ℕ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (factors : ℕ → ℕ → ℕ × ℕ) (n : ℕ) (r : Resource)
    (hfac : ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus)
    (hw : Within n r (qrFactorDistinguisher factors)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) Within ε := by
  intro hind
  have hbad := advantage_qrFactorDistinguisher setup factors n hfac ▸
    hind n r (qrFactorDistinguisher factors) hw
  exact not_lt_of_ge hbad hε

/-- **Asymptotic QR refutation from polynomial-time prime factorization.** -/
theorem not_quadraticResiduosityHard_of_polytime_factors {setup : ℕ → PMF ModulusDesc}
    {factors : ℕ → ℕ → ℕ × ℕ}
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => factors p.1 p.2)
      (encProd encUnary encNat) (encProd encNat encNat))
    (hfac : ∀ n, ∀ d ∈ (setup n).support, 1 < (factors n d.modulus).1 ∧
      1 < (factors n d.modulus).2 ∧ (factors n d.modulus).1 * (factors n d.modulus).2 = d.modulus) :
    ¬ QuadraticResiduosityHard setup := by
  intro hqr
  have hneg := hqr (qrFactorDistinguisher factors) (isPPTOn_qrFactorDistinguisher hf)
  simp only [advantage_qrFactorDistinguisher setup factors _ (hfac _)] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- CRT characterization of `jacobiPosSet d.p d.q`: an element with Jacobi symbol `+1` lies either
in `quadResidueSet d.p d.q` (square modulo both primes) or in `positiveNonresidues d.p d.q`
(non-square modulo both primes). -/
theorem mem_jacobiPosSet_iff_qr_or_positiveNonresidues (d : ModulusDesc)
    (x : (ZMod (d.p * d.q))ˣ) :
    x ∈ jacobiPosSet d.p d.q ↔
      (IsSquare (ZMod.unitsChineseRemainder
          ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq) x).1 ∧
        IsSquare (ZMod.unitsChineseRemainder
          ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq) x).2) ∨
      (¬ IsSquare (ZMod.unitsChineseRemainder
          ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq) x).1 ∧
        ¬ IsSquare (ZMod.unitsChineseRemainder
          ((Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq) x).2) := by
  have hcop : Nat.Coprime d.p d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  rw [(jacobiPosSet_eq_disjoint_union d.p d.q).1, Finset.mem_union,
    mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop d.two_lt_p d.two_lt_q]
  simp only [quadResidueSet, Finset.mem_filter, Finset.mem_univ, true_and,
    ZMod.isSquare_iff_unitsChineseRemainder hcop]

end PrimeFactorAttack

end Cslib.Crypto
