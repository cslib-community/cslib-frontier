/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.DiffieHellman.BlindedListConcrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security and attack checks for Blinded-CDH, List-CDH, and Even-Order DDH

Finite-parameter instantiations of
`CslibFrontier/Crypto/Computational/DiffieHellman/BlindedListConcrete.lean`:

* Fixed-group and `PrimeOrderGroupFamily` concrete `Game.SuccWithin` transfers for Blinded-CDH,
  two-point Blinded-CDH, and List-CDH (with `0`, `2 / 2 ^ n`, `1 / 2 ^ n`, and `Q n / 2 ^ width n`
  sampling terms), plus `enumListAdversary` / `blindedZeroAdversary` / `blindedPairZeroAdversary`
  uniform PPT certificates.
* Exact `ZMod 5` probability checks (`(2 * 5 - 1) / 5 ^ 2 = 9 / 25` for Blinded-CDH and two-point
  Blinded-CDH; `(5 + 4 * 3) / 5 ^ 2 = 17 / 25` for `L = 3, Q = 4` List-CDH) and PPT-class
  `Game.SuccWithin` refutations over `PrimeOrderGroupFamily` (including `schnorrGroups`).
* Exact `1 / 2` concrete DDH distinguishing advantage and `DDHDistinguisher.IsPPT` refutation
  (< `1 / 2`) over the even-order cyclic group family `ZMod (2 * (n + 1))`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.ConcreteDhBlindedListEven

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Fixed-group & family Blinded-CDH and List-CDH transfers and attacks -/

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private theorem zmod5_injective : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
  intro a b h
  simpa only [smul_eq_mul, mul_one] using h

example :
    Experiment.succProbability
        (blindedCDHExperiment 5 (1 : ZMod 5) fun _ _ _ _ => pure ⟨0, 0⟩) =
      (9 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_blindedCDHExperiment_zero 5 1 zmod5_injective,
    ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 5)]
  norm_num

example :
    Experiment.succProbability
        (blindedCDHPairExperiment 5 (1 : ZMod 5) fun _ _ _ => pure ⟨0, 1, 0, 0, 0⟩) =
      (9 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_blindedCDHPairExperiment_zero 5 1 zmod5_injective,
    ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 2 * 5)]
  norm_num

example :
    Experiment.succProbability (listCDHExperiment 5 (1 : ZMod 5) 4
        fun _ _ => pure (List.ofFn fun i : Fin 3 => (i.val : ZMod 5) • (1 : ZMod 5))) =
      (17 : ℝ≥0) / 25 := by
  rw [PrimeOrderGroupFamily.succProbability_listCDHExperiment_enumList 5 1 zmod5_injective 4 3
    (by decide) (by decide) (by decide), ← NNReal.coe_inj]
  push_cast [NNReal.coe_sub (by norm_num : (1 : ℝ≥0) ≤ 5)]
  norm_num

example (F : PrimeOrderGroupFamily) :
    F.blindedZeroAdversary.IsPPT ∧
      F.blindedPairZeroAdversary.IsPPT ∧
      (F.enumListAdversary (fun n => n + 1)).IsPPT :=
  ⟨F.isPPT_blindedZeroAdversary, F.isPPT_blindedPairZeroAdversary,
    F.isPPT_enumListAdversary (by polytime)⟩

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (CDHWithin : ℕ → ℕ → F.CDHAdversary → Prop) (ε : ℕ → ℕ → ℝ≥0)
    (hcdh : Game.SuccWithin (F.cdhGame setup) CDHWithin ε) :
    Game.SuccWithin (F.blindedCDHGame setup)
        (fun n t adv => CDHWithin n t (F.blindedCDHToCDHAdversary adv))
        (fun n t => ε n t + 2 / 2 ^ n) ∧
      Game.SuccWithin (F.blindedCDHPairGame setup)
        (fun n t adv => CDHWithin n t (F.blindedCDHPairToCDHAdversary adv))
        (fun n t => ε n t + 1 / 2 ^ n) ∧
      Game.SuccWithin (F.listCDHGame setup (fun n => n + 1))
        (fun n t adv => CDHWithin n t (F.listCDHToCDHAdversary (fun m => m) (fun m => m + 1) adv))
        (fun n t => (n + 1 : ℕ) * ε n t + (n + 1 : ℕ) / 2 ^ n) :=
  ⟨PrimeOrderGroupFamily.blindedCDH_succWithin_of_cdh F setup CDHWithin _ ε hcdh (fun _ t => t)
      fun _ _ _ h => h,
    PrimeOrderGroupFamily.blindedCDHPair_succWithin_of_cdh F setup CDHWithin _ ε hcdh
      (fun _ t => t) fun _ _ _ h => h,
    PrimeOrderGroupFamily.listCDH_succWithin_of_cdh F setup (fun m => m) (fun m => m + 1)
      CDHWithin _ ε hcdh (fun _ t => t) fun _ _ _ h => h⟩

example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (B : ℕ)
    (hB : ∀ d ∈ (setup 2).support, F.order d ≤ B) (hBpos : 0 < B) :
    ¬ Game.SuccWithin (F.blindedCDHGame setup)
        (fun _ (_ : Unit) adv => adv.IsPPT)
        (fun _ _ => (2 * (B : ℝ≥0) - 1) / (2 * (B : ℝ≥0) ^ 2)) ∧
      ¬ Game.SuccWithin (F.blindedCDHPairGame setup)
        (fun _ (_ : Unit) adv => adv.IsPPT)
        (fun _ _ => (2 * (B : ℝ≥0) - 1) / (2 * (B : ℝ≥0) ^ 2)) := by
  have h1 : (0 : ℝ≥0) < (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 := by
    have hnum : (1 : ℝ≥0) ≤ 2 * (B : ℝ≥0) - 1 := by
      have : (2 : ℝ≥0) ≤ 2 * B := by exact_mod_cast (by omega : 2 ≤ 2 * B)
      exact le_tsub_of_add_le_right (by simpa only [one_add_one_eq_two] using this)
    exact div_pos (lt_of_lt_of_le zero_lt_one hnum) (pow_pos (by exact_mod_cast hBpos) 2)
  have hlt : (2 * (B : ℝ≥0) - 1) / (2 * (B : ℝ≥0) ^ 2) <
      (2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2 := by
    rw [show (2 * (B : ℝ≥0) - 1) / (2 * (B : ℝ≥0) ^ 2) =
        ((2 * (B : ℝ≥0) - 1) / (B : ℝ≥0) ^ 2) / 2 by ring]
    exact half_lt_self h1
  exact ⟨PrimeOrderGroupFamily.not_blindedCDHGame_succWithin_lt F setup _ _ 2 () B
      F.isPPT_blindedZeroAdversary hB hlt,
    PrimeOrderGroupFamily.not_blindedCDHPairGame_succWithin_lt F setup _ _ 2 () B
      F.isPPT_blindedPairZeroAdversary hB hlt⟩

example (setup : ℕ → PMF schnorrGroups.Desc) (B : ℕ)
    (hord : ∀ d ∈ (setup 2).support, 3 ≤ schnorrGroups.order d ∧ schnorrGroups.order d ≤ B) :
    ¬ Game.SuccWithin (schnorrGroups.listCDHGame setup (fun n => n + 1))
        (fun _ (_ : Unit) adv => adv.IsPPT)
        (fun _ _ => (2 : ℝ≥0) / B) := by
  obtain ⟨d₀, hd₀⟩ := (setup 2).support_nonempty
  have hBpos : (0 : ℝ≥0) < B := by
    have h1 := (hord d₀ hd₀).1
    have h2 := (hord d₀ hd₀).2
    exact_mod_cast (by omega : 0 < B)
  have hlt : (2 : ℝ≥0) / B < ((3 : ℕ) : ℝ≥0) / B :=
    div_lt_div_of_pos_right (by norm_num) hBpos
  exact PrimeOrderGroupFamily.not_listCDHGame_succWithin_lt schnorrGroups setup (fun n => n + 1)
    (fun n => n + 1) _ _ 2 () B (schnorrGroups.isPPT_enumListAdversary (by polytime))
    le_rfl hord hlt

/-! ### 2. Fixed-group transfers and even-order DDH `IndistinguishableWithin` break -/

example (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (CDHWithin : ℕ → ℕ → ((n : ℕ) → G n → G n → ProbComp (G n)) → Prop) (ε : ℕ → ℕ → ℝ≥0)
    (hcdh : Game.SuccWithin (fun adv n => ProbComp.eval (cdhExperiment (q n) (g n) (adv n)))
      CDHWithin ε) :
    Game.SuccWithin
        (fun (adv : (n : ℕ) → G n → G n → G n → G n → ProbComp (BlindedCDHAnswer (q n) (G n)))
          n => ProbComp.eval (blindedCDHExperiment (q n) (g n) (adv n)))
        (fun n r adv => CDHWithin n r (fun m => blindedCDHToCDH (q m) (g m) (adv m))) ε ∧
      Game.SuccWithin
        (fun (adv : (n : ℕ) → G n → G n → ProbComp (List (G n))) n =>
          ProbComp.eval (listCDHExperiment (q n) (g n) (n + 1) (adv n)))
        (fun n r adv => CDHWithin n r
          (fun m => listCDHToCDH (g m) (Fin.val <$> ProbComp.unifFin m) (adv m)))
        (fun n r => (n + 1 : ℕ) * ε n r) :=
  ⟨fixedBlindedCDH_succWithin_of_cdh q g CDHWithin _ ε hcdh (fun _ r => r) fun _ _ _ h => h,
    fixedListCDH_succWithin_of_cdh q g (fun n => n + 1) CDHWithin _ ε hcdh (fun _ r => r)
      fun _ _ _ h => h⟩

private abbrev EvenModDesc : Type := {q : ℕ // q ≠ 0}

private def encEvenMod : EvenModDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

private theorem poly_evenMod : ComputableInPolyTime Subtype.val encEvenMod encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

private def evenResidueGroups : CyclicGroupFamily where
  Desc := EvenModDesc
  encDesc := encEvenMod
  order q := q.val
  order_ne_zero q := q.property
  Carrier q := ZMod q.val
  generator _ := 1
  card_carrier q := Nat.card_zmod q.val
  smul_generator_injective _ a b h := by simpa only [smul_eq_mul, mul_one] using h
  encode _ x := x.val.bits
  encode_injective q _ _ h := by
    have : NeZero q.val := ⟨q.property⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add | (q, x, y) => ((ofBits x + ofBits y) % q.val).bits
  add_encode q x y := by
    have : NeZero q.val := ⟨q.property⟩
    simp only [ofBits_bits, ZMod.val_add]
  smul | (q, a, x) => (a * ofBits x % q.val).bits
  smul_encode q a x := by
    have : NeZero q.val := ⟨q.property⟩
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := poly_evenMod
  computableInPolyTime_generator := by
    simp only [ZMod.val_one_eq_one_mod]
    exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1)
      poly_evenMod).encoding_comp
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encEvenMod (encProd encBits encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (poly_evenMod.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encEvenMod (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (poly_evenMod.comp hp.fst')).encoding_comp

private noncomputable def evenOrderSetup (n : ℕ) : PMF evenResidueGroups.Desc :=
  PMF.pure ⟨2 * (n + 1), by omega⟩

example (n : ℕ) :
    Game.advantage
      (evenResidueGroups.ddhRealGame evenOrderSetup
        (CyclicGroupFamily.ddhParityDistinguisher evenResidueGroups) n)
      (evenResidueGroups.ddhRandomGame evenOrderSetup
        (CyclicGroupFamily.ddhParityDistinguisher evenResidueGroups) n) = 1 / 2 :=
  CyclicGroupFamily.advantage_ddhParityDistinguisher_eq_half evenResidueGroups evenOrderSetup n
    fun d hd => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
      exact even_two_mul (n + 1)

example :
    ¬ Game.IndistinguishableWithin
        (evenResidueGroups.ddhRealGame evenOrderSetup)
        (evenResidueGroups.ddhRandomGame evenOrderSetup)
        (fun _ (_ : Unit) D => D.IsPPT) (fun _ _ => (1 : ℝ≥0) / 4) :=
  CyclicGroupFamily.not_ddh_indistinguishableWithin_lt evenResidueGroups evenOrderSetup _ _ 0 ()
    (CyclicGroupFamily.isPPT_ddhParityDistinguisher evenResidueGroups)
    (fun d hd => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
      exact even_two_mul 1)
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteDhBlindedListEven
