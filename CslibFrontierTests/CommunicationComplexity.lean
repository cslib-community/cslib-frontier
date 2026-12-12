/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner, Edward Lockhart
-/

import CslibFrontier.Computability.Communication.BSM.Computability
import CslibFrontier.Computability.Communication.BSM.PolynomialDegree
import CslibFrontier.Computability.Communication.Forcing
import CslibFrontier.Computability.Communication.Functions
import CslibFrontier.Computability.Communication.OneOut
import CslibFrontier.Computability.Communication.OneOutRectangle
import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Probability.IID.Distinct
import Mathlib.Data.ZMod.Basic

/-!
Consolidated tests for two-party communication complexity: deterministic leaf rectangles, fooling
sets, rank bounds, forcing/steering and one-out rectangle solvers, and bounded simultaneous
messages (BSM).
-/

namespace CommunicationComplexityTests

open Cslib Cslib.Communication

/-! ### Leaf rectangles -/

/-- Alice sends her bit; on `true`, Bob sends his. -/
private def small : Protocol Bool Bool (Fin 3) :=
  .alice id (.output 0) (.bob id (.output 1) (.output 2))

example : small.leafCount = 3 := rfl
example : small.depth = 2 := rfl
example : (small.leaf false true).val = 0 := rfl
example : (small.leaf true false).val = 1 := rfl
example : (small.leaf true true).val = 2 := rfl

/-- The last leaf. -/
private def last : Fin small.leafCount := ⟨2, by decide⟩

example : small.leafOutput last = 2 := rfl

-- The rectangle of the last leaf is `{true} × {true}`.
example : true ∈ small.leafAlice last ∧ true ∈ small.leafBob last :=
  Protocol.leaf_eq_iff.mp (rfl : small.leaf true true = last)

example : false ∉ small.leafBob last := fun h =>
  absurd (Protocol.leaf_eq_iff.mpr ⟨(Protocol.leaf_eq_iff.mp
    (rfl : small.leaf true true = last)).1, h⟩) (by decide)

/-! ### The trivial protocol and the boundary `n = 0` -/

-- Without any bits, equality is constant and needs no communication: `0 < n` is needed.
example : Protocol.ecomplexity (fun (x y : BitString 0) b => equality x y = b) Set.univ
    Set.univ = 0 := by
  refine le_antisymm ?_ bot_le
  have := Protocol.ecomplexity_le_depth (p := (.output true : Protocol (BitString 0) _ _))
    (R := fun (x y : BitString 0) b => equality x y = b) (A := Set.univ) (B := Set.univ)
    (fun x _ y _ => by simp [equality, Subsingleton.elim x y])
  simpa using this

/-! ### Fooling sets -/

-- A pair off the diagonal cannot be added: `{(0, 0), (0, 1)}` is not a fooling set for equality.
example : ¬ IsFoolingSet (equality : Fin 2 → Fin 2 → Bool) true {(0, 0), (0, 1)} := by
  intro h
  have := h.1 (0, 1) (by simp)
  simp [equality] at this

-- By `isFoolingSet_disjointness`, a protocol computing disjointness on `BitString 3` has at least
-- `8` leaves labelled `true`, one for each complementary pair `(x, !x)`.
example (p : Protocol (BitString 3) (BitString 3) Bool) (hp : p.run = disjointness) :
    8 ≤ (Finset.univ.filter fun i => p.leafOutput i = true).card := by
  have h := (isFoolingSet_disjointness (Finset.univ : Finset (BitString 3))).card_le hp
  rwa [Finset.card_image_of_injective _ fun x y h => congrArg Prod.fst h,
    Finset.card_univ, BitString.card] at h

/-! ### The rank bound -/

-- The communication matrix of equality is the identity, so the rank bound gives `n` bits.
example (n : ℕ) : (n : ℕ∞) ≤
    Protocol.ecomplexity (fun (x y : BitString n) b => equality x y = b) Set.univ Set.univ := by
  have h := clog_rank_le_ecomplexity ℝ (equality : BitString n → BitString n → Bool)
  have hM : communicationMatrix ℝ (equality : BitString n → BitString n → Bool) = 1 := by
    ext x y
    simp [equality, Matrix.one_apply]
  rwa [hM, Matrix.rank_one, BitString.card, Nat.clog_pow _ _ one_lt_two] at h

/-! ### Named functions -/

-- Every protocol computing greater-than on 3-bit binary numerals sends at least 4 bits.
example (p : Protocol (BitString 3) (BitString 3) Bool)
    (hp : p.Solves
      (fun x y b => greaterThan (BitString.equivFin 3 x) (BitString.equivFin 3 y) = b)
      Set.univ Set.univ) :
    4 ≤ p.depth := by
  have h := Protocol.ecomplexity_le_depth hp
  rw [ecomplexity_greaterThan (by decide)] at h
  exact_mod_cast h

-- Any protocol computing the inner product on 3-bit strings has at least 9 leaves, hence depth at
-- least 4.
example (p : Protocol (BitString 3) (BitString 3) Bool) (hp : p.run = fun x y => x ⬝ᵥ y) :
    4 ≤ p.depth := by
  have h := (two_pow_lt_leafCount_of_run_eq_dotProduct hp).trans_le p.leafCount_le_two_pow_depth
  rw [Fintype.card_fin] at h
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h

-- Equality on a five-element set needs three bits.
example (p : Protocol (Fin 5) (Fin 5) Bool) (hp : p.run = equality) : 3 ≤ p.depth := by
  have h := card_lt_two_pow_of_run_eq_equality (by decide) hp
  rw [Fintype.card_fin] at h
  by_contra hd
  have : 2 ^ p.depth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end CommunicationComplexityTests

namespace CslibFrontierTests.CommunicationOneOut
open Cslib.Communication Protocol

/-- All four output pairs are different leaf occurrences. The original messages are constant;
steering must replace them to meet the two input-dependent goals. -/
def tree : Protocol Bool Bool (Bool × Bool) :=
  .alice (fun _ => false)
    (.bob (fun _ => false) (.output (false, false)) (.output (false, true)))
    (.bob (fun _ => false) (.output (true, false)) (.output (true, true)))

example (x y : Bool) :
    (tree.steer (fun x z => z.1 = x) (fun y z => z.2 = y)).run x y = (x, y) := by
  have h := run_steer tree (fun x z => z.1 = x) (fun y z => z.2 = y) x y
    (by cases x <;> simp [tree, CanForce]) (by cases y <;> simp [tree, CanForce])
  exact Prod.ext h.1 h.2

example : ¬ tree.CanForce true (fun z => z.2 = true) := by simp [tree, CanForce]
example : tree.CanForce false (fun z => z.2 = true) := by simp [tree, CanForce]

example : OneOut.Relation (fun x y z : Fin 2 => x = z ∧ y = z)
    (Function.Embedding.refl _) (Function.Embedding.refl _) ⟨0, 0⟩ := ⟨rfl, rfl⟩

example : ¬ OneOut.Relation (fun x y z : Fin 2 => x = z ∧ y = z)
    (Function.Embedding.refl _) (Function.Embedding.refl _) ⟨0, 1⟩ := by
  simp [OneOut.Relation]

/-- Equal output values do not identify the two leaf occurrences. -/
example :
    ((Protocol.alice id (.output false) (.output false) : Protocol Bool Bool Bool).labelLeaves.run
      false false) ≠
    ((Protocol.alice id (.output false) (.output false) : Protocol Bool Bool Bool).labelLeaves.run
      true false) := by
  simp [labelLeaves]

/-- No indexed output exists when there are no instances. -/
example (z : OneOut.Answer 0 Bool) : False := Fin.elim0 z.index

end CslibFrontierTests.CommunicationOneOut

namespace CslibFrontierTests.CommunicationOneOutRectangle
open Cslib.Communication Protocol OneOut
open Cslib.Probability

/-- A protocol computing equality, with both players sending one bit. -/
def eqProtocol : Protocol Bool Bool Bool :=
  .alice id
    (.bob id (.output true) (.output false))
    (.bob id (.output false) (.output true))

/-- The one-element injective tuple for a supplied input bit. -/
def singleton (a : Bool) : Fin 1 ↪ Bool := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Original protocol on legal injective tuples. -/
def original := atCoordinate eqProtocol (0 : Fin 1)

private theorem original_correct : original.Solves (Relation (fun a b z => z = decide (a = b)))
    Set.univ Set.univ := by
  apply solves_atCoordinate
  intro a _ b _
  cases a <;> cases b <;> rfl

private theorem alice_mem (a : Bool) : a ∈ aliceSide original 0 ∅ := by
  have h := canForce_aliceProjection original (singleton a)
  apply (original.labelLeaves.canForce_mono true ?_) h
  intro w hw
  change a ∈ aliceProjection original w at hw
  simpa [aliceGoal, Fin.eq_zero] using hw

private theorem bob_mem (b : Bool) : b ∈ bobSide original 0 ∅ := by
  have h := canForce_bobProjection original (singleton b)
  apply (original.labelLeaves.canForce_mono false ?_) h
  intro w hw
  change b ∈ bobProjection original w at hw
  simpa [bobGoal, Fin.eq_zero] using hw

/-- The newly compiled single-input protocol solves equality on every original input pair. -/
example (a b : Bool) : (rectangleProtocol original 0 ∅).run a b = decide (a = b) :=
  rectangleProtocol_solves original_correct 0 ∅ a (alice_mem a) b (bob_mem b)

example : (rectangleProtocol original 0 ∅).depth = 2 := by
  simp [original, eqProtocol]

/-- No repetition is possible for a single draw, even from a point mass. -/
example : ((Cslib.Probability.PMF.iid (PMF.pure true) 1).toOuterMeasure
    {x | ¬ Function.Injective x}).toReal = 0 := by
  have h := Cslib.Probability.PMF.iid_not_injective_le (PMF.pure true) 1
  have hz : ((Cslib.Probability.PMF.iid (PMF.pure true) 1).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ 0 := by
    simpa only [show (1 : ℕ).choose 2 = 0 from rfl, Nat.cast_zero, zero_mul] using h
  exact le_antisymm hz ENNReal.toReal_nonneg

/-- A nonuniform source still satisfies the atom-mass estimate; no uniformity hypothesis. -/
example (μ : PMF Bool) (h : ∀ a, (μ a).toReal ≤ (3 / 4 : ℝ)) :
    ((Cslib.Probability.PMF.iid μ 2).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤ 3 / 4 := by
  simpa only [show (2 : ℕ).choose 2 = 1 from rfl, Nat.cast_one, one_mul] using
    Cslib.Probability.PMF.iid_not_injective_le_of_mass_le μ 2 h

/-- The light-atom hypotheses have a nonempty instance, including the exact two-draw boundary. -/
example :
    (3 / 2 : ℝ) ≤
      ((Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin 4)) 2).toOuterMeasure
        {x | Function.Injective x}).toReal +
      ((Cslib.Probability.PMF.iid (PMF.uniformOfFintype (Fin 4)) 2).toOuterMeasure
        {x | Function.Injective x}).toReal := by
  have hmass (a : Fin 4) :
      ((PMF.uniformOfFintype (Fin 4)) a).toReal ≤ (((2 : ℕ) : ℝ) ^ 2)⁻¹ := by
    norm_num [PMF.uniformOfFintype_apply]
  convert Cslib.Probability.PMF.iid_injective_pair_ge
    (PMF.uniformOfFintype (Fin 4)) (PMF.uniformOfFintype (Fin 4)) 2 (by omega)
    hmass hmass using 1; norm_num

end CslibFrontierTests.CommunicationOneOutRectangle

namespace CslibFrontierTests.CommunicationBSM

open Cslib.Communication Cslib.Communication.BSM Cslib.BitString

/-- Positive witness: the equality language `{(x, x)}` is recursively enumerable and hence
BSM-computable with message size `2 * n + 1`. -/
example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst = p.snd} := by
  refine bsmComputable_of_re ?_
  have hprim : PrimrecPred (fun p : List Bool × List Bool => p.fst = p.snd) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  exact hprim.computablePred.to_re

/-- Complement and co-RE client checks: the disequality language `{(x, y) | x ≠ y}` is
BSM-computable with message size `2 * n + 1`, via both `BSMComputable.compl` and
`bsmComputable_of_coRE`. -/
example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst ≠ p.snd} := by
  have heq : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst = p.snd} :=
    bsmComputable_of_re (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re
  exact heq.compl

example : BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.fst ≠ p.snd} := by
  refine bsmComputable_of_coRE ?_
  have hprim : PrimrecPred (fun p : List Bool × List Bool => p.fst = p.snd) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  simpa [Set.compl_ofPred] using hprim.computablePred.to_re

/-- Negative boundary check: equality is not BSM-computable with `0`-bit messages, since Alice and
Bob must send `[]` on every input. -/
example : ¬ BSMComputable (fun _ => 0) {p : List Bool × List Bool | p.fst = p.snd} := by
  rintro ⟨alice, bob, carol, ha, hb, _, hcorr⟩
  have ha0 : alice [false] = [] := List.eq_nil_of_length_eq_zero (ha [false])
  have hb0 : bob [false] = [] := List.eq_nil_of_length_eq_zero (hb [false])
  have hb1 : bob [true] = [] := List.eq_nil_of_length_eq_zero (hb [true])
  obtain ⟨b0, hb0_mem, hb0_iff⟩ := hcorr [false] [false]
  obtain ⟨b1, hb1_mem, hb1_iff⟩ := hcorr [false] [true]
  rw [ha0, hb0] at hb0_mem
  rw [ha0, hb1] at hb1_mem
  have hbeq : b0 = b1 := Part.mem_unique hb0_mem hb1_mem
  have ht : b0 = true := hb0_iff.mpr rfl
  have hf : b1 ≠ true := fun h => by
    have hEq : ([false] : List Bool) = [true] := hb1_iff.mp h
    cases hEq
  exact hf (hbeq ▸ ht)

/-- Positive witness ([BogdanovEtAl2023], §4): over `ZMod 2`, `AND_n`
(`x_1 · ... · x_n · y_1 · ... · y_n`) has a `1`-bit polynomial BSM protocol of degree `2`. -/
example (n : ℕ) :
    Nonempty (PolyBSMProtocol (ZMod 2) 1 2
      (fun x y : Fin n → Bool =>
        decide (∀ i, x i = true) && decide (∀ j, y j = true))) := by
  refine ⟨⟨fun x _ => decide (∀ i, x i = true), fun y _ => decide (∀ j, y j = true),
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0), ?_, ?_⟩⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · intro x y
    simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    cases decide (∀ i, x i = true) <;> cases decide (∀ j, y j = true) <;> simp [bitVal]

/-- Negative boundary check: over any field `F`, no `0`-bit polynomial BSM protocol of any degree
`d` computes `1`-bit equality, so `polyBSMDeg` and `maxPolyBSMDeg` both equal `⊤` in `ℕ∞`. -/
example (F : Type*) [Field F] (d : ℕ) :
    IsEmpty (PolyBSMProtocol F 0 d (equality (X := Fin 1 → Bool))) :=
  ⟨fun P => by
    have h := two_pow_le_of_polyBSMProtocol_equality P
    simp at h⟩

example (F : Type*) [Field F] :
    polyBSMDeg F 0 (equality (X := Fin 1 → Bool)) = ⊤ ∧ maxPolyBSMDeg F 1 0 = ⊤ := by
  have htop : polyBSMDeg F 0 (equality (X := Fin 1 → Bool)) = ⊤ :=
    (polyBSMDeg_eq_top_iff F).mpr fun d =>
      ⟨fun P => by
        have h := two_pow_le_of_polyBSMProtocol_equality P
        simp at h⟩
  exact ⟨htop, eq_top_iff.mpr (htop ▸ polyBSMDeg_le_maxPolyBSMDeg F _)⟩

example : (maxPolyBSMDeg (ZMod 2) 3 5 : ENNReal) ≤
    ENNReal.ofReal (12 * (3 : ℝ) / Real.logb 2 ((5 : ℝ) / (3 : ℝ))) := by
  simpa using maxPolyBSMDeg_le_twelve_mul_div_logb (ZMod 2) (n := 3) (m := 5)
    (by decide) (by decide) (by decide)

example : ∀ f : (Fin 3 → Bool) → (Fin 3 → Bool) → Bool,
    Nonempty (PolyBSMProtocol (ZMod 2) 6 36 f) := by
  refine (maxPolyBSMDeg_le_iff (ZMod 2)).mp ?_
  have h := maxPolyBSMDeg_le_twelve_mul_div_logb (ZMod 2) (n := 3) (m := 6)
    (by decide) (by decide) (by decide)
  have hrhs : 12 * ((3 : ℕ) : ℝ) / Real.logb 2 (((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (36 : ℕ) := by
    have hdiv : ((6 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 2 := by norm_num
    rw [hdiv, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [hrhs, ENNReal.ofReal_natCast] at h
  exact ENat.toENNReal_le.mp h

example (F : Type*) [Field F] : ENNReal.ofReal ((3 : ℝ) / Real.logb 2 ((5 : ℝ) + 1)) ≤
    (polyBSMDeg F 5 (equality (X := Fin 3 → Bool)) : ENNReal) ∧
    ENNReal.ofReal ((3 : ℝ) / Real.logb 2 ((1 : ℝ) + 1)) ≤
      (polyBSMDeg F 1 (equality (X := Fin 3 → Bool)) : ENNReal) :=
  ⟨by simpa using div_logb_le_polyBSMDeg_equality F (n := 3) (m := 5) (by decide),
   by simpa using div_logb_le_polyBSMDeg_equality F (n := 3) (m := 1) (by decide)⟩

end CslibFrontierTests.CommunicationBSM
