/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete
public import CslibFrontier.Crypto.Computational.MerkleTree.Concrete
public import CslibFrontier.Crypto.Computational.TreeSignature.Concrete
public import CslibFrontier.Crypto.Computational.Stretch.Concrete
import Mathlib.Tactic.NormNum

/-!
# Checked tests for concrete Lamport, Merkle, tree-signature, and PRG-stretch security

Exercises `CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete`,
`CslibFrontier.Crypto.Computational.MerkleTree.Concrete`,
`CslibFrontier.Crypto.Computational.TreeSignature.Concrete`, and
`CslibFrontier.Crypto.Computational.Stretch.Concrete` through ordinary `module` imports:

1. Non-vacuity: a constant function is not concretely one-way, and a constant hash is not
   concretely collision resistant, below error `1`, against every challenge-length time
   predicate.
2. Concrete numerical instantiations: `128`-bit Lamport signatures (`2 ^ (-119)`), `256`-bit Merkle
   position binding at every depth (`2 ^ (-128)`), `2 ^ 20` one-bit expansions of a `128`-bit PRG
   (`2 ^ (-107)`), and the error of a height-`64` tree signature against `2 ^ 20` queries
   (`2 ^ (-24)`), together with the zero-query and zero-expansion boundaries.
3. End-to-end asymptotic recovery of `PseudorandomGenerator` stretch, one-time EUF-CMA security of
   `lamportScheme`, and `MerklePositionBinding` from concrete premises.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Non-vacuity of the concrete premises -/

/-- Every uniform strict PPT program runs within some finite number of steps on all auxiliary
inputs of length at most `auxLen n`. -/
private theorem exists_withinTimeUpTo_of_isPPT {β : Type} {output : β ↪ List Bool}
    {program : ℕ → List Bool → ProbComp β} (hprogram : IsPPT output program)
    (auxLen : ℕ → ℕ) (n : ℕ) : ∃ t, Game.WithinTimeUpTo output auxLen n t program := by
  obtain ⟨T, -, hT⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hprogram
  exact ⟨(Finset.range (auxLen n + 1)).sup (T n), T, fun m hm =>
    Finset.le_sup (f := T n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)), hT⟩

/-- The inverter that always answers the empty word. -/
def emptyInverter : Inverter := fun _ _ => pure []

theorem isPPT_emptyInverter : IsPPT encBits emptyInverter :=
  (ComputableInPolyTime.const []).isPPT

/-- The constant function `fun _ => []` is not concretely one-way below error `1`: the empty
answer is always a preimage. -/
theorem not_succWithin_inversionGameOn_const (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin
      (fun B n => ProbComp.eval (inversionGameOn (fun _ => []) (fun _ _ => true) B n))
      (Game.WithinTimeUpTo encBits auxLen) ε := by
  intro h
  obtain ⟨t, ht⟩ := exists_withinTimeUpTo_of_isPPT isPPT_emptyInverter auxLen 0
  have hwin := h 0 t emptyInverter ht
  have heval : ProbComp.eval (inversionGameOn (fun _ => []) (fun _ _ => true) emptyInverter 0) =
      PMF.pure true := by
    simp [inversionGameOn, emptyInverter]
  dsimp only at hwin
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hwin
  exact lt_irrefl _ (hwin.trans_lt (hε 0 t))

/-- The collision finder that always outputs the pair `([], [true])`. -/
def constFinder : CollisionFinder := fun _ _ => pure ([], [true])

theorem isPPT_constFinder : IsPPT (encProd encBits encBits) constFinder :=
  (ComputableInPolyTime.const ([], [true])).isPPT

/-- The constant hash `fun _ _ => []` is not concretely collision resistant below error `1`. -/
theorem not_succWithin_collisionGame_const (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hε : ∀ n t, ε n t < 1) :
    ¬ Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame (fun _ _ => []) (fun _ _ => true) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) auxLen) ε := by
  intro h
  obtain ⟨t, ht⟩ := exists_withinTimeUpTo_of_isPPT isPPT_constFinder auxLen 0
  have hwin := h 0 t constFinder ht
  have heval : ProbComp.eval (collisionGame (fun _ _ => []) (fun _ _ => true) constFinder 0) =
      PMF.pure true := by
    simp [collisionGame, constFinder, isCollision]
    rfl
  dsimp only at hwin
  rw [heval, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hwin
  exact lt_irrefl _ (hwin.trans_lt (hε 0 t))

/-! ### 2. Concrete numerical instantiations and boundaries -/

/-- `128`-bit Lamport signatures: a `2 ^ (-128)`-hard function gives forging probability at most
`2 ^ (-119)`, the slot-guessing loss being `dyadicSize 256 = 512`. -/
theorem lamport_128bit_bound {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {valid : ℕ → List Bool → Bool}
    {auxLen : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) ε)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (hε : ∀ t, ε 128 t ≤ 1 / 2 ^ 128) (adversary : Forger) {t : ℕ}
    (ht : Game.WithinTimeUpTo encBits auxLen 128 t (lamportInverter f hf adversary)) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary 128)) ≤
      1 / 2 ^ 119 := by
  refine (succProbability_eufOneTimeGame_lamport_le_of_withinTimeUpTo hf hOW hvalid adversary
    ht).trans ((mul_le_mul_of_nonneg_left (hε t) zero_le).trans_eq ?_)
  rw [dyadicSize, show 2 * 128 = 2 ^ 8 by norm_num, Nat.log_pow (by norm_num)]
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

/-- `256`-bit Merkle position binding: a `2 ^ (-128)`-hard hash gives binding probability at most
`2 ^ (-128)` at every tree depth, with no loss. -/
theorem merkle_256bit_bound {H : List Bool → List Bool → List Bool}
    {leafSpace : ℕ → List Bool → Bool} (hlen : ∀ k x, (H k x).length = k.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) ε)
    (hε : ∀ t, ε 256 t ≤ 1 / 2 ^ 128) (adversary : MerkleBindingAdversary) {t : ℕ}
    (ht : Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n) 256 t
      (merkleCollisionFinder H adversary)) :
    Game.succProbability (ProbComp.eval (merkleBindingGame H leafSpace adversary 256)) ≤
      1 / 2 ^ 128 :=
  (succProbability_merkleBindingGame_le_of_withinTimeUpTo hlen hCR adversary ht).trans (hε t)

/-- `2 ^ 20` one-bit expansions of a `2 ^ (-128)`-secure `128`-bit generator: the stretched
generator has advantage at most `2 ^ (-107)`, the dyadic loss being `2 ^ 21`. -/
theorem stretch_128bit_bound {generator : List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) ε)
    (hε : ∀ t, ε 128 t ≤ 1 / 2 ^ 128) (adversary : Distinguisher) {t : ℕ}
    (ht : Game.WithinTimeUpTo encBool (fun n => n + 1) 128 t
      (PRGStretch.reduction generator (fun _ => 2 ^ 20) adversary)) :
    Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch generator fun _ => 2 ^ 20) adversary 128))
        (ProbComp.eval (prgIdealGame (fun n => n + 2 ^ 20) adversary 128)) ≤
      1 / 2 ^ 107 := by
  refine (PRGStretch.advantage_le_of_withinTimeUpTo hprg (fun _ => 2 ^ 20) adversary
    ht).trans ((mul_le_mul_of_nonneg_left (hε t) zero_le).trans_eq ?_)
  rw [Nat.log_pow (by norm_num)]
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

/-- Zero expansions of any generator leave every distinguisher with advantage exactly `0`. -/
theorem stretch_zero_expansions (generator : List Bool → List Bool) (adversary : Distinguisher)
    (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prgRealGame (PRGStretch.stretch generator fun _ => 0) adversary n))
        (ProbComp.eval (prgIdealGame (fun n => n + 0) adversary n)) = 0 :=
  le_antisymm (PRGStretch.indistinguishableWithin_stretch_zero generator
    (fun _ (_ : Unit) _ => True) n () adversary trivial) zero_le

/-- Parameter selection for a height-`64` binary tree signature against `2 ^ 20` signing queries:
with `2 ^ (-128)`-secure coins and indexed signatures, the concrete error of
`TreeSignature.succWithin_eufCmaGame_scheme` with slot budget `2 ^ 20 * 64` is at most `2 ^ (-24)`,
the birthday term `(2 ^ 20) ^ 2 / 2 ^ 65` dominating the planted-node loss `dyadicSize (2 ^ 26)`. -/
theorem tree_height64_error_bound {εPrf εSig : ℝ≥0} (hPrf : εPrf ≤ 1 / 2 ^ 128)
    (hSig : εSig ≤ 1 / 2 ^ 128) :
    εPrf + dyadicSize (2 ^ 20 * 64) * εSig + ((2 ^ 20 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (64 + 1) ≤
      1 / 2 ^ 24 := by
  have hdy : dyadicSize (2 ^ 20 * 64) = 2 ^ 27 := by
    rw [dyadicSize, show (2 ^ 20 * 64 : ℕ) = 2 ^ 26 by norm_num, Nat.log_pow (by norm_num)]
  rw [hdy]
  calc εPrf + ((2 ^ 27 : ℕ) : ℝ≥0) * εSig + ((2 ^ 20 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (64 + 1)
      ≤ 1 / 2 ^ 128 + ((2 ^ 27 : ℕ) : ℝ≥0) * (1 / 2 ^ 128) +
          ((2 ^ 20 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (64 + 1) := by gcongr
    _ ≤ 1 / 2 ^ 24 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num

/-- With no signing queries the birthday term of the tree-signature bound vanishes. -/
theorem tree_zero_queries_birthday (depth : ℕ) :
    ((0 : ℕ) ^ 2 : ℝ≥0) / 2 ^ (depth + 1) = 0 := by
  simp

/-! ### 3. End-to-end asymptotic recovery from concrete premises -/

/-- Concrete one-bit PRG security, concrete one-wayness, and concrete collision resistance, each
with error negligible along polynomial schedules, give polynomial PRG stretch, one-time EUF-CMA
security of Lamport signatures, and Merkle position binding. -/
theorem asymptotic_suite_from_concrete {generator f : List Bool → List Bool}
    {H : List Bool → List Bool → List Bool} {leafSpace : ℕ → List Bool → Bool}
    {valid : ℕ → List Bool → Bool} {count auxLen : ℕ → ℕ}
    {εPrg εOw εCr : ℕ → ℕ → ℝ≥0}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hgenLen : ∀ seed, (generator seed).length = seed.length + 1)
    (hcount : ComputableInPolyTime count encUnary encUnary) (hpositive : ∀ n, 0 < count n)
    (hprg : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame generator a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun n => n + 1) a n))
      (Game.WithinTimeUpTo encBool (fun n => n + 1)) εPrg)
    (hprgNeg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => εPrg n (T n)))
    (hf : ComputableInPolyTime f encBits encBits) (haux : PolynomiallyBounded auxLen)
    (hOW : Game.SuccWithin (fun B n => ProbComp.eval (inversionGameOn f valid B n))
      (Game.WithinTimeUpTo encBits auxLen) εOw)
    (hOwNeg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => εOw n (T n)))
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    (hCR : Game.SuccWithin
      (fun B n => ProbComp.eval (collisionGame H (merkleHashDomain leafSpace) B n))
      (Game.WithinTimeUpTo (encProd encBits encBits) (fun n => n)) εCr)
    (hCrNeg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => εCr n (T n))) :
    PseudorandomGenerator (PRGStretch.stretch generator count) (fun n => n + count n) ∧
      (lamportScheme f hf).OneTimeEUFCMA ∧ MerklePositionBinding H leafSpace :=
  ⟨PRGStretch.pseudorandomGenerator_of_withinTimeUpTo hgen hgenLen hcount hpositive hprg hprgNeg,
    oneTimeEUFCMA_lamport_of_succWithinTimeUpTo hf haux hOW hOwNeg hvalid,
    merklePositionBinding_of_succWithinTimeUpTo hH hlen hCR hCrNeg⟩

end CslibFrontierTests.Crypto.ConcreteOtsTreeMerkleStretch
