/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Concrete
public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete

/-!
# Concrete security instantiations and non-vacuity checks for Sigma, Chaum–Pedersen, and ZK

Each client below separates what is unconditionally instantiated here from any external assumption:

* **Interactive Sigma protocols (`SigmaProtocol.Concrete`)**:
  - Concrete `ZMod 3` linear protocol `zmod3Protocol` on `(ZMod 3) × (ZMod 3)`: `k`-fold parallel
    soundness `(1 / 3) ^ (k n)` on the false statement `()` in both plain-model `verifierAcceptGame`
    and word `acceptanceGame`, plus `AND` and `parallelRepetition` Attack Game 20.4 SHVZK
    `Game.IndistinguishableWithin` on the satisfiable instance `zmod3ValidProtocol`
    (witnessed by `zmod3Map () 1 = (1, 0)`, all unconditional).
  - Non-vacuity boundary refutations: `Unit` challenge space (`|C| = 1`) and `k = 0` parallel
    repetition both refute `Game.SuccWithin ... (fun _ _ => 1 / 2)` with explicit witness
    `constantProver` (unconditional).
* **Chaum–Pedersen in `schnorrGroups` (`ChaumPedersenProtocol.Concrete`)**:
  - Explicit Schnorr group `d23` of prime order `11` modulo `23`:
    concrete `(k n) * (1 / 2) ^ n + (k n) * (1 / 2) ^ n` Attack Game 20.4 SHVZK
    `Game.IndistinguishableWithin` under parallel repetition (unconditional),
    concrete `(1 / 11) ^ (k n)` parallel soundness `Game.SuccWithin` on the explicit non-DH
    triple `(2 • g, 3 • g, 1 • g)` (unconditional), and concrete tightness refutation at
    `((1 / 11) ^ (k 0)) / 2` via `chaumPedersenZeroProver` (unconditional).
  - Checked conditional PoK transfer helper client
    `succWithin_acceptanceGame_chaumPedersenProb_of_reduction_le`, explicitly isolating the
    reduction-side `knowledgeExtractor` premise `hext` from the derived
    `1 / 11 + 2 * (1 / 2) ^ n + √(ε_ext n r)` bound.
* **Zero-Knowledge amplification (`ZeroKnowledge.Concrete`)**:
  - Sequential soundness `(1 / 3) ^ (k n)` in `Game.SuccWithin` for `zkProofOfReduction` and
    `levinZKProof` (unconditional given PRG `hG`, Karp/Levin reduction, and `false` instance).
  - Concrete sequentially amplified GMW view transfer
    `indistinguishableWithin_gmwSeqView_of_reduction_le` for `GMW.gmwSeqProver` vs
    `GMW.gmwSeqSimulator` (explicitly parameterized by a reduction-level PRG bound `hprg` on
    `gmwSeqViewReduction`).
  - Non-vacuity boundary refutation at `k = 0`: `not_succWithin_replicate_zero` refutes
    `Game.SuccWithin ... (fun _ _ => 1 / 2)` for an explicit verifier and `Prover.const []`
    (unconditional).
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Cslib.Interactive Cslib.Complexity Logic.PL Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete `ZMod 3` Sigma protocol parallel soundness, SHVZK, and refutations -/

private noncomputable def zmod3Map : Unit → ZMod 3 →ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
  fun _ =>
    { toFun := fun r => (r, 0)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

private noncomputable def zmod3Protocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)

private lemma zmod3_specialSoundness :
    zmod3Protocol.SpecialSoundness (fun x _ => zmod3Map () x = (0, 1))
      (linearExtract (Function.Embedding.refl _)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact linear_specialSoundness zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)

private lemma zmod3_not_mem :
    () ∉ language (Function.swap (fun x _ => zmod3Map () x = (0, 1))) := by
  rintro ⟨x, hx⟩
  simp only [Function.swap, zmod3Map, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hx
  exact absurd hx.2 (by decide)

private def encZMod3 : ZMod 3 ↪ List Bool :=
  ⟨fun x => encNat x.val, fun a b h => by
    have : a.val = b.val := encNat.injective h
    exact ZMod.val_injective 3 this⟩

private def zmod3Encoding :
    Encoding Unit (fun _ => Unit) (fun _ => ZMod 3 × ZMod 3) (fun _ => ZMod 3)
      (fun _ => ZMod 3) where
  index := encUnit
  statement _ := encUnit
  commitment _ := encProd encZMod3 encZMod3
  challenge _ := encZMod3
  response _ := encZMod3

private noncomputable def zmod3ExtractWord
    (input : Unit × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool) :
    List Bool :=
  let (_, _, _, c, z, c', z') := input
  encZMod3 (linearExtract (Function.Embedding.refl _) () (0, 0) (Function.invFun encZMod3 c)
    (Function.invFun encZMod3 z) (Function.invFun encZMod3 c') (Function.invFun encZMod3 z'))

private lemma zmod3_extractorRealizedBy :
    ExtractorRealizedBy zmod3Encoding (fun _ => encZMod3)
      (fun _ => linearExtract (Function.Embedding.refl _)) zmod3ExtractWord := by
  intro _ y t c z c' z'
  simp only [zmod3ExtractWord, zmod3Encoding, Function.leftInverse_invFun encZMod3.injective _,
    linearExtract]

/-- Unconditional concrete `k`-fold parallel soundness `(1 / 3) ^ (k n)` for `zmod3Protocol` in
plain-model `verifierAcceptGame`. -/
example (k : ℕ → ℕ) {α Resource : Type}
    (Within : ℕ → Resource →
      ((n : ℕ) → ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (zmod3Protocol.parallelRepetition (k n)).interactiveSpec α)) → Prop) :
    Game.SuccWithin
      (fun A n => verifierAcceptGame (zmod3Protocol.parallelRepetition (k n)).toInteractiveVerifier
        () (A n))
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_verifierAcceptGame_parallelRepetition (fun _ => zmod3_specialSoundness) k
      (y := fun _ => ()) (fun _ => zmod3_not_mem) (Within := Within)

/-- Unconditional concrete `k`-fold parallel soundness `(1 / 3) ^ (k n)` for `zmod3Protocol` in
`acceptanceGame` against `MaliciousProver`. -/
example (k : ℕ) {Resource : Type}
    (Within : ℕ → Resource → MaliciousProver Unit → Prop) :
    Game.SuccWithin
      (fun A _ => acceptanceGame (fun _ => zmod3Protocol.parallelRepetition k)
        (zmod3Encoding.parallelRepetition fun _ => k) A () ()
        (PMF.uniformOfFintype (Fin k → ZMod 3)))
      Within (fun _ _ => (1 / 3 : ℝ≥0) ^ k) := by
  have hy : ∀ _ : ℕ, ¬ ∃ x : ZMod 3, zmod3Map () x = (0, 1) := fun _ ⟨x, hx⟩ =>
    zmod3_not_mem ⟨x, hx⟩
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_acceptanceGame_parallelRepetition (fun _ => zmod3_specialSoundness)
      (fun _ => k) zmod3_extractorRealizedBy (idx := fun _ => ()) hy (Within := Within)

private noncomputable def zmod3ValidProtocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _)

private lemma zmod3Valid_mem : zmod3Map () (1 : ZMod 3) = (1, 0) := by
  simp [zmod3Map]

private noncomputable def zmod3ValidSimComp (_ : Unit) (c : ZMod 3) :
    ProbComp ((ZMod 3 × ZMod 3) × ZMod 3) :=
  (fun z => (zmod3Map () z - c • (1, 0), z)) <$> ProbComp.uniform (ZMod 3)

/-- Unconditional exact concrete Attack Game 20.4 SHVZK (`ε = 0`) for `AND`-composed
`zmod3ValidProtocol` on the non-empty relation `zmod3Map () x = (1, 0)` (witnessed by `1`). -/
example {σ Resource : Type}
    (Within : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3 × ZMod 3) (fun _ => Unit × Unit)
        (fun _ => (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (fun _ => ZMod 3)
        (fun _ => ZMod 3 × ZMod 3) σ → Prop) :
    zmod3Map () (1 : ZMod 3) = (1, 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.andProof zmod3ValidProtocol)
          (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0))
          (fun _ => PMF.pure ()) (andSimulator (fun _ => zmod3ValidSimComp)
            (fun _ => zmod3ValidSimComp)))
        Within (fun _ _ => 0) := by
  refine ⟨zmod3Valid_mem, ?_⟩
  have hreal : SimulatorRealizedBy
      (fun _ : Unit => linearSimulate zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => zmod3ValidSimComp) (fun _ => 0) := fun _ _ _ => by
    simp only [linearSimulate, zmod3ValidSimComp, ProbComp.eval_map, ProbComp.eval_uniform]
    exact CloseTo.refl _
  refine (indistinguishableWithin_chvzkGame_andProof
    (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
    (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
    hreal hreal (fun _ _ _ _ _ _ _ _ => CloseTo.refl _) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (Within := Within)).mono fun _ _ => ?_
  simp

/-- Unconditional exact concrete Attack Game 20.4 SHVZK (`ε = 0`) for `k`-fold parallel repetition
of `zmod3ValidProtocol` on the non-empty relation `zmod3Map () x = (1, 0)` (witnessed by `1`). -/
example (k : ℕ → ℕ) {σ Resource : Type}
    (Within : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3) (fun _ => Unit)
        (fun _ => Fin (k 0) → ZMod 3 × ZMod 3) (fun _ => Fin (k 0) → ZMod 3)
        (fun _ => Fin (k 0) → ZMod 3) σ → Prop) :
    zmod3Map () (1 : ZMod 3) = (1, 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.parallelRepetition (k 0))
          (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ())
          (parallelSimulator (fun _ => zmod3ValidSimComp) (fun _ => k 0)))
        Within (fun _ _ => 0) := by
  refine ⟨zmod3Valid_mem, ?_⟩
  have hreal : SimulatorRealizedBy
      (fun _ : Unit => linearSimulate zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => zmod3ValidSimComp) (fun _ => 0) := fun _ _ _ => by
    simp only [linearSimulate, zmod3ValidSimComp, ProbComp.eval_map, ProbComp.eval_uniform]
    exact CloseTo.refl _
  refine (indistinguishableWithin_chvzkGame_parallelRepetition (fun _ => k 0) (fun _ => k 0)
    (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
    hreal (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
    (fun _ _ _ _ => le_rfl) (Within := Within)).mono fun n _ => by simp

private noncomputable def unitChallengeProtocol :
    SigmaProtocol Unit Unit Unit Unit Unit where
  State := Unit
  commit _ _ := PMF.pure ((), ())
  respond _ _ _ _ := ()
  verify _ _ _ _ := true

private def unitEncoding :
    Encoding Unit (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) where
  index := encUnit
  statement _ := encUnit
  commitment _ := encUnit
  challenge _ := encUnit
  response _ := encUnit

/-- Unconditional non-vacuity refutation (`|C| = 1`): `unitChallengeProtocol` lets
`constantProver` succeed with probability `1`, refuting `Game.SuccWithin ... (fun _ _ => 1 / 2)`. -/
example :
    ¬ Game.SuccWithin
      (fun A _ => acceptanceGame (fun _ => unitChallengeProtocol) unitEncoding A () ()
        (PMF.uniformOfFintype Unit))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_acceptanceGame_of_card_one (fun _ => unitChallengeProtocol) unitEncoding
    (fun _ => ()) (fun _ => ()) (idx := fun _ => ()) (y := fun _ => ())
    (n₀ := 0) (r₀ := ()) rfl () rfl trivial (by norm_num)

/-- Unconditional non-vacuity refutation (`k = 0`): `0`-fold parallel repetition of `zmod3Protocol`
lets `constantProver` succeed with probability `1`, refuting `Game.SuccWithin ...` at `1 / 2`. -/
example :
    ¬ Game.SuccWithin
      (fun A _ => acceptanceGame (fun _ => zmod3Protocol.parallelRepetition 0)
        (zmod3Encoding.parallelRepetition fun _ => 0) A () ()
        (PMF.uniformOfFintype (Fin 0 → ZMod 3)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_acceptanceGame_parallelRepetition_zero (fun _ => zmod3Protocol) zmod3Encoding
    (fun _ => 0) (fun _ j => Fin.elim0 j) (fun _ j => Fin.elim0 j)
    (idx := fun _ => ()) (y := fun _ => ()) (n₀ := 0) (r₀ := ()) rfl trivial (by norm_num)

/-! ### 2. Concrete Chaum–Pedersen in `schnorrGroups` (`d23`, order `11` mod `23`) -/

/-- The Schnorr group of prime order `11` modulo `23`, generated by `2`. -/
def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

private noncomputable def d23BadTriple :
    schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 :=
  ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)

private lemma d23_order_eq : schnorrGroups.order d23 = 11 := rfl

private lemma d23BadTriple_not_dh :
    ¬ ∃ β : ZMod (schnorrGroups.order d23),
      β • schnorrGroups.generator d23 = d23BadTriple.2.1 ∧
      β • d23BadTriple.1 = d23BadTriple.2.2 := by
  rintro ⟨β, hv, hw⟩
  change β • schnorrGroups.generator d23 =
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hv
  change β • ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
    (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hw
  have h1 : (β - 3) • schnorrGroups.generator d23 = 0 := by
    rw [sub_smul, hv, sub_self]
  have hβ : β = 3 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right
    (schnorrGroups.generator_ne_zero d23))
  rw [hβ, smul_smul] at hw
  have h2 : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    rw [sub_smul, hw, sub_self]
  have hne : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (3 * 2 - 1 : ZMod 11) ≠ 0
    decide
  exact (schnorrGroups.generator_ne_zero d23) ((smul_eq_zero.mp h2).resolve_left hne)

/-- Unconditional concrete Attack Game 20.4 SHVZK `(k n) * (1 / 2) ^ n + (k n) * (1 / 2) ^ n`
for `k`-fold parallel fair-coin Chaum–Pedersen over `d23`. -/
example (k : ℕ → ℕ) {σ Resource : Type}
    (Within : ℕ → Resource →
      CHVZKAdversary (ℕ × schnorrGroups.Desc) (fun i => ZMod (schnorrGroups.order i.2))
        (fun i =>
          schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => Fin (k i.1) → schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
        (fun i => Fin (k i.1) → ZMod (schnorrGroups.order i.2))
        (fun i => Fin (k i.1) → ZMod (schnorrGroups.order i.2)) σ → Prop) :
    Game.IndistinguishableWithin
      (chvzkRealGame
        (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
        (fun n => (PMF.pure d23).map (n, ·)))
      (chvzkSimGame
        (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
        (fun n => (PMF.pure d23).map (n, ·))
        (parallelSimulator schnorrGroups.chaumPedersenSimulator fun i => k i.1))
      Within (fun n _ => (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n + (k n : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n) :=
  schnorrGroups.indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition
    (fun _ => PMF.pure d23) k

/-- Unconditional concrete `k`-fold parallel soundness `(1 / 11) ^ (k n)` for fair-coin
Chaum–Pedersen on the explicit false DH triple `d23BadTriple`. -/
example (k : ℕ → ℕ) {Resource : Type}
    (Within : ℕ → Resource → MaliciousProver (ℕ × schnorrGroups.Desc) → Prop) :
    Game.SuccWithin
      (fun A n => acceptanceGame
        (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun i => k i.1)
        A (n, d23) d23BadTriple
        (PMF.uniformOfFintype (Fin (k n) → ZMod (schnorrGroups.order d23))))
      Within (fun n _ => (1 / 11 : ℝ≥0) ^ (k n)) := by
  simpa only [d23_order_eq, Nat.cast_ofNat] using
    schnorrGroups.succWithin_acceptanceGame_chaumPedersenProb_parallelRepetition
      k (fun _ => d23) (y := fun _ => d23BadTriple) (fun _ => d23BadTriple_not_dh)
      (Within := Within)

/-- Unconditional non-vacuity tightness refutation for `d23`: `chaumPedersenZeroProver` refutes any
`Game.SuccWithin` bound strictly below `(1 / 11) ^ (k 0)` at `n = 0`, even on `d23BadTriple`. -/
example (k : ℕ → ℕ) :
    ¬ Game.SuccWithin
      (fun A n => acceptanceGame
        (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition (k i.1))
        (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun i => k i.1)
        A (n, d23) d23BadTriple
        (PMF.uniformOfFintype (Fin (k n) → ZMod (schnorrGroups.order d23))))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ((1 / 11 : ℝ≥0) ^ (k n)) / 2) := by
  classical
  let yFam : ∀ i : ℕ × schnorrGroups.Desc,
      schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2 :=
    fun i => if h : i.2 = d23 then h ▸ d23BadTriple else (0, 0, 0)
  have hy0 : ∀ n, yFam (n, d23) = d23BadTriple := fun _ => by simp [yFam]
  simpa only [hy0] using
    schnorrGroups.not_succWithin_acceptanceGame_chaumPedersenProb_lt k (fun _ => d23)
      yFam (fun _ _ => 0) (n₀ := 0) (r₀ := ()) trivial
      (by rw [d23_order_eq]; exact half_lt_self (by positivity))

/-- Checked conditional PoK transfer client for Chaum–Pedersen over `d23`: isolates the assumed
`knowledgeExtractor` bound `hext` from the derived `1 / 11 + 2 * (1 / 2) ^ n + √(ε_ext n r)`
acceptance bound. -/
example {Resource : Type}
    (y : schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23)
    (Within : ℕ → Resource → MaliciousProver (ℕ × schnorrGroups.Desc) → Prop)
    (ε_ext : ℕ → Resource → ℝ≥0)
    (hext : Game.SuccWithin
      (fun A n => extractionGame schnorrGroups.chaumPedersenEncoding
        (fun i => schnorrGroups.encScalar i.2)
        (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
        (knowledgeExtractor schnorrGroups.chaumPedersenEncoding
          schnorrGroups.schnorrSampleChallenge schnorrGroups.schnorrExtractWord A)
        (n, d23) y)
      Within ε_ext) :
    Game.SuccWithin
      (fun A n => acceptanceGame schnorrGroups.chaumPedersenProbFamily
        schnorrGroups.chaumPedersenEncoding A (n, d23) y
        (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23))))
      Within (fun n r =>
        (1 / 11 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ n + ⟨√(ε_ext n r), Real.sqrt_nonneg _⟩) := by
  simpa only [d23_order_eq, Nat.cast_ofNat] using
    schnorrGroups.succWithin_acceptanceGame_chaumPedersenProb_of_reduction_le
      (fun _ => d23) (y := fun _ => y) hext

/-! ### 3. Concrete Zero-Knowledge sequential soundness, view transfer, and boundary refutation -/

/-- Unconditional concrete sequential soundness `(1 / 3) ^ (k n)` in `Game.SuccWithin` for the
sequentially amplified Karp-reduced GMW system `zkProofOfReduction`. -/
example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {generator : List Bool → List Bool} {length k : ℕ → ℕ} {Resource : Type}
    (hG : PseudorandomGenerator generator length) (hstretch : ∀ m, 3 * m + 1 ≤ length m)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    (hred : ∀ a, a ∈ A ↔ f a ∈ ThreeSAT) (hk : ComputableInPolyTime k encUnary encUnary)
    {a : ℕ → α} (ha : ∀ n, a n ∉ A)
    (Within : ℕ → Resource → Prover Unit → Prop) :
    Game.SuccWithin
      (fun P n => zkAcceptGame
        ((hG.zkProofOfReduction hstretch hf hred hk).verifier n (a n)) P)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) :=
  succWithin_zkProofOfReduction hG hstretch hf hred hk ha

/-- Checked conditional sequential GMW view-transfer client: isolates the reduction-side PRG bound
`hprg` on `GMW.gmwSeqViewReduction` from the derived `Game.IndistinguishableWithin` error. -/
example {α : Type} {enc : α ↪ List Bool} {Resource : Type}
    (generator : List Bool → List Bool) (length : ℕ → ℕ) (f : α → CNF ℕ) (k : ℕ → ℕ)
    {Vstar : ℕ → α → List Bool → WordOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (a : ℕ → α) (w z z' : ℕ → List Bool)
    (hw : ∀ n, ThreeSAT.verifier (f (a n), w n) = true)
    (Within : ℕ → Resource → ZKDistinguisher α → Prop) (ε_prg : ℕ → Resource → ℝ≥0)
    (hprg : ∀ n r (adversary : ZKDistinguisher α), Within n r adversary →
      Game.advantage
        (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
          GMW.gmwSeqViewReduction enc generator length f k Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n)))
        (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
          GMW.gmwSeqViewReduction enc generator length f k Vstar
            (fun m x _ view => adversary m x (z' n) view) n (a n) (w n) (z n))) ≤
        ε_prg n r) :
    Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame
        (zkRealView (GMW.gmwSeqProver generator (n + 7) (length (n + 7)) (f (a n)) (w n) (k n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      (fun adversary n => distinguishingGame
        (ProbComp.eval (GMW.gmwSeqSimulator enc generator length f k Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      Within
      (fun n r =>
        (k n : ℝ≥0) * (7 / 8 : ℝ≥0) ^ (n + 1) +
          (dyadicSize (k n * ((n + 1) * GMW.totalLen (f (a n)))) : ℝ≥0) * ε_prg n r) :=
  indistinguishableWithin_gmwSeqView_of_reduction_le generator length f k hV a w z z' hw hprg

/-- Unconditional non-vacuity refutation: when `k 0 = 0`, sequential repetition accepts even a
never-accepting single-round verifier against `Prover.const []`, refuting
`Game.SuccWithin ... (fun _ _ => 1 / 2)`. -/
example :
    ¬ Game.SuccWithin
      (fun P n => zkAcceptGame
        ((fun bs => bs.all id) <$> OracleComp.replicate (if n = 0 then 0 else n)
          (ProbOracleComp.query ((), ([] : List Bool)) >>= fun _ => pure false)) P)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_succWithin_replicate_zero
    (fun _ => ProbOracleComp.query ((), ([] : List Bool)) >>= fun _ => pure false)
    (fun n => if n = 0 then 0 else n) (n₀ := 0) (r₀ := ()) rfl trivial (by norm_num)

end CslibFrontierTests.Crypto.ConcreteSigmaZK
