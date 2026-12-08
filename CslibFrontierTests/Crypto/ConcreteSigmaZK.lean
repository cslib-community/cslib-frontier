/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.ChaumPedersenProtocol.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Concrete
import Mathlib.Tactic.NormNum

/-!
# Concrete security checks for Sigma protocols and Chaum–Pedersen

* **Interactive Sigma protocols (`SigmaProtocol.Concrete`)**, on a linear protocol over `ZMod 3`
  whose witness type `ZMod3Witness` is not inhabited by instance: `k`-fold parallel soundness
  `(1 / 3) ^ k` in `SigmaProtocol.soundGame` and in `acceptanceGame`, one-round soundness `1 / 3`,
  exact SHVZK under `AND` and parallel repetition on a satisfiable instance, and the two boundary
  refutations (`constantProver` at `|C| = 1`, `zeroRepProver` for `id` at `0` under strict PPT).
* **Chaum–Pedersen (`ChaumPedersenProtocol.Concrete`)**, in the Schnorr group `d23` of order `11`
  modulo `23`, with a valid triple `d23GoodTriple` and an invalid one `d23BadTriple`:
  - SHVZK of the 3-fold repetition at security parameter `4`, with advantage at most `3 / 8`;
  - soundness `(1 / 11) ^ (k n)` on `d23BadTriple`, and its tightness: `chaumPedersenZeroProver`
    is strict PPT and refutes every bound below `(1 / 11) ^ 2` at `k = 2`;
  - the conditional PoK transfer with every hypothesis discharged on the mixture `d23StmtMix`,
    where an extractor succeeds with probability at most `1 / 2`, giving an acceptance bound below
    `1` at security parameter `4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSigmaZK

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
  Cslib.Probability Cslib.Interactive Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Concrete `ZMod 3` Sigma protocol parallel soundness, SHVZK, and refutations -/

private structure ZMod3Witness where
  val : ZMod 3

private noncomputable def zmod3Map : Unit → ZMod 3 →ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
  fun _ =>
    { toFun := fun r => (r, 0)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

private noncomputable def zmod3Protocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)

private lemma zmod3_specialSoundness :
    zmod3Protocol.SpecialSoundness (fun (x : ZMod3Witness) _ => zmod3Map () x.val = (0, 1))
      (fun y t c z c' z' => ⟨linearExtract (Function.Embedding.refl _) y t c z c' z'⟩) := by
  intro y t c z c' z' hc hz hz'
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact linear_specialSoundness zmod3Map (fun _ => (0, 1)) (Function.Embedding.refl _)
    y t c z c' z' hc hz hz'

private lemma zmod3_not_mem :
    () ∉ Interactive.language
      (Function.swap fun (x : ZMod3Witness) _ => zmod3Map () x.val = (0, 1)) := by
  rintro ⟨x, hx⟩
  simp only [Function.swap, zmod3Map, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hx
  exact absurd hx.2 (by decide)

private def encZMod3 : ZMod 3 ↪ List Bool :=
  ⟨fun x => encNat x.val, fun _ _ h => ZMod.val_injective 3 (encNat.injective h)⟩

private def zmod3Encoding :
    Encoding Unit (fun _ => Unit) (fun _ => ZMod 3 × ZMod 3) (fun _ => ZMod 3)
      (fun _ => ZMod 3) where
  index := encUnit
  statement _ := encUnit
  commitment _ := encProd encZMod3 encZMod3
  challenge _ := encZMod3
  response _ := encZMod3

/-- Plain-model concrete `k`-fold parallel soundness `(1 / 3) ^ (k n)` for `zmod3Protocol` on
`SigmaProtocol.soundGame`, with non-`Inhabited` witness type `ZMod3Witness`. -/
example (k : ℕ → ℕ) {Resource : Type}
    (Within : ℕ → Resource →
      (∀ n, ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty)
          (zmod3Protocol.parallelRepetition (k n)).interactiveSpec Unit)) → Prop) :
    Game.SuccWithin
      (fun A n => (zmod3Protocol.parallelRepetition (k n)).soundGame () (fun _ => A n) n)
      Within (fun n _ => (1 / 3 : ℝ≥0) ^ (k n)) := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    succWithin_soundGame_parallelRepetition (P := fun _ => zmod3Protocol)
      (fun _ => zmod3_specialSoundness) k (y := fun _ => ()) (fun _ => zmod3_not_mem)
      (Within := Within)

/-- Unconditional 1-round word soundness `1 / 3` and `k`-fold parallel soundness `(1 / 3) ^ k`
for `zmod3Protocol` in `acceptanceGame` (no extractor realization or `Inhabited` witness). -/
example (k : ℕ) {Resource : Type}
    (Within : ℕ → Resource → MaliciousProver Unit → Prop) :
    Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => zmod3Protocol) zmod3Encoding A () ()
          (PMF.uniformOfFintype (ZMod 3)))
        Within (fun _ _ => (1 / 3 : ℝ≥0)) ∧
      Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => zmod3Protocol.parallelRepetition k)
          (zmod3Encoding.parallelRepetition fun _ => k) A () ()
          (PMF.uniformOfFintype (Fin k → ZMod 3)))
        Within (fun _ _ => (1 / 3 : ℝ≥0) ^ k) := by
  have hy : ∀ _ : ℕ, ¬ ∃ x : ZMod3Witness, zmod3Map () x.val = (0, 1) := fun _ ⟨x, hx⟩ =>
    zmod3_not_mem ⟨x, hx⟩
  refine ⟨?_, ?_⟩
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      succWithin_acceptanceGame (fun _ => zmod3_specialSoundness) (idx := fun _ => ()) hy
        (Within := Within)
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      succWithin_acceptanceGame_parallelRepetition (fun _ => zmod3_specialSoundness)
        (fun _ => k) (idx := fun _ => ()) hy (Within := Within)

private noncomputable def zmod3ValidProtocol :
    SigmaProtocol (ZMod 3) Unit (ZMod 3 × ZMod 3) (ZMod 3) (ZMod 3) :=
  SigmaProtocol.linear zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _)

private lemma zmod3Valid_mem : zmod3Map () (1 : ZMod 3) = (1, 0) := by
  simp [zmod3Map]

private noncomputable def zmod3ValidSimComp (_ : Unit) (c : ZMod 3) :
    ProbComp ((ZMod 3 × ZMod 3) × ZMod 3) :=
  (fun z => (zmod3Map () z - c • (1, 0), z)) <$> ProbComp.uniform (ZMod 3)

/-- Unconditional exact concrete Attack Game 20.4 SHVZK (`ε = 0`) for `AND`-composed and
`k`-fold parallel-repeated `zmod3ValidProtocol` on the non-empty relation `zmod3Map () x = (1, 0)`
(witnessed by `1`). -/
example (k : ℕ) {σ Resource : Type}
    (WithinAnd : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3 × ZMod 3) (fun _ => Unit × Unit)
        (fun _ => (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)) (fun _ => ZMod 3)
        (fun _ => ZMod 3 × ZMod 3) σ → Prop)
    (WithinPar : ℕ → Resource →
      CHVZKAdversary Unit (fun _ => ZMod 3) (fun _ => Unit)
        (fun _ => Fin k → ZMod 3 × ZMod 3) (fun _ => Fin k → ZMod 3)
        (fun _ => Fin k → ZMod 3) σ → Prop) :
    zmod3Map () (1 : ZMod 3) = (1, 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.andProof zmod3ValidProtocol)
          (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x.1 = (1, 0) ∧ zmod3Map () x.2 = (1, 0))
          (fun _ => PMF.pure ()) (andSimulator (fun _ => zmod3ValidSimComp)
            (fun _ => zmod3ValidSimComp)))
        WithinAnd (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (chvzkRealGame (fun _ => zmod3ValidProtocol.parallelRepetition k)
          (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ()))
        (chvzkSimGame (fun _ x _ => zmod3Map () x = (1, 0)) (fun _ => PMF.pure ())
          (parallelSimulator (fun _ => zmod3ValidSimComp) (fun _ => k)))
        WithinPar (fun _ _ => 0) := by
  have hreal : SimulatorRealizedBy
      (fun _ : Unit => linearSimulate zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => zmod3ValidSimComp) (fun _ => 0) := fun _ _ _ => by
    simp only [linearSimulate, zmod3ValidSimComp, ProbComp.eval_map, ProbComp.eval_uniform]
    exact CloseTo.refl _
  refine ⟨zmod3Valid_mem, ?_, ?_⟩
  · refine (indistinguishableWithin_chvzkGame_andProof
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      hreal hreal (fun _ _ _ _ _ _ _ _ => CloseTo.refl _) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (Within := WithinAnd)).mono fun _ _ => ?_
    simp
  · refine (indistinguishableWithin_chvzkGame_parallelRepetition (fun _ => k) (fun _ => k)
      (fun _ => linear_specialHVZK zmod3Map (fun _ => (1, 0)) (Function.Embedding.refl _))
      hreal (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => CloseTo.refl _)
      (fun _ _ _ _ => le_rfl) (Within := WithinPar)).mono fun _ _ => ?_
    simp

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

private def zmod3NatEncoding :
    Encoding ℕ (fun _ => Unit) (fun _ => ZMod 3 × ZMod 3) (fun _ => ZMod 3)
      (fun _ => ZMod 3) where
  index := encNat
  statement _ := encUnit
  commitment _ := encProd encZMod3 encZMod3
  challenge _ := encZMod3
  response _ := encZMod3

/-- Unconditional non-vacuity refutations (`|C| = 1` via `constantProver`, and non-identically-zero
schedule `id` at `n₀ = 0` against uniform strict-PPT provers via `zeroRepProver`): both refuse
`Game.SuccWithin ... (fun _ _ => 1 / 2)`. -/
example :
    ¬ Game.SuccWithin
        (fun A _ => acceptanceGame (fun _ => unitChallengeProtocol) unitEncoding A () ()
          (PMF.uniformOfFintype Unit))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (fun A n => acceptanceGame (fun i => zmod3Protocol.parallelRepetition i)
          (zmod3NatEncoding.parallelRepetition id) A n ()
          (PMF.uniformOfFintype (Fin n → ZMod 3)))
        (fun _ (_ : Unit) A => A.IsPPT encNat) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have _hpptFromEqs : (zeroRepProver ℕ).IsPPT encNat := by
    refine ⟨?_, ?_⟩
    · change IsPPTOn (encProd encNat encBits) (encProd encBits encBits) fun p =>
        (zeroRepProver ℕ).commit p.1 p.2
      simp only [zeroRepProver_commit]
      fun_prop
    · change IsPPTOn (encProd encNat (encProd encBits encBits)) encBits fun p =>
        (zeroRepProver ℕ).respond p.1 p.2.1 p.2.2
      simp only [zeroRepProver_respond]
      fun_prop
  refine ⟨not_succWithin_acceptanceGame_of_card_one (fun _ => unitChallengeProtocol) unitEncoding
      (fun _ => ()) (fun _ => ()) (idx := fun _ => ()) (y := fun _ => ())
      (n₀ := 0) (r₀ := ()) rfl () rfl trivial (by norm_num), ?_⟩
  exact not_succWithin_acceptanceGame_parallelRepetition_zero (fun _ => zmod3Protocol)
    zmod3NatEncoding id (idx := id) (y := fun _ => ()) (n₀ := 0) (r₀ := ())
    rfl (isPPT_zeroRepProver encNat) (by norm_num)

/-! ### 2. Concrete Chaum–Pedersen in `schnorrGroups` (`d23`, order `11` mod `23`) -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

private noncomputable def d23BadTriple :
    schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 :=
  ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)

private noncomputable def d23GoodTriple :
    schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 :=
  ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23,
   (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23)

private lemma d23_order_eq : schnorrGroups.order d23 = 11 := rfl

/-- `d23GoodTriple` is a Diffie–Hellman triple, with witness `3`. -/
private lemma d23GoodTriple_dh :
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = d23GoodTriple.2.1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • d23GoodTriple.1 = d23GoodTriple.2.2 := by
  have h : (3 * 2 : ZMod (schnorrGroups.order d23)) = 6 := by
    change (3 * 2 : ZMod 11) = 6
    decide
  refine ⟨rfl, ?_⟩
  change (3 : ZMod (schnorrGroups.order d23)) •
      ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
    (6 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
  rw [smul_smul, h]

private lemma d23BadTriple_not_dh :
    ¬ ∃ β : ZMod (schnorrGroups.order d23),
      β • schnorrGroups.generator d23 = d23BadTriple.2.1 ∧
      β • d23BadTriple.1 = d23BadTriple.2.2 := by
  rintro ⟨β, hv, hw⟩
  change β • schnorrGroups.generator d23 =
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hv
  change β • ((2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) =
    (1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 at hw
  have h1 : (β - 3) • schnorrGroups.generator d23 = 0 := by rw [sub_smul, hv, sub_self]
  have hβ : β = 3 := sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right
    (schnorrGroups.generator_ne_zero d23))
  rw [hβ, smul_smul] at hw
  have h2 : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = 0 := by
    rw [sub_smul, hw, sub_self]
  have hne : (3 * 2 - 1 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    change (3 * 2 - 1 : ZMod 11) ≠ 0
    decide
  exact (schnorrGroups.generator_ne_zero d23) ((smul_eq_zero.mp h2).resolve_left hne)

/-- Attack Game 20.4 SHVZK for the 3-fold parallel repetition of fair-coin Chaum–Pedersen over
`d23` at security parameter `4`: every adversary has advantage at most
`2 * 3 * (1 / 2) ^ 4 = 3 / 8`, which is below `1`. The relation holds at `d23GoodTriple`. -/
example {σ : Type}
    (A : CHVZKAdversary (ℕ × schnorrGroups.Desc) (fun i => ZMod (schnorrGroups.order i.2))
      (fun i => schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
      (fun i => Fin 3 → schnorrGroups.Carrier i.2 × schnorrGroups.Carrier i.2)
      (fun i => Fin 3 → ZMod (schnorrGroups.order i.2))
      (fun i => Fin 3 → ZMod (schnorrGroups.order i.2)) σ) :
    Game.advantage
        (chvzkRealGame
          (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition 3)
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
          (fun n => (PMF.pure d23).map (n, ·)) A 4)
        (chvzkSimGame
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w)
          (fun n => (PMF.pure d23).map (n, ·))
          (parallelSimulator schnorrGroups.chaumPedersenSimulator fun _ => 3) A 4) ≤ 3 / 8 ∧
      (3 / 8 : ℝ≥0) < 1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23 = d23GoodTriple.2.1 ∧
      (3 : ZMod (schnorrGroups.order d23)) • d23GoodTriple.1 = d23GoodTriple.2.2 := by
  refine ⟨?_, by norm_num, d23GoodTriple_dh⟩
  refine (schnorrGroups.indistinguishableWithin_chvzkGame_chaumPedersenProb_parallelRepetition
    (fun _ => PMF.pure d23) (fun _ => 3) (Within := fun _ (_ : Unit) _ => True) 4 () A
    trivial).trans_eq ?_
  norm_num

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

/-- Unconditional non-vacuity tightness refutation for `d23` with non-zero challenge `c₀ = 1`
and `k n = 2`: `chaumPedersenZeroProver` is certified uniform strict PPT and refutes any
`Game.SuccWithin` bound strictly below `(1 / 11) ^ 2` when admitted by `Within`. -/
example :
    (schnorrGroups.chaumPedersenZeroProver (fun _ => 2) (fun _ _ => 1)).IsPPT
        schnorrGroups.chaumPedersenEncoding.index ∧
      ¬ Game.SuccWithin
        (fun A n => acceptanceGame
          (fun i => (schnorrGroups.chaumPedersenProbFamily i).parallelRepetition 2)
          (schnorrGroups.chaumPedersenEncoding.parallelRepetition fun _ => 2)
          A (n, d23) d23BadTriple
          (PMF.uniformOfFintype (Fin 2 → ZMod (schnorrGroups.order d23))))
        (fun _ (_ : Unit) A =>
          A = schnorrGroups.chaumPedersenZeroProver (fun _ => 2) (fun _ _ => 1))
        (fun _ _ => ((1 / 11 : ℝ≥0) ^ 2) / 2) := by
  have hc₀ : ComputableInPolyTime
      (fun p : (ℕ × schnorrGroups.Desc) × ℕ =>
        if h : p.2 < 2 then ((1 : ZMod (schnorrGroups.order p.1.2)).val) else 0)
      (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encNat := by
    have hp2 : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => p.2)
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => decide (p.2 < 2))
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encBool :=
      ComputableInPolyTime.unary_lt' hp2 (ComputableInPolyTime.const 2)
    have hite : ComputableInPolyTime
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ => if p.2 < 2 then 1 else 0)
        (encProd schnorrGroups.chaumPedersenEncoding.index encUnary) encNat := by
      simpa only [decide_eq_true_eq] using hlt.ite (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.const 0)
    have heq :
        (fun p : (ℕ × schnorrGroups.Desc) × ℕ =>
          if _ : p.2 < 2 then ((1 : ZMod (schnorrGroups.order p.1.2)).val) else 0) =
          fun p => if p.2 < 2 then 1 else 0 := by
      funext p
      split_ifs
      · have : Fact (1 < schnorrGroups.order p.1.2) := ⟨(schnorrGroups.prime_order p.1.2).one_lt⟩
        exact ZMod.val_one (schnorrGroups.order p.1.2)
      · rfl
    rw [heq]
    exact hite
  have hppt := schnorrGroups.isPPT_chaumPedersenZeroProver (c₀ := fun _ _ => 1)
    (ComputableInPolyTime.const 2) hc₀
  refine ⟨hppt, ?_⟩
  exact schnorrGroups.not_succWithin_acceptanceGame_chaumPedersenProb_lt
    (fun _ => 2) (fun _ => d23) (fun _ => d23BadTriple) (fun _ _ => 1)
    (n₀ := 0) (r₀ := ()) rfl (by rw [d23_order_eq]; exact half_lt_self (by positivity))

private noncomputable def d23StmtMix (_ : ℕ) :
    PMF (schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23 × schnorrGroups.Carrier d23) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then d23GoodTriple else d23BadTriple

/-- An extractor succeeds on `d23StmtMix` with probability at most `1 / 2`: the invalid triple
has mass `1 / 2` and no witness. -/
private lemma succProbability_extractionGame_d23StmtMix_le
    (E : (ℕ × schnorrGroups.Desc) × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability ((d23StmtMix n).bind fun y =>
        extractionGame schnorrGroups.chaumPedersenEncoding (fun i => schnorrGroups.encScalar i.2)
          (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w) E (n, d23) y) ≤
      1 / 2 := by
  have hbad : Game.succProbability
      (extractionGame schnorrGroups.chaumPedersenEncoding (fun i => schnorrGroups.encScalar i.2)
        (fun i β (u, v, w) => β • schnorrGroups.generator i.2 = v ∧ β • u = w) E (n, d23)
        d23BadTriple) = 0 := by
    have hno (w : List Bool) : ¬ ∃ x : ZMod (schnorrGroups.order d23),
        schnorrGroups.encScalar d23 x = w ∧
          (x • schnorrGroups.generator d23 = d23BadTriple.2.1 ∧
            x • d23BadTriple.1 = d23BadTriple.2.2) :=
      fun ⟨x, _, hx⟩ => d23BadTriple_not_dh ⟨x, hx⟩
    simp only [extractionGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hno, decide_false,
      PMF.bind_const, Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero]
  rw [d23StmtMix, PMF.bind_map, Game.succProbability_uniform]
  simp only [Function.comp_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hbad,
    add_zero, Fintype.card_bool, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Game.succProbability_le_one _) zero_le_two

/-- The conditional PoK transfer for Chaum–Pedersen over `d23` with every hypothesis discharged:
on `d23StmtMix`, with all provers and extractors admitted and the extractor bound `1 / 2` of
`succProbability_extractionGame_d23StmtMix_le`, every prover is accepted at security parameter `4`
with probability at most `1 / 11 + 2 * (1 / 2) ^ 4 + √(1 / 2)`, which is below `1`. -/
example (A : MaliciousProver (ℕ × schnorrGroups.Desc)) :
    Game.succProbability ((d23StmtMix 4).bind fun y =>
        acceptanceGame schnorrGroups.chaumPedersenProbFamily
          schnorrGroups.chaumPedersenEncoding A (4, d23) y
          (PMF.uniformOfFintype (ZMod (schnorrGroups.order d23)))) ≤
        (1 / 11 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ 4 +
          ⟨√((1 / 2 : ℝ≥0) : ℝ), Real.sqrt_nonneg _⟩ ∧
      (1 / 11 : ℝ≥0) + 2 * (1 / 2 : ℝ≥0) ^ 4 +
        ⟨√((1 / 2 : ℝ≥0) : ℝ), Real.sqrt_nonneg _⟩ < 1 := by
  refine ⟨?_, ?_⟩
  · have h := schnorrGroups.succWithin_bind_acceptanceGame_chaumPedersenProb_of_reduction_within
      (fun _ => d23) d23StmtMix (fun _ (_ : Unit) => ()) (WithinAcc := fun _ _ _ => True)
      (WithinExt := fun _ _ _ => True) (ε_ext := fun _ _ => 1 / 2) (fun _ _ _ _ => trivial)
      (fun n _ E _ => succProbability_extractionGame_d23StmtMix_le E n) 4 () A trivial
    simpa only [d23_order_eq, Nat.cast_ofNat] using h
  · have hs : √((1 : ℝ) / 2) < 69 / 88 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h4 : (2 : ℝ) * (1 / 2) ^ 4 = 1 / 8 := by norm_num
    rw [← NNReal.coe_lt_coe]
    change (1 / 11 + 2 * (1 / 2) ^ 4 + √((1 : ℝ) / 2) : ℝ) < 1
    rw [h4]
    linarith

end CslibFrontierTests.Crypto.ConcreteSigmaZK
