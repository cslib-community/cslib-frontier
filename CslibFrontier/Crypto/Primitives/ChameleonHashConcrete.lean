/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Card

/-!
# Concrete Security and Reductions for Chameleon Hash Functions

This module builds concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` theorems,
computable reductions, and boundary-separation counterexamples on top of
`CslibFrontier.Crypto.Primitives.ChameleonHash`:

1. **Concrete and asymptotic trapdoor indistinguishability (`ChameleonHash`):**
   - `ChameleonHash.TrapdoorAdversary`, `ChameleonHash.trapdoorRealGame`,
     `ChameleonHash.trapdoorIdealGame`: two-stage adaptive trapdoor indistinguishability games
     over arbitrary key distributions `keygen : ℕ → PMF (Key × Trapdoor)`.
   - `ChameleonHash.trapdoorIndistinguishableWithin_zero`,
     `ChameleonHash.trapdoorIndistinguishable`: zero-error `{Resource}/{Within}`-polymorphic
     concrete indistinguishability and its asymptotic corollary whenever every key pair in
     `(keygen n).support` satisfies `ch.ValidKey`.
   - `PrimeOrderGroupFamily.dlWordTrapdoorRealGame`,
     `PrimeOrderGroupFamily.dlWordTrapdoorIdealGame`: setup-parameterized word-level
     trapdoor indistinguishability across any prime-order group setup `setup : ℕ → PMF F.Desc`,
     also with exact zero error (`dlWordTrapdoorIndistinguishableWithin_zero`).
2. **Concrete collision-resistance reductions to `DiscreteLog` (`PrimeOrderGroupFamily`):**
   - Typed reduction `dlChameleonCollisionToDiscreteLog` and word-level reduction
     `dlChameleonToDLAdversary` (with uniform strict-PPT preservation
     `isPPTOn_dlChameleonToDLAdversary`).
   - Exact zero-additive-error `Game.SuccWithin` transfers via `Game.SuccWithin.of_reduction` for
     both uniform-key `dlChameleonCollisionGame` (`loss = 1`) and nonzero-trapdoor
     `dlChameleonValidCollisionGame` (`loss = 2`), plus asymptotic `DiscreteLog` corollaries.
3. **Concrete trapdoor breaks and `ValidKey` boundary separations:**
   - Generic `ChameleonHash.trapdoorCollider` and group-family `dlWordTrapdoorCollider`
     achieving exact collision success probability `1`, refuting `Game.SuccWithin` below `1`.
   - `PrimeOrderGroupFamily.dlInvalidKeyDistinguisher`: a single computable distinguisher achieving
     exact distinguishing advantage `1` whenever `¬ (F.dlChameleonHash d).ValidKey pk sk`
     (covering both `sk = 0` and mismatched `sk • g ≠ pk`), refuting
     `Game.IndistinguishableWithin` for every `ε n r < 1`.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace ChameleonHash

section TrapdoorIndistinguishability

variable {Key Trapdoor Msg Rand Out State : Type}

/-- Two-stage adaptive adversary for chameleon-hash trapdoor indistinguishability: given the
public hash key `pk`, `choose` produces a message pair `(m₀, m₁)` and internal state `st`; given
`st` and a hash/randomness pair `(h, r')`, `guess` outputs a distinguishing bit. -/
structure TrapdoorAdversary (Key Msg Rand Out State : Type) where
  /-- Choose target message pair `(m₀, m₁)` and saved distinguisher state from `pk`. -/
  choose : ℕ → Key → ProbComp (Msg × Msg × State)
  /-- Distinguish forged `(hash pk m₀ r, forge sk m₀ r m₁)` from fresh `(hash pk m₁ r', r')`. -/
  guess : ℕ → State → Out × Rand → ProbComp Bool

/-- Real trapdoor game: sample `(pk, sk) ← keygen n`, let the adversary choose `(m₀, m₁, st)`,
sample uniform `r : Rand`, and feed `(ch.hash pk m₀ r, ch.forge sk m₀ r m₁)` to `guess`. -/
noncomputable def trapdoorRealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (adv : TrapdoorAdversary Key Msg Rand Out State) (n : ℕ) : Game := do
  let (pk, sk) ← keygen n
  let (m₀, m₁, st) ← ProbComp.eval (adv.choose n pk)
  let r ← PMF.uniformOfFintype Rand
  ProbComp.eval (adv.guess n st (ch.hash pk m₀ r, ch.forge sk m₀ r m₁))

/-- Ideal trapdoor game: sample `(pk, _) ← keygen n`, let the adversary choose `(m₀, m₁, st)`,
sample uniform `r' : Rand`, and feed `(ch.hash pk m₁ r', r')` to `guess`. -/
noncomputable def trapdoorIdealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (adv : TrapdoorAdversary Key Msg Rand Out State) (n : ℕ) : Game := do
  let (pk, _) ← keygen n
  let (_, m₁, st) ← ProbComp.eval (adv.choose n pk)
  let r' ← PMF.uniformOfFintype Rand
  ProbComp.eval (adv.guess n st (ch.hash pk m₁ r', r'))

/-- Whenever every key pair in `(keygen n).support` satisfies `ch.ValidKey pk sk`, the real and
ideal trapdoor games have identical distributions. -/
theorem trapdoorRealGame_eq_idealGame [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (hvalid : ∀ n pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    (adv : TrapdoorAdversary Key Msg Rand Out State) (n : ℕ) :
    ch.trapdoorRealGame keygen adv n = ch.trapdoorIdealGame keygen adv n := by
  unfold trapdoorRealGame trapdoorIdealGame
  refine PMF.bind_congr_on_support (keygen n) _ _ fun ⟨pk, sk⟩ hkey => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨m₀, m₁, st⟩ _ => ?_
  simpa [pmf_norm] using congrArg
    (·.bind fun p => ProbComp.eval (adv.guess n st p))
    (ch.eval_forge_pair_eq (hvalid n pk sk hkey) m₀ m₁)

/-- **Concrete zero-error trapdoor indistinguishability**: for every resource type and
admissibility predicate `Within`, valid key generation guarantees distinguishing advantage `0`. -/
theorem trapdoorIndistinguishableWithin_zero [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (hvalid : ∀ n pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    {Resource : Type*}
    (Within : ℕ → Resource → TrapdoorAdversary Key Msg Rand Out State → Prop) :
    Game.IndistinguishableWithin (ch.trapdoorRealGame keygen) (ch.trapdoorIdealGame keygen)
      Within (fun _ _ => 0) :=
  fun n _ adv _ => by simp [ch.trapdoorRealGame_eq_idealGame keygen hvalid adv n]

/-- **Asymptotic trapdoor indistinguishability**: unconditional indistinguishability against
every class `Admissible` of adversaries when every generated key pair is valid. -/
theorem trapdoorIndistinguishable [Fintype Rand] [Nonempty Rand]
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (keygen : ℕ → PMF (Key × Trapdoor))
    (hvalid : ∀ n pk sk, (pk, sk) ∈ (keygen n).support → ch.ValidKey pk sk)
    (Admissible : TrapdoorAdversary Key Msg Rand Out State → Prop) :
    Game.Indistinguishable (ch.trapdoorRealGame keygen) (ch.trapdoorIdealGame keygen)
      Admissible :=
  fun adv _ => by
    simp [ch.trapdoorRealGame_eq_idealGame keygen hvalid adv, Game.advantage]

end TrapdoorIndistinguishability

section CollisionGame

variable {Key Trapdoor Msg Rand Out : Type}

/-- Generic chameleon-hash collision-finding game: draw `pk ← keyDist n`, run `adv n pk` to
obtain two pairs `((m₀, r₀), (m₁, r₁))`, and accept iff `(m₀, r₀) ≠ (m₁, r₁)` and their hashes
under `pk` coincide. -/
noncomputable def collisionGame
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [DecidableEq Msg] [DecidableEq Rand] [DecidableEq Out]
    (keyDist : ℕ → PMF Key)
    (adv : ℕ → Key → ProbComp ((Msg × Rand) × (Msg × Rand))) (n : ℕ) : Game := do
  let pk ← keyDist n
  let ((m₀, r₀), (m₁, r₁)) ← ProbComp.eval (adv n pk)
  return decide ((m₀, r₀) ≠ (m₁, r₁) ∧ ch.hash pk m₀ r₀ = ch.hash pk m₁ r₁)

/-- Computable trapdoor collision finder: given trapdoor `sk` and distinct challenge messages
`m₀ ≠ m₁` with randomness `r₀`, outputs `((m₀, r₀), (m₁, ch.forge sk m₀ r₀ m₁))`. -/
def trapdoorCollider (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    (sk : Trapdoor) (m₀ : Msg) (r₀ : Rand) (m₁ : Msg) :
    ℕ → Key → ProbComp ((Msg × Rand) × (Msg × Rand)) :=
  fun _ _ => pure ((m₀, r₀), (m₁, ch.forge sk m₀ r₀ m₁))

/-- Knowing a valid trapdoor `sk` for `pk` yields collision probability `1` at `keyDist _ = pure pk`
whenever `m₀ ≠ m₁`. -/
theorem succProbability_collisionGame_trapdoorCollider_eq_one
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [DecidableEq Msg] [DecidableEq Rand] [DecidableEq Out]
    {pk : Key} {sk : Trapdoor} (hvalid : ch.ValidKey pk sk)
    {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) (r₀ : Rand) (n : ℕ) :
    Game.succProbability
      (ch.collisionGame (fun _ => PMF.pure pk) (ch.trapdoorCollider sk m₀ r₀ m₁) n) = 1 := by
  have hne : (m₀, r₀) ≠ (m₁, ch.forge sk m₀ r₀ m₁) := fun h => hm (congrArg Prod.fst h)
  simp [Game.succProbability, collisionGame, trapdoorCollider, hne, ch.hash_forge hvalid m₀ r₀ m₁]

/-- **Trapdoor collision separation**: for any `(n, r)` admitting `trapdoorCollider` with
`ε n r < 1`, concrete collision resistance `Game.SuccWithin` fails. -/
theorem not_collisionSuccWithin_of_validKey
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [DecidableEq Msg] [DecidableEq Rand] [DecidableEq Out]
    {pk : Key} {sk : Trapdoor} (hvalid : ch.ValidKey pk sk)
    {m₀ m₁ : Msg} (hm : m₀ ≠ m₁) (r₀ : Rand)
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Key → ProbComp ((Msg × Rand) × (Msg × Rand))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (ch.trapdoorCollider sk m₀ r₀ m₁)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (ch.collisionGame (fun _ => PMF.pure pk)) Within ε :=
  Game.SuccWithin.not_of_lt n r (ch.trapdoorCollider sk m₀ r₀ m₁) hw <| by
    simpa [ch.succProbability_collisionGame_trapdoorCollider_eq_one hvalid hm r₀ n] using hε

end CollisionGame

end ChameleonHash

namespace PrimeOrderGroupFamily

variable (F : PrimeOrderGroupFamily)

/-- Uniform distribution over valid `(pk, sk)` pairs for `F.dlChameleonHash d`, drawing nonzero
`sk : ZMod (F.order d)` uniformly and setting `pk := sk • F.generator d`. -/
noncomputable def dlValidKeyDist (d : F.Desc) :
    PMF (F.Carrier d × ZMod (F.order d)) :=
  have : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  have : Nonempty {sk : ZMod (F.order d) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  (PMF.uniformOfFintype {sk : ZMod (F.order d) // sk ≠ 0}).map fun sk =>
    (sk.val • F.generator d, sk.val)

/-- Every key pair in the support of `dlValidKeyDist d` satisfies `ValidKey`. -/
theorem validKey_of_mem_support_dlValidKeyDist {d : F.Desc}
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hmem : (pk, sk) ∈ (F.dlValidKeyDist d).support) :
    (F.dlChameleonHash d).ValidKey pk sk := by
  have : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  have : Nonempty {sk : ZMod (F.order d) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨s, hs⟩, -, hpair⟩
  cases hpair
  exact ⟨hs, rfl⟩

/-! ### Setup-parameterized word-level trapdoor indistinguishability -/

/-- Word-level two-stage trapdoor distinguisher for `PrimeOrderGroupFamily`, receiving the
encoded key `encProd F.encDesc encBits (d, F.encode d pk)`, outputting message words `(m₀, m₁)`
and arbitrary `List Bool` state, and receiving `(encode hash, canonical forge randomness word)`. -/
noncomputable def dlWordTrapdoorRealGame (setup : ℕ → PMF F.Desc)
    (adv : ChameleonHash.TrapdoorAdversary (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← F.dlValidKeyDist d
  let (m₀, m₁, st) ← ProbComp.eval (adv.choose n (encProd F.encDesc encBits (d, F.encode d pk)))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := (F.dlChameleonHash d).hash pk (ofBits m₀) r
  let r' := (F.dlChameleonHash d).forge sk (ofBits m₀) r (ofBits m₁)
  ProbComp.eval (adv.guess n st (F.encode d h, r'.val.bits))

/-- Ideal setup-parameterized word-level trapdoor indistinguishability game matching
`dlWordTrapdoorRealGame`. -/
noncomputable def dlWordTrapdoorIdealGame (setup : ℕ → PMF F.Desc)
    (adv : ChameleonHash.TrapdoorAdversary (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← F.dlValidKeyDist d
  let (_, m₁, st) ← ProbComp.eval (adv.choose n (encProd F.encDesc encBits (d, F.encode d pk)))
  let r' ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := (F.dlChameleonHash d).hash pk (ofBits m₁) r'
  ProbComp.eval (adv.guess n st (F.encode d h, r'.val.bits))

/-- Exact distribution identity between the setup-parameterized real and ideal word-level
trapdoor games. -/
theorem dlWordTrapdoorRealGame_eq_idealGame (setup : ℕ → PMF F.Desc)
    (adv : ChameleonHash.TrapdoorAdversary (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool))
    (n : ℕ) :
    F.dlWordTrapdoorRealGame setup adv n = F.dlWordTrapdoorIdealGame setup adv n := by
  unfold dlWordTrapdoorRealGame dlWordTrapdoorIdealGame
  refine PMF.bind_congr_on_support (setup n) _ _ fun d _ => ?_
  refine PMF.bind_congr_on_support (F.dlValidKeyDist d) _ _ fun ⟨pk, sk⟩ hkey => ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨m₀, m₁, st⟩ _ => ?_
  have hv := F.validKey_of_mem_support_dlValidKeyDist hkey
  have hmap := congrArg
    (fun q => q.map (Prod.map (F.encode d) (fun r : ZMod (F.order d) => r.val.bits)))
    ((F.dlChameleonHash d).eval_forge_pair_eq hv (ofBits m₀) (ofBits m₁))
  simpa [pmf_norm, Function.comp_def] using
    congrArg (·.bind fun p => ProbComp.eval (adv.guess n st p)) hmap

/-- **Concrete zero-error setup-parameterized trapdoor indistinguishability**: across any group
setup `setup`, real and ideal word-level trapdoor games are `0`-error indistinguishable for any
`Resource` and `Within`. -/
theorem dlWordTrapdoorIndistinguishableWithin_zero (setup : ℕ → PMF F.Desc)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ChameleonHash.TrapdoorAdversary (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) → Prop) :
    Game.IndistinguishableWithin (F.dlWordTrapdoorRealGame setup)
      (F.dlWordTrapdoorIdealGame setup) Within (fun _ _ => 0) :=
  fun n _ adv _ => by simp [F.dlWordTrapdoorRealGame_eq_idealGame setup adv n]

/-! ### Typed and word-level reductions from collision resistance to `DiscreteLog` -/

/-- Typed reduction from a fixed-group `dlChameleonHash` collision finder to a `ZMod (F.order d)`
discrete-logarithm solver: whenever `adversary pk` outputs a genuine collision
`(m₀, r₀) ≠ (m₁, r₁)` with equal hashes, it recovers `α = (r₁ - r₀)⁻¹ * (m₀ - m₁)`. -/
def dlChameleonCollisionToDiscreteLog (d : F.Desc)
    (adversary : F.Carrier d →
      ProbComp ((ZMod (F.order d) × ZMod (F.order d)) ×
        (ZMod (F.order d) × ZMod (F.order d))))
    (pk : F.Carrier d) : ProbComp (ZMod (F.order d)) := do
  let ((m₀, r₀), (m₁, r₁)) ← adversary pk
  return if (m₀, r₀) ≠ (m₁, r₁) ∧
      (F.dlChameleonHash d).hash pk m₀ r₀ = (F.dlChameleonHash d).hash pk m₁ r₁ then
    (r₁ - r₀)⁻¹ * (m₀ - m₁)
  else 0

/-- Single-group exact reduction bound: for uniform `α : ZMod (F.order d)`, the probability that
`adversary (α • g)` finds a `dlChameleonHash` collision is at most `dlAdvantage` of
`dlChameleonCollisionToDiscreteLog`. -/
theorem succProbability_dlChameleonCollision_le_dlAdvantage (d : F.Desc)
    (adversary : F.Carrier d →
      ProbComp ((ZMod (F.order d) × ZMod (F.order d)) ×
        (ZMod (F.order d) × ZMod (F.order d)))) :
    Game.succProbability
      ((F.dlChameleonHash d).collisionGame
        (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).map (· • F.generator d))
        (fun _ => adversary) 0) ≤
      dlAdvantage (F.order d) (F.generator d)
        (F.dlChameleonCollisionToDiscreteLog d adversary) := by
  unfold dlAdvantage
  simp only [Game.succProbability, Experiment.succProbability, ChameleonHash.collisionGame,
    dlExperiment, dlChallenge, dlChameleonCollisionToDiscreteLog, ProbComp.eval_uniform,
    pmf_norm]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨m₀, r₀⟩, ⟨m₁, r₁⟩⟩ _ => ?_
  by_cases hm : (m₀, r₀) ≠ (m₁, r₁)
  · by_cases heq : (F.dlChameleonHash d).hash (α • F.generator d) m₀ r₀ =
        (F.dlChameleonHash d).hash (α • F.generator d) m₁ r₁
    · simp [hm, heq, F.inv_mul_eq_of_pedersenCommit_eq hm heq]
    · simp [heq]
  · have hpair : m₀ = m₁ ∧ r₀ = r₁ := by simpa [Prod.ext_iff] using not_not.mp hm
    simp [hpair.1, hpair.2]

/-- Encoding of a word-level chameleon-hash collision pair `((m₀, r₀), (m₁, r₁))`. -/
abbrev encWordDLCollision :
    ((List Bool × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd (encProd encBits encBits) (encProd encBits encBits)

/-- Computable word-level check that `out = ((m₀, r₀), (m₁, r₁))` is a canonical chameleon-hash
collision under encoded group parameters `d` and encoded key `encPk`. -/
def isWordDLChameleonCollision (d : F.Desc) (encPk : List Bool)
    (out : (List Bool × List Bool) × (List Bool × List Bool)) : Bool :=
  let ((m₀, r₀), (m₁, r₁)) := out
  (decide (m₀ ≠ m₁) || decide (r₀ ≠ r₁)) &&
    F.validPedersenMessageBool d m₀ && F.validPedersenMessageBool d r₀ &&
    F.validPedersenMessageBool d m₁ && F.validPedersenMessageBool d r₁ &&
    decide (F.encodePedersenCommit (d, encPk, ofBits m₀, ofBits r₀) =
      F.encodePedersenCommit (d, encPk, ofBits m₁, ofBits r₁))

/-- `isWordDLChameleonCollision` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isWordDLChameleonCollision :
    ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × ((List Bool × List Bool) × (List Bool × List Bool)) =>
        F.isWordDLChameleonCollision p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encBits) encWordDLCollision)
      encBool := by
  have horder := F.computableInPolyTime_order
  have hcommit := F.computableInPolyTime_encodePedersenCommit
  have hvalid := F.computableInPolyTime_validPedersenMessageBool
  unfold isWordDLChameleonCollision
  polytime

private theorem word_pair_zmod_ne_of_canonical {q : ℕ} {m₀ r₀ m₁ r₁ : List Bool}
    (hm₀ : ofBits m₀ < q ∧ (ofBits m₀).bits = m₀)
    (hr₀ : ofBits r₀ < q ∧ (ofBits r₀).bits = r₀)
    (hm₁ : ofBits m₁ < q ∧ (ofBits m₁).bits = m₁)
    (hr₁ : ofBits r₁ < q ∧ (ofBits r₁).bits = r₁)
    (hne : m₀ ≠ m₁ ∨ r₀ ≠ r₁) :
    ((ofBits m₀ : ZMod q), (ofBits r₀ : ZMod q)) ≠
      ((ofBits m₁ : ZMod q), (ofBits r₁ : ZMod q)) := by
  intro heq
  have hz₁ : (ofBits m₀ : ZMod q) = (ofBits m₁ : ZMod q) := congrArg Prod.fst heq
  have hz₂ : (ofBits r₀ : ZMod q) = (ofBits r₁ : ZMod q) := congrArg Prod.snd heq
  have hn₁ : ofBits m₀ = ofBits m₁ := by
    have := congrArg ZMod.val hz₁
    simpa [ZMod.val_natCast_of_lt hm₀.1, ZMod.val_natCast_of_lt hm₁.1] using this
  have hn₂ : ofBits r₀ = ofBits r₁ := by
    have := congrArg ZMod.val hz₂
    simpa [ZMod.val_natCast_of_lt hr₀.1, ZMod.val_natCast_of_lt hr₁.1] using this
  rcases hne with hm | hr
  · exact hm (by rw [← hm₀.2, ← hm₁.2, hn₁])
  · exact hr (by rw [← hr₀.2, ← hr₁.2, hn₂])

/-- On an encoded group element `F.encode d pk`, `isWordDLChameleonCollision` holds iff all four
words are canonical modulo `F.order d`, the decoded pairs in `ZMod (F.order d)` are distinct,
and their `dlChameleonHash` values coincide. -/
theorem isWordDLChameleonCollision_encode_iff (d : F.Desc) (pk : F.Carrier d)
    (m₀ r₀ m₁ r₁ : List Bool) :
    F.isWordDLChameleonCollision d (F.encode d pk) ((m₀, r₀), (m₁, r₁)) = true ↔
      F.ValidPedersenMessage d m₀ ∧ F.ValidPedersenMessage d r₀ ∧
        F.ValidPedersenMessage d m₁ ∧ F.ValidPedersenMessage d r₁ ∧
        (m₀ ≠ m₁ ∨ r₀ ≠ r₁) ∧
        (F.dlChameleonHash d).hash pk (ofBits m₀) (ofBits r₀) =
          (F.dlChameleonHash d).hash pk (ofBits m₁) (ofBits r₁) := by
  simp only [isWordDLChameleonCollision, validPedersenMessageBool_eq_true_iff,
    encodePedersenCommit_encode, (F.encode_injective d).eq_iff, dlChameleonHash,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-- Setup-parameterized word-level collision game for `dlChameleonHash` with uniform key exponent
`α : ZMod (F.order d)`. -/
noncomputable def dlChameleonCollisionGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let pk := α • F.generator d
  let out ← ProbComp.eval (adversary n (encProd F.encDesc encBits (d, F.encode d pk)))
  return F.isWordDLChameleonCollision d (F.encode d pk) out

/-- Setup-parameterized word-level collision game for `dlChameleonHash` with uniform nonzero
trapdoor `sk` (`ValidKey (sk • g) sk`). -/
noncomputable def dlChameleonValidCollisionGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) : Game := do
  let d ← setup n
  let (pk, _) ← F.dlValidKeyDist d
  let out ← ProbComp.eval (adversary n (encProd F.encDesc encBits (d, F.encode d pk)))
  return F.isWordDLChameleonCollision d (F.encode d pk) out

/-- Computable word-level reduction from a `dlChameleonHash` collision finder to a `discreteLogGame`
solver: on valid word collisions, recovers `α` via `extractNat` in canonical binary. -/
def dlChameleonToDLAdversary
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let out ← adversary n (encProd F.encDesc encBits input)
  let (d, encPk) := input
  let ((m₀, r₀), (m₁, r₁)) := out
  return if F.isWordDLChameleonCollision d encPk out then
    (extractNat (F.order d) (ofBits r₁) (ofBits m₀) (ofBits r₀) (ofBits m₁)).bits
  else []

/-- `dlChameleonToDLAdversary` preserves uniform strict PPT. -/
theorem isPPTOn_dlChameleonToDLAdversary
    {adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))}
    (hA : IsPPTOn (encProd encUnary encBits) encWordDLCollision
      (fun input => adversary input.1 input.2)) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.dlChameleonToDLAdversary adversary input.1 input.2) := by
  unfold dlChameleonToDLAdversary
  refine (hA.preprocess
    (prepare := fun input : ℕ × F.Desc × List Bool =>
      (input.1, encProd F.encDesc encBits input.2)) (by polytime)).bind_with ?_
  have horder := F.computableInPolyTime_order
  have hcoll := F.computableInPolyTime_isWordDLChameleonCollision
  exact (by polytime : ComputableInPolyTime
    (fun p : (ℕ × F.Desc × List Bool) ×
        ((List Bool × List Bool) × (List Bool × List Bool)) =>
      if F.isWordDLChameleonCollision p.1.2.1 p.1.2.2 p.2 then
        (extractNat (F.order p.1.2.1) (ofBits p.2.2.2) (ofBits p.2.1.1)
          (ofBits p.2.1.2) (ofBits p.2.2.1)).bits
      else [])
    (encProd (encProd encUnary (encProd F.encDesc encBits)) encWordDLCollision)
    encBits).isPPTOn

/-- **Exact collision-to-DLOG bound (`loss = 1, err = 0`)**: every collision found in
`dlChameleonCollisionGame` solves `F.discreteLogGame setup (F.dlChameleonToDLAdversary adv)`. -/
theorem succProbability_dlChameleonCollisionGame_le_discreteLogGame (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.succProbability (F.dlChameleonCollisionGame setup adversary n) ≤
      Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonToDLAdversary adversary) n) := by
  simp only [Game.succProbability, dlChameleonCollisionGame, discreteLogGame,
    dlChameleonToDLAdversary, pmf_norm]
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  refine PMF.bind_apply_mono_on_support _ true fun d _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨m₀, r₀⟩, ⟨m₁, r₁⟩⟩ _ => ?_
  cases hc : F.isWordDLChameleonCollision d (F.encode d (α • F.generator d))
      ((m₀, r₀), (m₁, r₁))
  · simp
  · obtain ⟨hm₀, hr₀, hm₁, hr₁, hne, heq⟩ :=
      (F.isWordDLChameleonCollision_encode_iff d _ _ _ _ _).mp hc
    have hzne := word_pair_zmod_ne_of_canonical hm₀ hr₀ hm₁ hr₁ hne
    have hex := F.extractNat_eq_of_pedersenCommit_eq d α hzne heq
    simp [ofBits_bits, hex]

/-- **Concrete `SuccWithin` transfer (`loss = 1, err = 0`)**: concrete `DiscreteLog` security
transfers directly to `dlChameleonCollisionGame`. -/
theorem succWithin_dlChameleonCollisionGame_of_discreteLog {setup : ℕ → PMF F.Desc}
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (F.dlChameleonToDLAdversary adv)) :
    Game.SuccWithin (F.dlChameleonCollisionGame setup) TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  simpa using hdlog.of_reduction F.dlChameleonToDLAdversary mapRes (fun _ _ => 1) (fun _ _ => 0)
    hwithin fun n _ adv _ => by
      simpa using F.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup adv n

/-- Asymptotic collision resistance: `DiscreteLog` implies collision resistance. -/
theorem dlChameleonCollisionResistant_of_discreteLog {setup : ℕ → PMF F.Desc}
    (hdlog : F.DiscreteLog setup) :
    ∀ adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)),
      IsPPTOn (encProd encUnary encBits) encWordDLCollision
        (fun input => adversary input.1 input.2) →
      Negligible fun n => Game.succProbability (F.dlChameleonCollisionGame setup adversary n) :=
  fun adv hA =>
    negligible_of_eventually_le (hdlog (F.dlChameleonToDLAdversary adv)
      (F.isPPTOn_dlChameleonToDLAdversary hA))
      (Filter.Eventually.of_forall
        (F.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup adv))

/-- Fixed-group comparison between nonzero `dlValidKeyDist` and uniform `ZMod (F.order d)`: for
every group `d`, conditioning away `sk = 0` incurs at most factor `2` (since `F.order d ≥ 2`). -/
private theorem dlValidKeyDist_bind_true_le_two_mul (d : F.Desc)
    (p : F.Carrier d → PMF Bool) :
    ((F.dlValidKeyDist d).bind fun kv => p kv.1) true ≤
      2 * ((PMF.uniformOfFintype (ZMod (F.order d))).bind
        fun α => p (α • F.generator d)) true := by
  have : Nontrivial (ZMod (F.order d)) := ZMod.nontrivial_iff.mpr (F.prime_order d).ne_one
  have : Nonempty {sk : ZMod (F.order d) // sk ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have hge2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hmul : (F.order d : ENNReal) ≤ 2 * ((F.order d - 1 : ℕ) : ENNReal) := by
    exact_mod_cast (by omega : F.order d ≤ 2 * (F.order d - 1))
  have hinv : ((Fintype.card {sk : ZMod (F.order d) // sk ≠ 0} : ℕ) : ENNReal)⁻¹ ≤
      2 * ((F.order d : ℕ) : ENNReal)⁻¹ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card,
      show ((F.order d - 1 : ℕ) : ENNReal)⁻¹ = 2 * (2 * ((F.order d - 1 : ℕ) : ENNReal))⁻¹ by
        rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]]
    gcongr
  let g : ZMod (F.order d) → ENNReal :=
    fun α => ((F.order d : ℕ) : ENNReal)⁻¹ * p (α • F.generator d) true
  calc ((F.dlValidKeyDist d).bind fun kv => p kv.1) true
      = ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0},
          ((Fintype.card {sk : ZMod (F.order d) // sk ≠ 0} : ℕ) : ENNReal)⁻¹ *
            p (sk.val • F.generator d) true := by
        simp [dlValidKeyDist, pmf_norm, PMF.bind_apply, PMF.uniformOfFintype_apply]
    _ ≤ ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0}, 2 * g sk.val :=
        CompleteLattice.summable.tsum_le_tsum (fun sk => by
          simpa [g, mul_assoc] using mul_le_mul_of_nonneg_right hinv (by simp))
          CompleteLattice.summable
    _ = 2 * ∑' sk : {sk : ZMod (F.order d) // sk ≠ 0}, g sk.val := ENNReal.tsum_mul_left
    _ ≤ 2 * ∑' α : ZMod (F.order d), g α :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective Subtype.val_injective g) (by simp)
    _ = 2 * ((PMF.uniformOfFintype (ZMod (F.order d))).bind
          fun α => p (α • F.generator d)) true := by
        simp [g, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]

/-- **Valid-key collision-to-DLOG bound (`loss = 2, err = 0`)**: even when the key exponent `sk` is
sampled strictly nonzero (`dlValidKeyDist`), collision success is at most twice the `DiscreteLog`
success of `dlChameleonToDLAdversary`. -/
theorem succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.succProbability (F.dlChameleonValidCollisionGame setup adversary n) ≤
      2 * Game.succProbability
        (F.discreteLogGame setup (F.dlChameleonToDLAdversary adversary) n) := by
  let q : ∀ d : F.Desc, F.Carrier d → PMF Bool := fun d pk =>
    (ProbComp.eval (adversary n (encProd F.encDesc encBits (d, F.encode d pk)))).bind fun out =>
      PMF.pure (F.isWordDLChameleonCollision d (F.encode d pk) out)
  have hvalid :
      (F.dlChameleonValidCollisionGame setup adversary n) true ≤
        2 * (F.dlChameleonCollisionGame setup adversary n) true := by
    calc (F.dlChameleonValidCollisionGame setup adversary n) true
        = ∑' d : F.Desc, (setup n) d * ((F.dlValidKeyDist d).bind fun kv => q d kv.1) true := by
          simp [q, dlChameleonValidCollisionGame, PMF.bind_apply]
      _ ≤ ∑' d : F.Desc, 2 * ((setup n) d *
            ((PMF.uniformOfFintype (ZMod (F.order d))).bind
              fun α => q d (α • F.generator d)) true) :=
          CompleteLattice.summable.tsum_le_tsum (fun d => by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (F.dlValidKeyDist_bind_true_le_two_mul d (q d)) (by simp))
            CompleteLattice.summable
      _ = 2 * (F.dlChameleonCollisionGame setup adversary n) true := by
          rw [ENNReal.tsum_mul_left]
          simp [q, dlChameleonCollisionGame, PMF.bind_apply]
  have hreal :
      ((F.dlChameleonValidCollisionGame setup adversary n) true).toReal ≤
        (2 * (F.dlChameleonCollisionGame setup adversary n) true).toReal := by
    ennreal_to_real using hvalid
  have hvalidNN :
      Game.succProbability (F.dlChameleonValidCollisionGame setup adversary n) ≤
        2 * Game.succProbability (F.dlChameleonCollisionGame setup adversary n) :=
    NNReal.coe_le_coe.mp <| by simpa [Game.succProbability, ENNReal.toReal_mul] using hreal
  exact hvalidNN.trans <| mul_le_mul_of_nonneg_left
    (F.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup adversary n) (by simp)

/-- **Concrete `SuccWithin` transfer (`loss = 2, err = 0`)** for nonzero-trapdoor keys
(`dlChameleonValidCollisionGame`). -/
theorem succWithin_dlChameleonValidCollisionGame_of_discreteLog {setup : ℕ → PMF F.Desc}
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (F.dlChameleonToDLAdversary adv)) :
    Game.SuccWithin (F.dlChameleonValidCollisionGame setup) TargetWithin
      (fun n r => 2 * ε n (mapRes n r)) := by
  simpa using hdlog.of_reduction F.dlChameleonToDLAdversary mapRes (fun _ _ => 2) (fun _ _ => 0)
    hwithin fun n _ adv _ => by
      simpa using
        F.succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame setup adv n

/-! ### Trapdoor collision break and `ValidKey` boundary separations -/

/-- Computable word-level trapdoor collision finder for `dlChameleonHash` at group `d` with known
trapdoor `sk`, outputting canonical binary encodings of `((0, 0), (1, forge sk 0 0 1))`. -/
def dlWordTrapdoorCollider (d : F.Desc) (sk : ZMod (F.order d)) :
    ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)) :=
  fun _ _ =>
    let r' := (F.dlChameleonHash d).forge sk 0 0 1
    pure (((0 : ℕ).bits, (0 : ℕ).bits), ((1 : ℕ).bits, r'.val.bits))

/-- Word-level collision game at fixed group parameters `d` and fixed public key `pk`. -/
noncomputable def dlWordKeyCollisionGame (d : F.Desc) (pk : F.Carrier d)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) : Game := do
  let out ← ProbComp.eval (adversary n (encProd F.encDesc encBits (d, F.encode d pk)))
  return F.isWordDLChameleonCollision d (F.encode d pk) out

/-- Knowing a valid trapdoor `sk` for `pk` (`ValidKey pk sk`) makes `dlWordTrapdoorCollider d sk`
succeed with probability `1` in `dlWordKeyCollisionGame d pk`. -/
theorem succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hvalid : (F.dlChameleonHash d).ValidKey pk sk) (n : ℕ) :
    Game.succProbability (F.dlWordKeyCollisionGame d pk (F.dlWordTrapdoorCollider d sk) n) = 1 := by
  have hlt1 : 1 < F.order d := (F.prime_order d).one_lt
  have hltr : ((F.dlChameleonHash d).forge sk 0 0 1).val < F.order d := ZMod.val_lt _
  have hhash := ((F.dlChameleonHash d).hash_forge hvalid 0 0 1).symm
  have h0 : ofBits [] = 0 := rfl
  have h1 : ofBits [true] = 1 := by decide
  have hr : ofBits (((F.dlChameleonHash d).forge sk 0 0 1).val.bits) =
      ((F.dlChameleonHash d).forge sk 0 0 1).val := ofBits_bits _
  have hcoll :
      F.isWordDLChameleonCollision d (F.encode d pk)
        (([], []), ([true], ((F.dlChameleonHash d).forge sk 0 0 1).val.bits)) = true := by
    rw [F.isWordDLChameleonCollision_encode_iff]
    refine ⟨⟨by omega, by rfl⟩, ⟨by omega, by rfl⟩,
      ⟨by omega, by decide⟩, ⟨by omega, by rw [hr]⟩, Or.inl (by decide), ?_⟩
    simpa [h0, h1, hr] using hhash
  have hgame :
      F.dlWordKeyCollisionGame d pk (F.dlWordTrapdoorCollider d sk) n = PMF.pure true := by
    simp only [dlWordKeyCollisionGame, dlWordTrapdoorCollider, pmf_norm]
    exact congrArg PMF.pure hcoll
  simp [hgame, Game.succProbability]

/-- **Word-level trapdoor collision separation**: for any `(n, r)` admitting
`dlWordTrapdoorCollider d sk` when `(F.dlChameleonHash d).ValidKey pk sk`, concrete collision
resistance fails for every `ε n r < 1`. -/
theorem not_dlWordKeyCollisionSuccWithin_of_trapdoor (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hvalid : (F.dlChameleonHash d).ValidKey pk sk)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (F.dlWordTrapdoorCollider d sk)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (F.dlWordKeyCollisionGame d pk) Within ε :=
  Game.SuccWithin.not_of_lt n r (F.dlWordTrapdoorCollider d sk) hw <| by
    simpa [F.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one d hvalid n] using hε

/-- Computable distinguisher probing `ValidKey` on `dlChameleonHash`: requests messages `(0, 1)`
and tests whether the returned hash equals `(F.dlChameleonHash d).hash pk 1 r'`. -/
def dlInvalidKeyDistinguisher (d : F.Desc) :
    ChameleonHash.TrapdoorAdversary (F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))
      (F.Carrier d) (F.Carrier d) where
  choose _ pk := pure (0, 1, pk)
  guess _ pk p := pure (decide (p.1 = (F.dlChameleonHash d).hash pk 1 p.2))

private theorem dl_hash_zero_ne_forge_one (d : F.Desc) {pk : F.Carrier d}
    {sk : ZMod (F.order d)} (hbad : ¬ (F.dlChameleonHash d).ValidKey pk sk)
    (r : ZMod (F.order d)) :
    (F.dlChameleonHash d).hash pk 0 r ≠
      (F.dlChameleonHash d).hash pk 1 ((F.dlChameleonHash d).forge sk 0 r 1) := by
  intro heq
  apply hbad
  by_cases hsk : sk = 0
  · subst hsk
    have h0 : F.generator d + r • pk = 0 + r • pk := by
      simpa [dlChameleonHash, dlChameleonForge, pedersenCommit] using heq.symm
    exact False.elim (F.generator_ne_zero d (add_right_cancel h0))
  · refine ⟨hsk, ?_⟩
    have hmul : F.generator d + (r + -sk⁻¹) • pk = r • pk := by
      simpa [dlChameleonHash, dlChameleonForge, pedersenCommit, sub_eq_add_neg] using heq.symm
    have hdiff : (F.generator d - sk⁻¹ • pk) + r • pk = 0 + r • pk := by
      calc (F.generator d - sk⁻¹ • pk) + r • pk
          = F.generator d + (r + -sk⁻¹) • pk := by rw [add_smul, neg_smul]; abel
        _ = r • pk := hmul
        _ = 0 + r • pk := (zero_add _).symm
    have hinv : sk⁻¹ • pk = F.generator d := (sub_eq_zero.mp (add_right_cancel hdiff)).symm
    calc sk • F.generator d
        = sk • (sk⁻¹ • pk) := by rw [hinv]
      _ = (sk * sk⁻¹) • pk := smul_smul sk sk⁻¹ pk
      _ = pk := by rw [mul_inv_cancel₀ hsk, one_smul]

/-- **Boundary separation on `ValidKey`**: whenever `¬ (F.dlChameleonHash d).ValidKey pk sk`
(whether `sk = 0` or `sk • g ≠ pk`), `dlInvalidKeyDistinguisher d` achieves exact distinguishing
advantage `1` between `trapdoorRealGame` and `trapdoorIdealGame` at `(pk, sk)`. -/
theorem advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hbad : ¬ (F.dlChameleonHash d).ValidKey pk sk) (n : ℕ) :
    Game.advantage
      ((F.dlChameleonHash d).trapdoorRealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n)
      ((F.dlChameleonHash d).trapdoorIdealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n) = 1 := by
  have hreal :
      (F.dlChameleonHash d).trapdoorRealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n = PMF.pure false := by
    simp [ChameleonHash.trapdoorRealGame, dlInvalidKeyDistinguisher,
      F.dl_hash_zero_ne_forge_one d hbad, pmf_norm]
  have hideal :
      (F.dlChameleonHash d).trapdoorIdealGame (fun _ => PMF.pure (pk, sk))
        (F.dlInvalidKeyDistinguisher d) n = PMF.pure true := by
    simp [ChameleonHash.trapdoorIdealGame, dlInvalidKeyDistinguisher, pmf_norm]
  simp [hreal, hideal, Game.advantage, Game.succProbability]

/-- **`ValidKey` separation theorem**: if `¬ (F.dlChameleonHash d).ValidKey pk sk`, concrete
trapdoor indistinguishability at `fun _ => PMF.pure (pk, sk)` fails for every `(n, r)` admitting
`dlInvalidKeyDistinguisher d` with `ε n r < 1`. -/
theorem not_dlTrapdoorIndistinguishableWithin_of_invalidKey (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hbad : ¬ (F.dlChameleonHash d).ValidKey pk sk)
    {Resource : Type*}
    {Within : ℕ → Resource →
      ChameleonHash.TrapdoorAdversary (F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))
        (F.Carrier d) (F.Carrier d) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r (F.dlInvalidKeyDistinguisher d)) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      ((F.dlChameleonHash d).trapdoorRealGame (fun _ => PMF.pure (pk, sk)))
      ((F.dlChameleonHash d).trapdoorIdealGame (fun _ => PMF.pure (pk, sk)))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (F.dlInvalidKeyDistinguisher d) hw <| by
    simpa [F.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one d hbad n] using hε

end PrimeOrderGroupFamily

end Cslib.Crypto
