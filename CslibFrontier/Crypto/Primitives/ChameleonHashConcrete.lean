/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Security and Reductions for Chameleon Hash Functions

Provides concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` theorems, finite-control
computable reductions (`ControlProfile`), and boundary-separation counterexamples on top of
`CslibFrontier.Crypto.Primitives.ChameleonHash`.

## Main definitions

* `Cslib.Crypto.ChameleonHash.trapdoorCollider`: computable trapdoor collision finder for any
  `ChameleonHash` instance.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlValidKeyDist`: uniform distribution over valid nonzero
  `(pk, sk)` key pairs for `dlChameleonHash`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIdealGame`: setup-parameterized word-level
  trapdoor indistinguishability games.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonToDLAdversary`: computable word-level reduction
  from `dlChameleonHash` collision finding to `discreteLogGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.WithinChameleonCollisionControl`,
  `Cslib.Crypto.PrimeOrderGroupFamily.WithinDiscreteLogControl`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonToDLSteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonToDLControlProfile`: finite-control concrete
  resource predicates and mapped reduction profile.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorCollider`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlInvalidKeyDistinguisher`: computable collision and
  invalid-key counterexamples.

## Main results

* `Cslib.Crypto.ChameleonHash.trapdoorIndistinguishableWithin_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlWordTrapdoorIndistinguishableWithin_zero`: zero-error
  concrete trapdoor indistinguishability and asymptotic `ChameleonHash.trapdoorIndistinguishable`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_dlChameleonToDLAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_dlChameleonToDLAdversary`:
  uniform strict-PPT and finite-control overhead preservation for `dlChameleonToDLAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonCollisionGame_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonValidCollisionGame_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.discreteLog_of_controlWithin`: concrete finite-control
  collision-to-DLOG transfers (`loss = 1` and `loss = 2`) and asymptotic `DiscreteLog` recovery.
* `ChameleonHash.succProbability_collisionGame_trapdoorCollider_eq_one`,
  `PrimeOrderGroupFamily.succProbability_dlWordKeyCollisionGame_trapdoorCollider_eq_one`,
  `PrimeOrderGroupFamily.advantage_trapdoor_dlInvalidKeyDistinguisher_eq_one`:
  probability-`1` trapdoor collision breaks and `ValidKey` boundary separations.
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

/-! ### Word-level reductions from collision resistance to `DiscreteLog` -/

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
  have horder := F.computableInPolyTime_order
  have hcoll := F.computableInPolyTime_isWordDLChameleonCollision
  unfold dlChameleonToDLAdversary
  realize_ppt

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

open Probability.ControlTime in
/-- A word-level `dlChameleonHash` collision adversary runs within finite-control profile `B` on
`(encProd encUnary encBits)`. -/
abbrev WithinChameleonCollisionControl (_F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))) :
    Prop :=
  WithinControlProfile (encProd encUnary encBits) encWordDLCollision n B
    fun p => adversary p.1 p.2

open Probability.ControlTime in
/-- A discrete-logarithm solver over `F` runs within finite-control profile `B` on
`F.encDiscreteLogInput`. -/
abbrev WithinDiscreteLogControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encDiscreteLogInput encBits n B fun p => adversary p.1 p.2

open Probability.ControlTime in
/-- Step schedule achieved by `dlChameleonToDLAdversary` with reduction constants `(c, d)` and
target collision adversary profile `t`. -/
def dlChameleonToDLSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) (gluePoly c d)

open Probability.ControlTime in
/-- Finite-control profile mapped by `dlChameleonToDLAdversary` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
def dlChameleonToDLControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := dlChameleonToDLSteps c d B.profile

open Probability.ControlTime in
/-- Polynomial closure of `dlChameleonToDLSteps`. -/
theorem polynomiallyBounded_dlChameleonToDLSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (dlChameleonToDLSteps c d t) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs1 : PolynomiallyBounded
      (fun m => 3 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
    (((PolynomiallyBounded.const 3).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime hs1 hg

open Probability.ControlTime in
/-- Explicit finite-control bound for `F.dlChameleonToDLAdversary`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of the adversary and `n` lift any
`WithinChameleonCollisionControl` adversary to `WithinDiscreteLogControl`. -/
theorem exists_withinControlProfile_dlChameleonToDLAdversary :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (adv : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool))),
        F.WithinChameleonCollisionControl n B adv →
        F.WithinDiscreteLogControl n (dlChameleonToDLControlProfile kGlue sGlue c d B)
          (F.dlChameleonToDLAdversary adv) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × F.Desc × List Bool => (p.1, encProd F.encDesc encBits p.2))
      F.encDiscreteLogInput (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hp⟩ := exists_prepare_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, hk⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id)
      (encIn := F.encDiscreteLogInput) fun _ => rfl)
  have horder := F.computableInPolyTime_order
  have hcoll := F.computableInPolyTime_isWordDLChameleonCollision
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) ×
          ((List Bool × List Bool) × (List Bool × List Bool)) =>
        if F.isWordDLChameleonCollision p.1.2.1 p.1.2.2 p.2 then
          (extractNat (F.order p.1.2.1) (ofBits p.2.2.2) (ofBits p.2.1.1)
            (ofBits p.2.1.2) (ofBits p.2.2.1)).bits
        else [])
      (encProd (encProd encUnary (encProd F.encDesc encBits)) encWordDLCollision) encBits := by
    realize_ppt
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, hpure⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + t₂ + t₁ + 4, s₁ + s₂ + s₃ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B adv hA => ?_⟩
  have hfirst : ComputesInControlTimeOn F.encDiscreteLogInput
      (encProd F.encDiscreteLogInput encWordDLCollision) (t₂ + (B.tapes + t₁ + 2))
      (s₂ + (s₁ + B.states + compOverheadStates))
      (fun x => 3 * gluePoly c d (F.encDiscreteLogInput x).length +
        stepEnvelope B.profile (gluePoly c d (F.encDiscreteLogInput x).length) + 4)
      (fun x => (fun out => (x, out)) <$> adv x.1 (encProd F.encDesc encBits x.2)) := by
    refine (hk (hp hA)).mono le_rfl le_rfl fun x => ?_
    have h₁ := gluePoly_mono (show c₁ ≤ c by omega) (show d₁ ≤ d by omega)
      (le_refl (F.encDiscreteLogInput x).length)
    have h₂ := gluePoly_mono (show c₂ ≤ c by omega) (show d₂ ≤ d by omega)
      (le_refl (F.encDiscreteLogInput x).length)
    have hs := stepEnvelope_mono B.profile h₁
    omega
  have hsecond : ComputesInControlTimeOn (encProd F.encDiscreteLogInput encWordDLCollision) encBits
      t₃ s₃ (fun p => gluePoly c d (encProd F.encDiscreteLogInput encWordDLCollision p).length)
      (fun p => pure
        (if F.isWordDLChameleonCollision p.1.2.1 p.1.2.2 p.2 then
          (extractNat (F.order p.1.2.1) (ofBits p.2.2.2) (ofBits p.2.1.1)
            (ofBits p.2.1.2) (ofBits p.2.2.1)).bits
        else [])) :=
    hpure.mono le_rfl le_rfl fun p =>
      gluePoly_mono (show c₃ ≤ c by omega) (show d₃ ≤ d by omega) le_rfl
  have hcomb := hfirst.bind_seqTime
    (t₁ := fun m => 3 * gluePoly c d m + stepEnvelope B.profile (gluePoly c d m) + 4)
    (gluePoly_mono_right c d) hsecond
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [dlChameleonToDLControlProfile]; omega
  · dsimp only [dlChameleonToDLControlProfile]; omega
  simp only [dlChameleonToDLAdversary, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def]

open Probability.ControlTime in
/-- **Concrete finite-control `SuccWithin` transfer (`loss = 1`)**: discrete-logarithm
security under `WithinDiscreteLogControl` implies collision resistance of
`dlChameleonCollisionGame` under `WithinChameleonCollisionControl`. -/
theorem dlChameleonCollisionGame_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (F.dlChameleonCollisionGame setup) F.WithinChameleonCollisionControl
        fun n B => ε n (dlChameleonToDLControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_⟩
  exact (F.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup adv n).trans
    (hdlog n _ (F.dlChameleonToDLAdversary adv) (hmap n B adv hA))

open Probability.ControlTime in
/-- Recover asymptotic `PrimeOrderGroupFamily.DiscreteLog` from finite-control
`WithinDiscreteLogControl` bounds that are negligible for every polynomially bounded step
profile (`#5285`). -/
theorem discreteLog_of_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.DiscreteLog setup := by
  intro adv hA
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg b hb) fun n => hdlog n b adv (hw n)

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
  have hvalidNN :
      Game.succProbability (F.dlChameleonValidCollisionGame setup adversary n) ≤
        2 * Game.succProbability (F.dlChameleonCollisionGame setup adversary n) := by
    ennreal_to_nnreal [Game.succProbability] using hvalid
  exact hvalidNN.trans <| mul_le_mul_of_nonneg_left
    (F.succProbability_dlChameleonCollisionGame_le_discreteLogGame setup adversary n) (by simp)

open Probability.ControlTime in
/-- **Concrete finite-control `SuccWithin` transfer (`loss = 2`)** for nonzero-trapdoor keys
(`dlChameleonValidCollisionGame`). -/
theorem dlChameleonValidCollisionGame_controlWithin {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame setup) (WithinDiscreteLogControl F) ε) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      Game.SuccWithin (F.dlChameleonValidCollisionGame setup) F.WithinChameleonCollisionControl
        fun n B => 2 * ε n (dlChameleonToDLControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    F.exists_withinControlProfile_dlChameleonToDLAdversary
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B adv hA => ?_⟩
  refine le_trans
    (F.succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame setup adv n) ?_
  exact mul_le_mul_of_nonneg_left (hdlog n _ (F.dlChameleonToDLAdversary adv) (hmap n B adv hA))
    (by simp)

/-- Asymptotic valid-key collision resistance: `DiscreteLog` implies valid-key collision
resistance. -/
theorem dlChameleonValidCollisionResistant_of_discreteLog {setup : ℕ → PMF F.Desc}
    (hdlog : F.DiscreteLog setup) :
    ∀ adversary : ℕ → List Bool → ProbComp ((List Bool × List Bool) × (List Bool × List Bool)),
      IsPPTOn (encProd encUnary encBits) encWordDLCollision
        (fun input => adversary input.1 input.2) →
      Negligible fun n =>
        Game.succProbability (F.dlChameleonValidCollisionGame setup adversary n) :=
  fun adv hA => by
    have hd := hdlog (F.dlChameleonToDLAdversary adv) (F.isPPTOn_dlChameleonToDLAdversary hA)
    negligible using
      F.succProbability_dlChameleonValidCollisionGame_le_two_mul_discreteLogGame setup adv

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

end PrimeOrderGroupFamily

end Cslib.Crypto
