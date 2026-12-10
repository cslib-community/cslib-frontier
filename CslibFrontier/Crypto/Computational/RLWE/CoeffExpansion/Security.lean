/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Indistinguishability of Oblivious RLWE Coefficient Expansion Queries and Keys

Formalizes concrete and asymptotic single-query indistinguishability for oblivious RLWE coefficient
expansion (`Cslib.Crypto.RLWE.CoeffExpansion`) over `Negacyclic (ZMod Q) (2 ^ m')`, stacked on
rank-1 `ModuleLWE` and `CslibFrontier.Crypto.Computational.RLWE.RankOne`:

1. **Key and ciphertext laws & concrete hybrid bounds** (`RawExpandKey`, `ExpandKey.ofRaw`,
   `uniformExpandKey`, `expandKSKLaw`, `withKeyLaw`, `withUniformKeyLaw`, `uniformLaw`,
   `keys_advantage_le`, `keys_oneTime_advantage_le`): decomposes the distinguishing advantage of a
   compressed query ciphertext paired with its `m` Galois expansion keys `{2^{m'} / 2^r + 1}` from
   uniform (or between two fixed compressed plaintexts `m₀, m₁`) into the circular-security
   decoupling gap plus rank-1 `ModuleLWE.advantage`.
2. **Approximate uniform ciphertext and expansion-key word samplers**
   (`exists_isPPTOn_approxUniformCiphertext`, `exists_isPPTOn_approxUniformExpandKey`): constructs
   strict-PPT samplers within statistical distance `2 * d / 2 ^ prec` (respectively `(1 / 2) ^ κ`)
   of encoded uniform RLWE ciphertexts and expansion keys for arbitrary positive binary moduli `Q`,
   reusing `exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision`.
3. **Novel Galois circular-security assumption and asymptotic indistinguishability steps**
   (`encodeExpandKey`, `encodeExpandAndSample`, `encodeExpandPair`, `circularRealEnsemble`,
   `circularIdealEnsemble`, `CircularSecure`, `realEnsemble`, `withUniformKeyEnsemble`,
   `uniformEnsemble`, `indistinguishable_withUniformKeyEnsemble_of_circularSecure`,
   `withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith`,
   `indistinguishable_of_circularSecure_moduleLWEWith`,
   `indistinguishable_of_circularSecure_moduleLWE`): states the novel library assumption
   `CircularSecure` decoupling the `m` unscaled Galois key-switching keys from a rank-1 Module-LWE
   sample, and proves `ComputationallyIndistinguishable (realEnsemble ...) (uniformEnsemble ...)`
   under `CircularSecure` and rank-1 `DecisionModuleLWEWith` / `DecisionModuleLWE`.

## Scope

All security statements here prove **single-query, fixed-plaintext indistinguishability** of the
joint `(ct_s, ksks)` pair against uniform strict-PPT word distinguishers, with no encryption
oracle or adversary message choice. Arbitrary secret/error laws are parameterized by the caller
(matching `DecisionModuleLWEWith`), while correctness requires short secrets/errors whose bounds
are separate from the uniform-secret specialization `indistinguishable_of_circularSecure_moduleLWE`.
Primary paper PDFs were not locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.CoeffExpansion.RawExpandKey`,
  `Cslib.Crypto.RLWE.CoeffExpansion.ExpandKey.ofRaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformExpandKey`: raw finite representation and uniform law on
  `ExpandKey m m' Q ℓ`.
* `Cslib.Crypto.RLWE.CoeffExpansion.expandKSKLaw`, `Cslib.Crypto.RLWE.CoeffExpansion.withKeyLaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyLaw`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformLaw`: real, decoupled-key hybrid, and uniform joint laws
  for `(ct_s, ksks)`.
* `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandKey`,
  `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandAndSample`,
  `Cslib.Crypto.RLWE.CoeffExpansion.encodeExpandPair`: canonical word encodings.
* `Cslib.Crypto.RLWE.CoeffExpansion.circularRealEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.circularIdealEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.CircularSecure`,
  `Cslib.Crypto.RLWE.CoeffExpansion.realEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyEnsemble`,
  `Cslib.Crypto.RLWE.CoeffExpansion.uniformEnsemble`: word ensembles and novel Galois expansion
  circular-security assumption.

## Main results

* `Cslib.Crypto.RLWE.CoeffExpansion.keys_advantage_le`,
  `Cslib.Crypto.RLWE.CoeffExpansion.keys_oneTime_advantage_le`: concrete single-query and
  two-message hybrid distinguishing advantage bounds.
* `Cslib.Crypto.RLWE.CoeffExpansion.exists_isPPTOn_approxUniformCiphertext`,
  `Cslib.Crypto.RLWE.CoeffExpansion.exists_isPPTOn_approxUniformExpandKey`: uniform PPT approximate
  samplers for encoded uniform ciphertexts and expansion keys.
* `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_withUniformKeyEnsemble_of_circularSecure`,
  `Cslib.Crypto.RLWE.CoeffExpansion.withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_of_circularSecure_moduleLWEWith`,
  `Cslib.Crypto.RLWE.CoeffExpansion.indistinguishable_of_circularSecure_moduleLWE`: decoupled-key
  and Module-LWE hybrid hops and combined asymptotic indistinguishability steps.

## References

Background references for oblivious RLWE coefficient expansion and Module-LWE (primary PDFs were
not locally inspected for internal theorem/section locators):

* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE S&P 2018, pp. 962–979.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.CoeffExpansion

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Key & Ciphertext Laws and Concrete Hybrid Advantage Bounds -/

/-- Raw coefficient-pair representation of an `ExpandKey m m' Q ℓ` carrying a canonical `Fintype`
instance for uniform sampling. -/
abbrev RawExpandKey (m m' Q ℓ : ℕ) : Type :=
  Fin m → Fin ℓ → Negacyclic (ZMod Q) (2 ^ m') × Negacyclic (ZMod Q) (2 ^ m')

/-- Package raw `(mask, body)` polynomial pairs into an `ExpandKey`. -/
@[expose] def ExpandKey.ofRaw {m m' Q ℓ : ℕ} (raw : RawExpandKey m m' Q ℓ) :
    ExpandKey m m' Q ℓ where
  keys r := ⟨fun j => ⟨(raw r j).1, (raw r j).2⟩⟩

/-- Uniform distribution over `ExpandKey m m' Q ℓ`. -/
@[expose] noncomputable def uniformExpandKey (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (ExpandKey m m' Q ℓ) :=
  (PMF.uniformOfFintype (RawExpandKey m m' Q ℓ)).map ExpandKey.ofRaw

/-- Probability law of an expansion key `ksks : ExpandKey m m' Q ℓ`: independent unscaled BFV
key-switching keys for `τ_{2^{m'} / 2^r + 1}(z) → z` across `r : Fin m`. -/
@[expose] noncomputable def expandKSKLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (z : Negacyclic (ZMod Q) (2 ^ m')) : PMF (ExpandKey m m' Q ℓ) :=
  letI : Finite (KeySwitchKey (2 ^ m') Q ℓ) :=
    Finite.of_injective
      (fun k : KeySwitchKey (2 ^ m') Q ℓ => fun j => ((k.entries j).mask, (k.entries j).body))
      fun ⟨_⟩ ⟨_⟩ h => by
        congr; funext j
        exact Ciphertext.ext (congrArg (fun f => (f j).1) h) (congrArg (fun f => (f j).2) h)
  (PMF.pi fun r : Fin m => kskLaw ℓ b errorLaw z (stepAutomorph hm r z)).map ExpandKey.mk

/-- Joint law `(ct_s, ksks)` of a compressed query ciphertext `(a, a * z + e + m_scaled)` paired
with the `m` Galois expansion keys under the same secret `z`. -/
@[expose] noncomputable def withKeyLaw {m m' Q : ℕ} (hm : m ≤ m') (ℓ b : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let z ← secretLaw
  let ksks ← expandKSKLaw hm ℓ b errorLaw z
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod Q) (2 ^ m'))
  let e ← errorLaw
  return (⟨a, a * z + e + m_scaled⟩, ksks)

/-- Hybrid joint law `(ct_s, ksks_unif)` with a real ciphertext and an independent uniform
`ExpandKey`. -/
@[expose] noncomputable def withUniformKeyLaw (m m' Q ℓ : ℕ) [NeZero Q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m')))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let ksks ← uniformExpandKey m m' Q ℓ
  let ct ← shiftCtLaw secretLaw errorLaw m_scaled
  return (ct, ksks)

/-- Ideal uniform joint law `(ct_unif, ksks_unif)` on `Ciphertext (2 ^ m') Q × ExpandKey`. -/
@[expose] noncomputable def uniformLaw (m m' Q ℓ : ℕ) [NeZero Q] :
    PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ) := do
  let ct ← uniformCiphertext (2 ^ m') Q
  let ksks ← uniformExpandKey m m' Q ℓ
  return (ct, ksks)

private theorem withUniformKeyLaw_eq_moduleLWE_bind {m m' Q ℓ : ℕ} [NeZero Q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m')) :
    withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m_scaled =
      (uniformExpandKey m m' Q ℓ).bind fun ksks =>
        (ModuleLWE.sampleLaw secretLaw errorLaw).map fun p =>
          (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q p), ksks) := by
  simp only [withUniformKeyLaw, shiftCtLaw_eq_moduleLWE_map, pmf_norm]
  rfl

/-- Concrete hybrid advantage bound for `(ct_s, ksks)` vs uniform: decomposes the distinguishing
advantage into the circular-security gap of the `m` Galois keys `{2^{m'} / 2^r + 1}` and a single
rank-1 `ModuleLWE.advantage`. -/
theorem keys_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m_scaled : Negacyclic (ZMod Q) (2 ^ m'))
    (D : Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG := evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)
    let unifKeyG := evalD (withUniformKeyLaw m m' Q ℓ
      (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)
    let unifG := evalD (uniformLaw m m' Q ℓ)
    let D_lwe A b_vec := do
      let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
      D (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
    Game.advantage realG unifG ≤
      Game.advantage realG unifKeyG + ModuleLWE.advantage secretLaw errorLaw D_lwe := by
  dsimp only
  let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_lwe : Matrix (Fin 1) (Fin 1) (Fin (2 ^ m') → ZMod Q) →
      (Fin 1 → Fin (2 ^ m') → ZMod Q) → ProbComp Bool := fun A b_vec => do
    let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
    D (shiftCt m_scaled (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
  have hmid : evalD (withUniformKeyLaw m m' Q ℓ
        (polyLaw secretLaw) (polyLaw errorLaw) m_scaled) =
      ModuleLWE.realGame secretLaw errorLaw D_lwe := by
    simp only [evalD, withUniformKeyLaw_eq_moduleLWE_bind, uniformExpandKey, ModuleLWE.realGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, D_lwe, ProbComp.eval_uniform, pmf_norm]
    pmf_swap
  have hrand : evalD (uniformLaw m m' Q ℓ) = ModuleLWE.randomGame D_lwe := by
    rw [ModuleLWE.randomGame_eq]
    simp only [evalD, uniformLaw, uniformExpandKey, ← uniform_map_shiftCt m_scaled, D_lwe,
      ProbComp.eval_uniform, pmf_norm]
  have hadv : Game.advantage
      (evalD (withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m_scaled))
      (evalD (uniformLaw m m' Q ℓ)) = ModuleLWE.advantage secretLaw errorLaw D_lwe := by
    rw [hmid, hrand]
    rfl
  game_trans [evalD (withUniformKeyLaw m m' Q ℓ
    (polyLaw secretLaw) (polyLaw errorLaw) m_scaled)] using [le_rfl, hadv.le]

/-- Concrete two-message advantage bound for `(ct_s, ksks)`: distinguishes two fixed compressed
plaintexts `m₀, m₁` with advantage bounded by the circular-security gaps plus two rank-1
`ModuleLWE` advantages. -/
theorem keys_oneTime_advantage_le {m m' Q ℓ : ℕ} (hm : m ≤ m') [NeZero Q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin (2 ^ m') → ZMod Q))
    (m₀ m₁ : Negacyclic (ZMod Q) (2 ^ m'))
    (D : Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ → ProbComp Bool) :
    let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG ms := evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) ms)
    let unifKeyG ms := evalD (withUniformKeyLaw m m' Q ℓ
      (polyLaw secretLaw) (polyLaw errorLaw) ms)
    let D_lwe ms A b_vec := do
      let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
      D (shiftCt ms (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw)
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifKeyG m₀) + Game.advantage (realG m₁) (unifKeyG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let evalD (p : PMF (Ciphertext (2 ^ m') Q × ExpandKey m m' Q ℓ)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  have h0 := keys_advantage_le hm b secretLaw errorLaw m₀ D
  have h1 := keys_advantage_le hm b secretLaw errorLaw m₁ D
  have hchain : Game.advantage
      (evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m₀))
      (evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m₁)) ≤
      (Game.advantage (evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m₀))
        (evalD (withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m₀)) +
        ModuleLWE.advantage secretLaw errorLaw (fun A b_vec => do
          let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
          D (shiftCt m₀ (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw))) +
      (Game.advantage (evalD (withKeyLaw hm ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m₁))
        (evalD (withUniformKeyLaw m m' Q ℓ (polyLaw secretLaw) (polyLaw errorLaw) m₁)) +
        ModuleLWE.advantage secretLaw errorLaw (fun A b_vec => do
          let raw ← ProbComp.uniform (RawExpandKey m m' Q ℓ)
          D (shiftCt m₁ (pairToCtEquiv (2 ^ m') Q (A, b_vec)), ExpandKey.ofRaw raw))) := by
    game_trans [evalD (uniformLaw m m' Q ℓ)] using [h0, h1]
  exact hchain.trans_eq (by ac_rfl)

/-! ### Asymptotic Indistinguishability, Approximate Sampling, and Circular Security -/

/-- Canonical word encoding of an `ExpandKey m m' Q ℓ`. -/
@[expose] def encodeExpandKey {m m' Q ℓ : ℕ} (ksks : ExpandKey m m' Q ℓ) : List Bool :=
  encList encBits (List.ofFn fun r : Fin m => encodeKSK (ksks.keys r))

/-- Canonical word encoding pairing a Module-LWE sample word with an encoded `ExpandKey`. -/
@[expose] def encodeExpandAndSample {m m' Q ℓ : ℕ} (ksks : ExpandKey m m' Q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd encBits encBits (sampleWord, encodeExpandKey ksks)

/-- Canonical word encoding of `(ct, ksks)`. -/
@[expose] def encodeExpandPair {m m' Q ℓ : ℕ} (ct : Ciphertext (2 ^ m') Q)
    (ksks : ExpandKey m m' Q ℓ) : List Bool :=
  encodeExpandAndSample ksks (encodeCiphertext ct)

/-- Real circular-security ensemble for coefficient expansion: a fresh rank-1 Module-LWE sample
`(A, A · z + e)` paired with the `m` Galois keys `{2^{m'} / 2^r + 1}` under `z`. -/
@[expose] noncomputable def circularRealEnsemble (m m' Q b ℓ : ℕ → ℕ)
    (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let z ← secret κ
  let ksks ← expandKSKLaw (hm κ) (ℓ κ) (b κ) (polyLaw (error κ)) (Negacyclic.ofCoeffs (z 0))
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- Decoupled circular-security hybrid ensemble: the same rank-1 Module-LWE sample `(A, A · z + e)`
paired with an independent uniform `ExpandKey`. -/
@[expose] noncomputable def circularIdealEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (κ : ℕ) : PMF (List Bool) := do
  let ksks ← uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)
  let z ← secret κ
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (2 ^ m' κ) → ZMod (Q κ)))
  let e ← error κ
  return encodeExpandAndSample ksks (ModuleLWE.encodeSample (A, ModuleLWE.sample A z e))

/-- Explicit circular-security assumption for oblivious RLWE coefficient expansion, stating
`ComputationallyIndistinguishable` between `circularRealEnsemble` and `circularIdealEnsemble`.
This assumption is novel to this library: it states that the `m` unscaled Galois automorphism
key-switching keys `{2^{m'} / 2^r + 1}` under secret `z`, jointly with a rank-1 Module-LWE sample
`(A, A · z + e)`, are indistinguishable from independent uniform expansion keys paired with the
same Module-LWE sample against uniform strict-PPT word distinguishers. Because the Module-LWE
sample remains real in both worlds, this assumption neither implies nor is proved from rank-1
`DecisionModuleLWEWith`, and unlike `Encryption.CircularSecure` (one-key bitwise self-encryption)
it captures Galois automorphism key-switching keys needed for coefficient expansion; it is
plausible for standard nondegenerate RLWE parameter families. -/
@[expose] def CircularSecure (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ))) : Prop :=
  ComputationallyIndistinguishable
    (circularRealEnsemble m m' Q b ℓ hm secret error)
    (circularIdealEnsemble m m' Q ℓ secret error)

/-- Encoded real distribution of `(ct_s, ksks)` encrypting `m_scaled κ`. -/
@[expose] noncomputable def realEnsemble (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ)
    [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ)) (κ : ℕ) : PMF (List Bool) :=
  (withKeyLaw (hm κ) (ℓ κ) (b κ) (polyLaw (secret κ)) (polyLaw (error κ))
    (m_scaled κ)).map fun x => encodeExpandPair x.1 x.2

/-- Encoded hybrid distribution `(ct_s, ksks_unif)` with a real query ciphertext and an independent
uniform `ExpandKey`. -/
@[expose] noncomputable def withUniformKeyEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ)) (κ : ℕ) : PMF (List Bool) :=
  (withUniformKeyLaw (m κ) (m' κ) (Q κ) (ℓ κ) (polyLaw (secret κ)) (polyLaw (error κ))
    (m_scaled κ)).map fun x => encodeExpandPair x.1 x.2

/-- Encoded uniform comparison ensemble `(ct_unif, ksks_unif)`. -/
@[expose] noncomputable def uniformEnsemble (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (κ : ℕ) : PMF (List Bool) :=
  (uniformLaw (m κ) (m' κ) (Q κ) (ℓ κ)).map fun x => encodeExpandPair x.1 x.2

private theorem uniformCiphertext_map_encodeCiphertext (d Q : ℕ) [NeZero Q] :
    ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map
        ModuleSIS.encodeMatrix).bind (fun aWord =>
        ((PMF.uniformOfFintype (Fin d → ZMod Q)).map
          (fun v => List.ofFn fun i : Fin d => (v i).val)).map fun bCoeffs =>
          encProd encBits (encList encNat) (aWord, bCoeffs)) =
      (uniformCiphertext d Q).map encodeCiphertext := by
  let ePair : (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) × (Fin d → ZMod Q)) ≃
      (Negacyclic (ZMod Q) d × Negacyclic (ZMod Q) d) :=
    (matPolyEquiv d Q).prodCongr Negacyclic.coeffsEquiv.symm
  rw [uniformCiphertext]
  simp only [pmf_norm]
  relabel_uniform ePair with p
  rcases p with ⟨A, v⟩
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · exact congrArg ModuleSIS.encodeMatrix ((matPolyEquiv d Q).symm_apply_apply A).symm
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < d := by simpa using hc
    have hidx : (⟨c, by simpa using hc'⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨c, hc'⟩) := by
      ext
      simp [finProdFinEquiv]
    simp only [List.getElem_ofFn, hidx, flattenPolyVec_apply]
    rfl

/-- Uniform PPT approximate sampler for the canonical word encoding of a uniform RLWE ciphertext
over `Negacyclic (ZMod Q) d`: draws the encoded `1 × 1` mask matrix via
`exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision` and `d` independent modular body residues,
achieving statistical distance at most `2 * d / 2 ^ prec` for any `0 < Q`. -/
theorem exists_isPPTOn_approxUniformCiphertext :
    ∃ sample : (ℕ × ℕ) × ℕ → ProbComp (List Bool),
      IsPPTOn (encProd (encProd encUnary encUnary) encNat) encBits sample ∧
      ∀ (d prec Q : ℕ) (hQ : 0 < Q),
        letI : NeZero Q := ⟨hQ.ne'⟩
        CloseTo
          ((uniformCiphertext d Q).map encodeCiphertext)
          (ProbComp.eval (sample ((d, prec), Q)))
          ((2 : ℝ≥0∞) * d / 2 ^ prec) := by
  obtain ⟨sampleMat, hmat_ppt, hmat_law⟩ := exists_isPPTOn_sampleEncodedModuleMatrixWithPrecision
  let bComp (a : (ℕ × ℕ) × ℕ) : ProbComp (List ℕ) :=
    OracleComp.replicate a.1.1 (ProbComp.sampleModNat (a.2.size + a.1.2) a.2)
  let sample : (ℕ × ℕ) × ℕ → ProbComp (List Bool) := fun a => do
    let aWord ← sampleMat (((1, 1), a.1.1), a.1.2, a.2)
    let bCoeffs ← bComp a
    return encProd encBits (encList encNat) (aWord, bCoeffs)
  have _ : IsPPTOn (encProd (encProd encUnary encUnary) encNat) encBits
      (fun a : (ℕ × ℕ) × ℕ => sampleMat (((1, 1), a.1.1), a.1.2, a.2)) :=
    hmat_ppt.preprocess (by polytime)
  have _ : IsPPTOn (encProd (encProd encUnary encUnary) encNat) (encList encNat) bComp :=
    (isPPTOn_sampleModNat (by fun_prop) (by fun_prop)).replicate (by polytime)
  refine ⟨sample, by realize_ppt [sample], fun d prec Q hQ => ?_⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  have ha_close : CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map ModuleSIS.encodeMatrix)
      (ProbComp.eval (sampleMat (((1, 1), d), prec, Q))) ((d : ℝ≥0∞) / 2 ^ prec) := by
    simpa only [Nat.cast_one, one_mul] using (hmat_law 1 1 d prec Q hQ).2
  have hb_eval : ProbComp.eval (bComp ((d, prec), Q)) =
      (PMF.pi fun _ : Fin d =>
        (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)).map
        (fun v => List.ofFn fun i : Fin d => (v i).val) := by
    simpa only [bComp, ProbComp.eval_replicateFin, ProbComp.eval_map] using
      ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (Q.size + prec) Q) d
  have hb_close : CloseTo
      ((PMF.uniformOfFintype (Fin d → ZMod Q)).map fun v => List.ofFn fun i : Fin d => (v i).val)
      (ProbComp.eval (bComp ((d, prec), Q)))
      ((d : ℝ≥0∞) / 2 ^ prec) := by
    have hprec := (closeTo_uniform_pi_sampleModNat_precision 1 1 d prec Q).map
      (fun M : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) =>
        List.ofFn fun i : Fin d => (M 0 0 i).val)
    let g : (Fin d → ZMod Q) → List ℕ := fun v => List.ofFn fun i => (v i).val
    let eVec : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) ≃ (Fin d → ZMod Q) :=
      (matPolyEquiv d Q).trans Negacyclic.coeffsEquiv
    have hL : (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q))).map
        (fun M => List.ofFn fun i : Fin d => (M 0 0 i).val) =
        (PMF.uniformOfFintype (Fin d → ZMod Q)).map g := by
      relabel_uniform eVec
    have hR : ((PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin d =>
          (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map
            (Nat.cast : ℕ → ZMod Q))).map
        (fun M : Matrix (Fin 1) (Fin 1) (Fin d → ZMod Q) =>
          List.ofFn fun i : Fin d => (M 0 0 i).val) =
        ProbComp.eval (bComp ((d, prec), Q)) := by
      change (PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 1 => _).map
        ((g ∘ fun r : Fin 1 → Fin d → ZMod Q => r 0) ∘
          fun M : Fin 1 → Fin 1 → Fin d → ZMod Q => M 0) = _
      rw [← PMF.map_comp, PMF.pi_map_eval, ← PMF.map_comp, PMF.pi_map_eval, hb_eval]
    simpa only [hL, hR, Nat.cast_one, one_mul] using hprec
  have hprod := ha_close.bind fun aWord _ => hb_close.map fun bCoeffs =>
    encProd encBits (encList encNat) (aWord, bCoeffs)
  have hR_ct : ProbComp.eval (sample ((d, prec), Q)) =
      (ProbComp.eval (sampleMat (((1, 1), d), prec, Q))).bind fun aWord =>
        (ProbComp.eval (bComp ((d, prec), Q))).map fun bCoeffs =>
          encProd encBits (encList encNat) (aWord, bCoeffs) := by
    simp only [sample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl
  rw [uniformCiphertext_map_encodeCiphertext d Q, ← hR_ct] at hprod
  refine hprod.mono ?_
  rw [show (2 : ℝ≥0∞) * d / 2 ^ prec = (d : ℝ≥0∞) / 2 ^ prec + (d : ℝ≥0∞) / 2 ^ prec by
    rw [← ENNReal.add_div, ← two_mul]]

/-- Uniform PPT approximate sampler for the canonical encoding of a uniform `ExpandKey` at
precision `(1 / 2) ^ κ`: replicates `exists_isPPTOn_approxUniformCiphertext` across the `m κ`
Galois levels and `ℓ κ` gadget digits. -/
theorem exists_isPPTOn_approxUniformExpandKey (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat) :
    ∃ sample : ℕ → ProbComp (List Bool),
      IsPPTOn encUnary encBits sample ∧
      ∀ κ : ℕ, CloseTo
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey)
        (ProbComp.eval (sample κ))
        ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
  obtain ⟨sampleCt, hct_ppt, hct_close⟩ := exists_isPPTOn_approxUniformCiphertext
  let prec (κ : ℕ) : ℕ := κ + 1 + m κ + ℓ κ + 2 ^ m' κ
  let sample (κ : ℕ) : ProbComp (List Bool) :=
    (fun raw => encList encBits (raw.map (encList encBits))) <$>
      OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ)
        (sampleCt ((2 ^ m' κ, prec κ), Q κ)))
  have hct_step : IsPPTOn encUnary encBits (fun κ => sampleCt ((2 ^ m' κ, prec κ), Q κ)) :=
    hct_ppt.preprocess (by polytime)
  have hrep_ppt : IsPPTOn encUnary (encList (encList encBits))
      (fun κ => OracleComp.replicate (m κ) (OracleComp.replicate (ℓ κ)
        (sampleCt ((2 ^ m' κ, prec κ), Q κ)))) :=
    (hct_step.replicate hℓ_pt).replicate hm_pt
  have hsample_ppt : IsPPTOn encUnary encBits sample :=
    hrep_ppt.map (by polytime)
  refine ⟨sample, hsample_ppt, fun κ => ?_⟩
  have hclose_iid := ((hct_close (2 ^ m' κ) (prec κ) (Q κ) (NeZero.pos _)).iid (ℓ κ)).iid (m κ)
  have hclose_enc := hclose_iid.map
    (fun f : Fin (m κ) → Fin (ℓ κ) → List Bool =>
      encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j)))
  have hL : (PMF.iid (PMF.iid ((uniformCiphertext (2 ^ m' κ) (Q κ)).map encodeCiphertext)
        (ℓ κ)) (m κ)).map
        (fun f => encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j))) =
      (uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey := by
    simp only [uniformCiphertext, uniformExpandKey, PMF.map_comp, PMF.iid_map,
      PMF.iid_uniformOfFintype]
    rfl
  have hR : (PMF.iid (PMF.iid (ProbComp.eval (sampleCt ((2 ^ m' κ, prec κ), Q κ))) (ℓ κ))
        (m κ)).map
        (fun f => encList encBits (List.ofFn fun r => encList encBits (List.ofFn fun j => f r j))) =
      ProbComp.eval (sample κ) := by
    dsimp only [sample]
    rw [ProbComp.eval_map, ProbComp.eval_replicate_iid, ProbComp.eval_replicate_iid, PMF.iid_map,
      PMF.map_comp, PMF.map_comp]
    congr 1 with f : 1
    simp only [Function.comp_def, List.map_ofFn]
  rw [hL, hR] at hclose_enc
  refine hclose_enc.mono ?_
  have hnat : m κ * (ℓ κ * (2 * 2 ^ m' κ)) ≤ 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by
    have hm_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := m κ)).le
    have hℓ_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := ℓ κ)).le
    have hd_le := (Nat.lt_pow_self (by norm_num : 1 < 2) (n := 2 ^ m' κ)).le
    calc m κ * (ℓ κ * (2 * 2 ^ m' κ)) = 2 ^ 1 * m κ * ℓ κ * 2 ^ m' κ := by ring
      _ ≤ 2 ^ 1 * 2 ^ m κ * 2 ^ ℓ κ * 2 ^ (2 ^ m' κ) := by gcongr
      _ = 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by rw [← pow_add, ← pow_add, ← pow_add]
  have hnum : (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞))) ≤
      2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) := by exact_mod_cast hnat
  calc (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞) / 2 ^ prec κ))
      = (m κ : ℝ≥0∞) * ((ℓ κ : ℝ≥0∞) * (2 * ((2 ^ m' κ : ℕ) : ℝ≥0∞))) / 2 ^ prec κ := by
        simp only [mul_div_assoc]
    _ ≤ 2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) / (2 ^ (1 + m κ + ℓ κ + 2 ^ m' κ) * 2 ^ κ) :=
        ENNReal.div_le_div hnum (le_of_eq (by dsimp only [prec]; rw [← pow_add]; ring_nf))
    _ = ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
        conv_lhs => arg 1; rw [← mul_one ((2 : ℝ≥0∞) ^ (1 + m κ + ℓ κ + 2 ^ m' κ))]
        rw [ENNReal.mul_div_mul_left _ _ (by positivity) (by finiteness)]
        simp [one_div, ENNReal.inv_pow]

/-- Step decoupling the expansion keys in `realEnsemble` to uniform under `CircularSecure`:
shifting the Module-LWE sample word by `coeffResidues (m_scaled κ)` in polynomial time maps
`circularRealEnsemble` to `realEnsemble` and `circularIdealEnsemble` to
`withUniformKeyEnsemble`. -/
theorem indistinguishable_withUniformKeyEnsemble_of_circularSecure
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hcirc : CircularSecure m m' Q b ℓ hm secret error) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm secret error m_scaled)
      (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled) := by
  let sw (p : ℕ × List Bool) : List Bool :=
    shiftWord (Q p.1) (coeffResidues (m_scaled p.1)) p.2
  have hsw : ComputableInPolyTime sw (encProd encUnary encBits) encBits :=
    @computableInPolyTime_shiftWord Q (fun κ => coeffResidues (m_scaled κ)) hQ_pt hms_pt
  let postShift (κ : ℕ) (word : List Bool) : List Bool :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
    encProd encBits encBits (sw (κ, pair.1), pair.2)
  have hpostShift : ComputableInPolyTime (fun p : ℕ × List Bool => postShift p.1 p.2)
      (encProd encUnary encBits) encBits := by
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          let pair := (Decoder.pair Decoder.bits Decoder.bits).decode p.2
          (sw (p.1, pair.1), pair.2))
        (encProd encUnary encBits) (encProd encBits encBits) := by polytime
    exact hpair.encoding_comp
  have hmap := hcirc.map (f := postShift) hpostShift
  have hL : (fun κ => (circularRealEnsemble m m' Q b ℓ hm secret error κ).map (postShift κ)) =
      realEnsemble m m' Q b ℓ hm secret error m_scaled := funext fun κ => by
    unfold circularRealEnsemble realEnsemble withKeyLaw
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun z => congrArg (PMF.bind _) (funext fun ksks => ?_))
    rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
    dsimp only [Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun A =>
      congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
    simp only [postShift, sw, encodeExpandAndSample, encodeExpandPair, Decoder.decode_enc,
      shiftWord_encodeSample]
    refine congrArg (encProd encBits encBits) (Prod.ext (congrArg ModuleLWE.encodeSample
      (congrArg (pairToCtEquiv _ _).symm ?_)) rfl)
    simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]
  have hR : (fun κ => (circularIdealEnsemble m m' Q ℓ secret error κ).map (postShift κ)) =
      withUniformKeyEnsemble m m' Q ℓ secret error m_scaled := funext fun κ => by
    unfold circularIdealEnsemble withUniformKeyEnsemble
    rw [withUniformKeyLaw_eq_moduleLWE_bind, ModuleLWE.sampleLaw]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ksks => congrArg (PMF.bind _) (funext fun z =>
      congrArg (PMF.bind _) (funext fun A => congrArg (PMF.bind _) (funext fun e =>
        congrArg PMF.pure ?_))))
    simp only [postShift, sw, encodeExpandPair, encodeExpandAndSample, Decoder.decode_enc,
      shiftWord_encodeSample]
    rfl
  rwa [hL, hR] at hmap

/-- Asymptotic indistinguishability of the decoupled-key hybrid `withUniformKeyEnsemble` from
`uniformEnsemble` under rank-1 `DecisionModuleLWEWith` alone (requiring no circular-security
assumption). -/
theorem withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith
    (m m' Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error) :
    ComputationallyIndistinguishable
      (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled)
      (uniformEnsemble m m' Q ℓ) := by
  have hsw := @computableInPolyTime_shiftWord Q (fun κ => coeffResidues (m_scaled κ))
    hQ_pt hms_pt
  obtain ⟨sampleKey, hsampleKey_ppt, hsampleKey_close⟩ :=
    exists_isPPTOn_approxUniformExpandKey m m' Q ℓ hm_pt hd'_pt hℓ_pt hQ_pt
  let procPair (κ : ℕ) (word : List Bool) : ProbComp (List Bool) :=
    (fun kskWord => encProd encBits encBits
      (shiftWord (Q κ) (coeffResidues (m_scaled κ)) word, kskWord)) <$> sampleKey κ
  have hprocPair_ppt : IsPPT encBits procPair := by
    have _ : ComputableInPolyTime
        (fun pair : (ℕ × List Bool) × List Bool =>
          shiftWord (Q pair.1.1) (coeffResidues (m_scaled pair.1.1)) pair.1.2)
        (encProd (encProd encUnary encBits) encBits) encBits :=
      hsw.comp (ComputableInPolyTime.fst _ _)
    exact (hsampleKey_ppt.preprocess (by polytime)).map_with (by polytime)
  have hproc_bind (κ : ℕ) (E : PMF (List Bool)) :
      (E.bind fun w => ProbComp.eval (procPair κ w)) =
        (ProbComp.eval (sampleKey κ)).bind fun kskWord =>
          E.map fun w => encProd encBits encBits
            (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
    simp only [procPair, ProbComp.eval_map, PMF.map]
    exact PMF.bind_comm _ _ _
  have hclose_mid (κ : ℕ) : CloseTo (withUniformKeyEnsemble m m' Q ℓ secret error m_scaled κ)
      ((ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error κ).bind
        fun w => ProbComp.eval (procPair κ w)) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
    rw [hproc_bind]
    have hL : withUniformKeyEnsemble m m' Q ℓ secret error m_scaled κ =
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey).bind fun kskWord =>
          (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q
            secret error κ).map fun w => encProd encBits encBits
              (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
      unfold withUniformKeyEnsemble ModuleLWE.realEnsemble
      rw [withUniformKeyLaw_eq_moduleLWE_bind, PMF.map_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun ksks => ?_)
      simp only [Function.comp_def, PMF.map_comp, encodeExpandPair, encodeExpandAndSample,
        shiftWord_encodeSample]
      rfl
    rw [hL]
    exact (hsampleKey_close κ).bind_left _
  have hclose_unif (κ : ℕ) : CloseTo
      ((ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).bind
        fun w => ProbComp.eval (procPair κ w))
      (uniformEnsemble m m' Q ℓ κ) ((1 / 2 : ℝ≥0) ^ κ : ℝ≥0∞) := by
    rw [hproc_bind]
    have hR : uniformEnsemble m m' Q ℓ κ =
        ((uniformExpandKey (m κ) (m' κ) (Q κ) (ℓ κ)).map encodeExpandKey).bind fun kskWord =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q κ).map
            fun w => encProd encBits encBits
              (shiftWord (Q κ) (coeffResidues (m_scaled κ)) w, kskWord) := by
      unfold uniformEnsemble uniformLaw ModuleLWE.uniformEnsemble
      rw [← uniform_map_shiftCt (m_scaled κ)]
      simp only [pmf_norm, encodeExpandPair, encodeExpandAndSample, shiftWord_encodeSample]
      pmf_swap
    rw [hR]
    exact (hsampleKey_close κ).symm.bind_left _
  exact (StatisticallyIndistinguishable.computationallyIndistinguishable
      ⟨fun κ => (1 / 2 : ℝ≥0) ^ κ, by negligible, hclose_mid⟩).trans
    (((DecisionModuleLWEWith.encoded hlwe).bind hprocPair_ppt).trans
      (StatisticallyIndistinguishable.computationallyIndistinguishable
        ⟨fun κ => (1 / 2 : ℝ≥0) ^ κ, by negligible, hclose_unif⟩))

/-- Step deriving asymptotic indistinguishability of `(ct_s, ksks)` from uniform under rank-1
`DecisionModuleLWEWith` and `CircularSecure` (for the `m` Galois keys `{2^{m'} / 2^r + 1}`). -/
theorem indistinguishable_of_circularSecure_moduleLWEWith
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q secret error)
    (hcirc : CircularSecure m m' Q b ℓ hm secret error) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm secret error m_scaled)
      (uniformEnsemble m m' Q ℓ) :=
  (indistinguishable_withUniformKeyEnsemble_of_circularSecure m m' Q b ℓ hm secret error m_scaled
    hQ_pt hms_pt hcirc).trans
    (withUniformKeyEnsemble_indistinguishable_of_moduleLWEWith m m' Q ℓ secret error m_scaled
      hm_pt hd'_pt hℓ_pt hQ_pt hms_pt hlwe)

/-- Step deriving asymptotic indistinguishability of `(ct_s, ksks)` from uniform under rank-1
`DecisionModuleLWE` (uniform secret and independent polynomial errors) and `CircularSecure`. -/
theorem indistinguishable_of_circularSecure_moduleLWE
    (m m' Q b ℓ : ℕ → ℕ) (hm : ∀ κ, m κ ≤ m' κ) [∀ κ, NeZero (Q κ)]
    (noise : (κ : ℕ) → PMF (Fin (2 ^ m' κ) → ZMod (Q κ)))
    (m_scaled : (κ : ℕ) → Negacyclic (ZMod (Q κ)) (2 ^ m' κ))
    (hm_pt : ComputableInPolyTime m encUnary encUnary)
    (hd'_pt : ComputableInPolyTime (fun κ => 2 ^ m' κ) encUnary encUnary)
    (hℓ_pt : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ_pt : ComputableInPolyTime Q encUnary encNat)
    (hms_pt : ComputableInPolyTime (fun κ => coeffResidues (m_scaled κ)) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) (fun κ => 2 ^ m' κ) Q noise)
    (hcirc : CircularSecure m m' Q b ℓ hm
      (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
      (fun κ => PMF.pi fun _ : Fin 1 => noise κ)) :
    ComputationallyIndistinguishable
      (realEnsemble m m' Q b ℓ hm
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m' κ) → ZMod (Q κ)))
        (fun κ => PMF.pi fun _ : Fin 1 => noise κ) m_scaled)
      (uniformEnsemble m m' Q ℓ) :=
  indistinguishable_of_circularSecure_moduleLWEWith m m' Q b ℓ hm _ _ m_scaled
    hm_pt hd'_pt hℓ_pt hQ_pt hms_pt
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe) hcirc

end Cslib.Crypto.RLWE.CoeffExpansion
