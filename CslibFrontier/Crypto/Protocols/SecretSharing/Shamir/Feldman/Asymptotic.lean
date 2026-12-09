/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Feldman VSS: uniform strict-PPT view simulator and asymptotic DL reduction

This module complements the algebraic completeness and polynomial-soundness core in
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman` with an **original** word-level,
uniform strict probabilistic polynomial-time (`IsPPTOn`) view simulator and asymptotic computational
secrecy (one-wayness) reduction to `PrimeOrderGroupFamily.DiscreteLog setup` (relates to #5684).
It expresses Feldman's discrete-logarithm argument that a Feldman dealing reveals nothing about the
secret beyond `s • g` using normalized vanishing polynomials modulo `q` (whereas
`Shamir.Feldman` covers the algebraic core and [BonehShoup2023], Lemma 22.1 / Corollary 22.2,
pp. 928–929 treat interpolation in the exponent).

## Simulation strategy

For a coalition with nodes `xs` (`|xs| ≤ t`, all nonzero modulo the group order `q`) let
`L(X) = ∏_{x ∈ xs} (X - x)` (computed via `PrimeOrderGroupFamily.polyMulLinear`) and
`L̂ = L(0)⁻¹ · L`, so `L̂(0) = 1`, `L̂(x) = 0` on `xs`, and `deg L̂ ≤ t`. For a uniform blinding
polynomial `K` with `K(0) = 0`, the polynomial `f = s · L̂ + K` is a uniformly random degree-`≤ t`
sharing polynomial of `s` (a translation of the tail coefficients), its coefficient commitments are
`C_0 = s • g` and `C_j = ℓ̂_j • (s • g) + k_j • g`, and the coalition's shares are `f(x) = K(x)`
(evaluated via `Polynomial.evalCoeffListMod`). Hence the whole view is computable from `s • g` and
`K` alone. A strict PPT machine samples `K` with `n + t + q.size` fair bits per coefficient
(`ProbComp.sampleModNat`), which costs total-variation distance at most `2⁻ⁿ`.

## Main definitions

- `WordShare`, `encWordShare`, `WordView`, `encWordView`, `encAdvInput`: labeled word-level share
  and view records and their encodings (reusing `PrimeOrderGroupFamily.encDiscreteLogInput` for
  simulator inputs).
- `realWordView`, `realWordViewDist`: the real word-level Feldman view of a coalition.
- `simViewWord`: the uniform strict-PPT view simulator.
- `secretRecoveryGame`, `recoveryToDLWord`: the asymptotic secret-recovery game and the
  discrete-logarithm adversary built from a secret-recovery adversary.

## Main results

- `realWordView_eq_commit_share`: bridge from typed `Feldman.commit` and `Shamir.share` to
  `realWordView`.
- `isPPTOn_simViewWord`, `closeTo_realWordViewDist_simViewWord`: the simulator is uniformly
  strict PPT and `2⁻ⁿ`-close to the real view, given only `(n, d, s • g)`.
- `isPPTOn_recoveryToDLWord`, `succProbability_secretRecoveryGame_le`,
  `negligible_secretRecoveryGame_of_discreteLog`: under `PrimeOrderGroupFamily.DiscreteLog setup`,
  every uniform strict-PPT adversary recovers the secret with negligible probability.

## Scope and modeling boundaries

- Threshold and coalition are polynomial-time functions of the public group parameters; the
  coalition nodes must be nonzero modulo `q` (otherwise a share is the secret itself) and number
  at most the threshold. Distinctness of nodes is not needed for the reduction.
- Secrecy is stated as secret recovery (one-wayness) for a uniformly random secret, which is the
  security notion Feldman's discrete-logarithm argument delivers; Feldman VSS is not semantically
  secure, since `s • g` is public.

## References

This module provides an **original** word-level asymptotic formulation extending `Shamir.Feldman`
(using normalized vanishing polynomials and `PrimeOrderGroupFamily.DiscreteLog`), not a registered
formalization of a cited theorem from Feldman (1987).

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.4 / Definitions 10.6 and 10.9) for
  `PrimeOrderGroupFamily.DiscreteLog` (Lemma 22.1 / Corollary 22.2, pp. 928–929 cover interpolation
  in the exponent as background to `Shamir.Feldman`).
* Historical context: P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret
  Sharing*, 28th Annual Symposium on Foundations of Computer Science (SFCS 1987), IEEE,
  pp. 427–438, doi:10.1109/sfcs.1987.4.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Vanishing polynomial modulo `q` via `PrimeOrderGroupFamily.polyMulLinear` -/

/-- Coefficients (constant coefficient first, reduced modulo `q`) of the vanishing polynomial
`∏_{x ∈ xs} (X - x)` of the node list `xs`, built using `PrimeOrderGroupFamily.polyMulLinear`. -/
private def vanishingCoeffsNat (q : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.map fun x => q - x % q).foldl (fun acc c => PrimeOrderGroupFamily.polyMulLinear q c acc)
    [1 % q]

private theorem eval_vanishingCoeffsNat {q : ℕ} [NeZero q] (xs : List ℕ) (α : ZMod q) :
    Polynomial.evalCoeffList α ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q)) =
      (xs.map fun x : ℕ => α - (x : ZMod q)).prod := by
  rw [vanishingCoeffsNat, PrimeOrderGroupFamily.evalCoeffList_foldl_polyMulLinear]
  simp [List.map_map, Function.comp_def, ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg,
    ZMod.natCast_mod]

private theorem eval_zero_vanishing_ne_zero {q : ℕ} [Fact q.Prime] {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) :
    (xs.map fun x : ℕ => (0 : ZMod q) - (x : ZMod q)).prod ≠ 0 := by
  refine List.prod_ne_zero ?_
  simp only [List.mem_map, not_exists, not_and, zero_sub, neg_eq_zero]
  exact fun x hx h => hxs x hx h

/-! ### Word-level Feldman views and the view simulator -/

section WordViews

/-- A labeled Feldman VSS share on the wire: evaluation node and secret share, represented as
natural numbers (read modulo the group order `F.order d`). -/
structure WordShare where
  /-- The party's evaluation point modulo the group order. -/
  node : ℕ
  /-- The share of the secret polynomial. -/
  value : ℕ
  deriving DecidableEq

/-- Multi-tape encoding of `WordShare` in field order `(node, value)`, with both natural numbers
encoded in binary (`encNat`); `enc_structure` frames `node` and leaves the trailing `value` field
unframed. -/
enc_structure encWordShare : WordShare where
  node : encNat, value : encNat

/-- A word-level Feldman view: the encoded commitment vector `[C_0, …, C_t]` together with the
coalition's labeled `WordShare` entries. -/
structure WordView where
  /-- Encoded group commitments `C_0, …, C_t`. -/
  commitments : List (List Bool)
  /-- Coalition's labeled shares. -/
  shares : List WordShare
  deriving DecidableEq

/-- Multi-tape encoding of `WordView` in field order `(commitments, shares)`, using
`encList encBits` for `commitments` and `encList encWordShare` (binary `encNat` fields) for
`shares`; `enc_structure` frames `commitments` and leaves the trailing `shares` field unframed. -/
enc_structure encWordView : WordView where
  commitments : (encList encBits),
  shares : (encList encWordShare)

/-- Encoding of a secret-recovery adversary's input `(n, (d, view))` in field order
`(n, d, view)`, with the security parameter `n` encoded in **unary** (`encUnary`, matching
`PrimeOrderGroupFamily.encDiscreteLogInput`), `d` via `F.encDesc`, and `view` via `encWordView`;
nested `encProd` frames `n` and `d` and leaves the trailing `view` unframed. -/
abbrev encAdvInput (F : PrimeOrderGroupFamily) : ℕ × F.Desc × WordView ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encWordView)

/-- Coefficients `ℓ̂_0, …, ℓ̂_t` (reduced modulo `q`) of the normalized vanishing polynomial
`L̂(X) = L(0)⁻¹ · ∏_{x ∈ xs} (X - x)`, zero-padded or truncated to length `t + 1`. The inverse of
`L(0)` is computed by `PrimeOrderGroupFamily.extractNat`. -/
private def normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) : List ℕ :=
  ((vanishingCoeffsNat q xs ++ List.replicate (t + 1) 0).take (t + 1)).map fun a =>
    PrimeOrderGroupFamily.extractNat q ((vanishingCoeffsNat q xs).headD 0) a 0 0

variable (F : PrimeOrderGroupFamily)

/-- The real word-level Feldman view of the coalition with nodes `xs` for secret `s` and tail
coefficients `r`: commitments `C_j = c_j • g` to the coefficients `c = (s, r_0, …, r_{t-1})` and
shares `f(x) = ∑_j c_j x^j` (as canonical residues). -/
@[expose] def realWordView (d : F.Desc) (t : ℕ) (xs : List ℕ) (s : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) : WordView where
  commitments := List.ofFn fun j : Fin (t + 1) =>
    F.encode d ((Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j • F.generator d)
  shares := xs.map fun x =>
    { node := x
      value := (∑ j : Fin (t + 1),
        (Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ)).val }

/-- The real word-level Feldman view distribution under uniform tail coefficients. -/
@[expose] noncomputable def realWordViewDist (d : F.Desc) (t : ℕ) (xs : List ℕ)
    (s : ZMod (F.order d)) : PMF WordView :=
  (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map (realWordView F d t xs s)

/-- Deterministic part of the simulator: from the encoded secret commitment `Sw` and blinding
residues `ks = (k_1, …, k_t)`, output `C_0 = Sw`, `C_j = ℓ̂_j • Sw + k_j • g`, and the shares
`K(x)` of `K(X) = ∑_j k_j X^j`. -/
private def simWordViewOf (d : F.Desc) (t : ℕ) (xs : List ℕ) (Sw : List Bool) (ks : List ℕ) :
    WordView where
  commitments := Sw :: ((normVanishingCoeffsNat (F.order d) t xs).tail.zip ks).map fun p =>
    F.add (d, F.smul (d, p.1, Sw), F.smul (d, p.2, F.encode d (F.generator d)))
  shares := xs.map fun x =>
    { node := x, value := Polynomial.evalCoeffListMod (F.order d) x (0 :: ks) }

/-- The uniform strict-PPT Feldman view simulator: on `(n, d, Sw)` sample `t` residues
with `n + t + q.size` fair bits each and run `simWordViewOf`. -/
noncomputable def simViewWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ) (n : ℕ)
    (d : F.Desc) (Sw : List Bool) : ProbComp WordView :=
  simWordViewOf F d (threshold d) (coalition d) Sw <$>
    OracleComp.replicate (threshold d)
      (ProbComp.sampleModNat (n + threshold d + (F.order d).size) (F.order d))

/-- Word-level asymptotic Feldman secret-recovery game: draw `d ← setup n` and a uniform secret
`s`, give the adversary `(n, d)` and the real view of the coalition `coalition d` under threshold
`threshold d`, and accept iff its output, read as a binary number modulo `q`, is `s`. -/
@[expose] noncomputable def secretRecoveryGame (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (A : ℕ → F.Desc × WordView → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let s ← PMF.uniformOfFintype (ZMod (F.order d))
  let view ← realWordViewDist F d (threshold d) (coalition d) s
  let out ← ProbComp.eval (A n (d, view))
  return decide ((ofBits out : ZMod (F.order d)) = s)

/-- Discrete-logarithm adversary from a Feldman secret-recovery adversary: simulate the view from
the challenge `S = α • g` and forward `A`'s answer unchanged. -/
@[expose] noncomputable def recoveryToDLWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let view ← simViewWord F threshold coalition n input.1 input.2
  A n (input.1, view)

end WordViews

/-! ### Exactness of the simulator under ideal uniform residues -/

section ViewSemantics

private theorem length_normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) :
    (normVanishingCoeffsNat q t xs).length = t + 1 := by
  simp only [normVanishingCoeffsNat, List.length_map, List.length_take, List.length_append,
    List.length_replicate]
  omega

private theorem getD_map_take_append_replicate (f : ℕ → ℕ) (hf : f 0 = 0) (ℓ : List ℕ)
    {t j : ℕ} (hj : j < t + 1) :
    (((ℓ ++ List.replicate (t + 1) 0).take (t + 1)).map f).getD j 0 = f (ℓ.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj, ↓reduceIte]
  by_cases hjl : j < ℓ.length
  · simp [List.getElem?_append_left hjl, List.getElem?_eq_getElem hjl]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := ℓ) (by omega)]
    simp [show j - ℓ.length < t + 1 by omega, hf]

private theorem vanishingCoeffsNat_headD_cast {q : ℕ} [NeZero q] (xs : List ℕ) :
    (((vanishingCoeffsNat q xs).headD 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => (0 : ZMod q) - (x : ZMod q)).prod := by
  have h := Polynomial.evalCoeffList_headD_add_tail (0 : ZMod q)
    ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q))
  rw [eval_vanishingCoeffsNat, zero_mul, add_zero] at h
  rw [h]
  cases vanishingCoeffsNat q xs <;> simp

/-- Modulo a prime `q`, for nonzero nodes, the normalized coefficient `ℓ̂_j` scales the `j`-th
coefficient of `vanishingCoeffsNat q xs` by `L(0)⁻¹`. -/
private theorem normVanishingCoeffsNat_getD_cast {q : ℕ} [Fact q.Prime] {t : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) {j : ℕ} (hj : j < t + 1) :
    (((normVanishingCoeffsNat q t xs).getD j 0 : ℕ) : ZMod q) =
      ((xs.map fun x : ℕ => (0 : ZMod q) - (x : ZMod q)).prod)⁻¹ *
        (((vanishingCoeffsNat q xs).getD j 0 : ℕ) : ZMod q) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set ℓ := vanishingCoeffsNat q xs with hℓ
  have hhead : ((ℓ.headD 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => (0 : ZMod q) - (x : ZMod q)).prod :=
    vanishingCoeffsNat_headD_cast xs
  have hc : ((ℓ.headD 0 : ℕ) : ZMod q) ≠ ((0 : ℕ) : ZMod q) := by
    rw [hhead, Nat.cast_zero]
    exact eval_zero_vanishing_ne_zero hxs
  have hf0 : PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) 0 0 0 = 0 := by
    simp [PrimeOrderGroupFamily.extractNat]
  rw [normVanishingCoeffsNat, ← hℓ,
    getD_map_take_append_replicate (fun a => PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) a 0 0)
      hf0 ℓ hj,
    PrimeOrderGroupFamily.extractNat_cast hc, hhead, Nat.cast_zero, sub_zero, sub_zero]

/-- Horner evaluation of an explicit coefficient vector. -/
private theorem evalCoeffList_ofFn {R : Type*} [CommSemiring R] (z : R) :
    ∀ {m : ℕ} (f : Fin m → R),
      Polynomial.evalCoeffList z (List.ofFn f) = ∑ i, f i * z ^ (i : ℕ)
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, Polynomial.evalCoeffList_cons, evalCoeffList_ofFn, Fin.sum_univ_succ,
      Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem normVanishingCoeffsNat_eval_zero_of_mem {q : ℕ} [Fact q.Prime] {t : ℕ}
    {xs : List ℕ} (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) {x : ℕ}
    (hx : x ∈ xs) :
    ∑ j : Fin (t + 1),
      (((normVanishingCoeffsNat q t xs).getD (j : ℕ) 0 : ℕ) : ZMod q) *
        (x : ZMod q) ^ (j : ℕ) = 0 := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set L := Polynomial.ofCoeffList ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q))
  have hℓlen : (vanishingCoeffsNat q xs).length ≤ xs.length + 1 := by
    have h := PrimeOrderGroupFamily.length_foldl_polyMulLinear_le q
      (xs.map fun y => q - y % q) [1 % q]
    simp only [List.length_singleton, List.length_map] at h
    simpa only [vanishingCoeffsNat, Nat.add_comm] using h
  have hdeg : L.natDegree < t + 1 := by
    have h := Polynomial.natDegree_ofCoeffList_le
      ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q))
    rw [List.length_map] at h
    exact lt_of_le_of_lt h (by omega)
  have hcoeff : ∀ j : ℕ, (((vanishingCoeffsNat q xs).getD j 0 : ℕ) : ZMod q) = L.coeff j := by
    intro j
    rw [Polynomial.coeff_ofCoeffList]
    simpa [Nat.cast_zero] using
      (List.getD_map (l := vanishingCoeffsNat q xs) (n := j) (d := 0)
        (Nat.cast : ℕ → ZMod q)).symm
  have heval0 : L.eval (x : ZMod q) = 0 := by
    rw [Polynomial.eval_ofCoeffList, eval_vanishingCoeffsNat]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨x, hx, sub_self _⟩)
  calc ∑ j : Fin (t + 1),
        (((normVanishingCoeffsNat q t xs).getD (j : ℕ) 0 : ℕ) : ZMod q) *
          (x : ZMod q) ^ (j : ℕ)
      = ((xs.map fun y : ℕ => (0 : ZMod q) - (y : ZMod q)).prod)⁻¹ *
          ∑ j : Fin (t + 1), L.coeff j * (x : ZMod q) ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [normVanishingCoeffsNat_getD_cast hxs j.isLt, hcoeff, mul_assoc]
    _ = ((xs.map fun y : ℕ => (0 : ZMod q) - (y : ZMod q)).prod)⁻¹ * L.eval (x : ZMod q) := by
        rw [Polynomial.eval_eq_sum_range' hdeg (x : ZMod q),
          ← Fin.sum_univ_eq_sum_range (fun j => L.coeff j * (x : ZMod q) ^ j)]
    _ = 0 := by rw [heval0, mul_zero]

variable (F : PrimeOrderGroupFamily)

/-- Pointwise simulation identity: shifting the tail coefficients by `s • ℓ̂_tail`, the real
view for secret `s` coincides with the simulator's output computed only from `s • g`. -/
private theorem realWordView_shift_eq_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) (k : Fin t → ZMod (F.order d)) :
    realWordView F d t xs s (fun i => s *
        (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) :
          ZMod (F.order d)) + k i) =
      simWordViewOf F d t xs (F.encode d (s • F.generator d)) (List.ofFn fun i => (k i).val) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  set N := normVanishingCoeffsNat (F.order d) t xs with hN
  have hℓ0 : ((N.getD 0 0 : ℕ) : ZMod (F.order d)) = 1 := by
    have h0 : (vanishingCoeffsNat (F.order d) xs).getD 0 0 =
        (vanishingCoeffsNat (F.order d) xs).headD 0 := by
      cases vanishingCoeffsNat (F.order d) xs <;> rfl
    rw [normVanishingCoeffsNat_getD_cast hxs (by omega), h0, vanishingCoeffsNat_headD_cast,
      inv_mul_cancel₀ (eval_zero_vanishing_ne_zero hxs)]
  have hcoef : ∀ j : Fin (t + 1),
      (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j =
        s * ((N.getD (j : ℕ) 0 : ℕ) : ZMod (F.order d)) +
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j := fun j =>
    Fin.cases (by simp only [Fin.cons_zero, Fin.val_zero, hℓ0, mul_one, add_zero])
      (fun i => by simp only [Fin.cons_succ, Fin.val_succ]) j
  have hNlen : N.length = t + 1 := length_normVanishingCoeffsNat (F.order d) t xs
  simp only [realWordView, simWordViewOf, WordView.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [List.ofFn_succ, Fin.cons_zero]
    congr 1
    apply List.ext_getElem
    · simp [length_normVanishingCoeffsNat]
    · intro i h₁ _
      have hi : i < t := by simpa using h₁
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, List.getElem_tail,
        Fin.cons_succ, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val]
      congr 1
      rw [List.getD_eq_getElem (l := N) (d := 0) (n := i + 1) (by omega), smul_smul,
        ← add_smul, mul_comm]
  · refine List.map_congr_left fun x hx => ?_
    congr 1
    have hK : ((Polynomial.evalCoeffListMod (F.order d) x
          (0 :: List.ofFn fun i => (k i).val) : ℕ) : ZMod (F.order d)) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      rw [Polynomial.natCast_evalCoeffListMod, Polynomial.eval_ofCoeffList]
      have hmap : (0 :: List.ofFn fun i => (k i).val).map (Nat.cast : ℕ → ZMod (F.order d)) =
          List.ofFn (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) := by
        rw [List.ofFn_succ]
        simp [List.map_ofFn, Function.comp_def]
      rw [hmap, evalCoeffList_ofFn]
    have hreal : ∑ j : Fin (t + 1),
        (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      simp_rw [hcoef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hN,
        normVanishingCoeffsNat_eval_zero_of_mem hlen hxs hx, mul_zero, zero_add]
    rw [hreal, ← hK, ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus _ _)]

/-- **Exact simulation under ideal uniform residues.** For a coalition of at most `t` nonzero
nodes, the real view distribution for secret `s` is the image of uniform `k` under the
deterministic simulator fed only `s • g`. -/
private theorem realWordViewDist_eq_map_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) :
    realWordViewDist F d t xs s =
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map fun k =>
        simWordViewOf F d t xs (F.encode d (s • F.generator d))
          (List.ofFn fun i => (k i).val) := by
  let τ : (Fin t → ZMod (F.order d)) ≃ (Fin t → ZMod (F.order d)) :=
    Equiv.addLeft fun i => s *
      (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d))
  calc realWordViewDist F d t xs s
      = ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map τ).map
          (realWordView F d t xs s) := by
        rw [realWordViewDist, PMF.uniformOfFintype_map_equiv τ]
    _ = _ := by
        rw [PMF.map_comp]
        congr 1
        funext k
        exact realWordView_shift_eq_simWordViewOf F d hlen hxs s k

/-- **Faithfulness of the word-level view.** For Shamir parameters over `ZMod q` and any listing
`l` of coalition members, the real word-level view is exactly the encoding of the typed Feldman
view: the commitments `commit params g s r` and the Shamir shares of the listed parties. -/
theorem realWordView_eq_commit_share (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (l : List Party)
    (s : ZMod (F.order d)) (r : Shamir.Randomness params) :
    realWordView F d params.threshold (l.map fun i => (params.point i).val) s r =
      { commitments := List.ofFn fun j => F.encode d (commit params (F.generator d) r s j)
        shares := l.map fun i =>
          { node := (params.point i).val, value := (Shamir.share params r s i).val } } := by
  simp only [realWordView, WordView.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [List.ofFn_inj]
    funext j
    cases j using Fin.cases <;> simp [commit]
  · rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ZMod.natCast_zmod_val, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Shamir.share,
      Shamir.Polynomial.sharingPolynomial, Shamir.Polynomial.tailPolynomial,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_C, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_X]
    congr 3
    let q := (_root_.Polynomial.degreeLTEquiv (ZMod (F.order d)) params.threshold).symm r
    by_cases h0 : q.val = 0
    · have hr : ∀ k, r k = 0 := fun k => by
        have hc := congrFun ((_root_.Polynomial.degreeLTEquiv (ZMod (F.order d))
          params.threshold).apply_symm_apply r) k
        change q.val.coeff k.val = r k at hc
        rw [h0, _root_.Polynomial.coeff_zero] at hc
        exact hc.symm
      simp [q, h0, hr]
    · have hnd : q.val.natDegree < params.threshold :=
        (_root_.Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (_root_.Polynomial.mem_degreeLT.mp q.property)
      rw [show (_root_.Polynomial.degreeLTEquiv _ _).symm r = q from rfl,
        _root_.Polynomial.eval_eq_sum_range' hnd, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : q.val.coeff k.val = r k :=
        congrFun ((_root_.Polynomial.degreeLTEquiv (ZMod (F.order d))
          params.threshold).apply_symm_apply r) k
      rw [hc, pow_succ]
      ring

end ViewSemantics

/-! ### Uniform strict-PPT certificates -/

section Efficiency

variable (F : PrimeOrderGroupFamily)

@[local fun_prop]
private theorem computableInPolyTime_normVanishingCoeffsNat {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {t : α → ℕ} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d input F.encDesc) (ht : ComputableInPolyTime t input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => normVanishingCoeffsNat (F.order (d a)) (t a) (xs a))
      input (encList encNat) := by
  have _ := F.computableInPolyTime_order
  have hℓ : ComputableInPolyTime (fun a => vanishingCoeffsNat (F.order (d a)) (xs a))
      input (encList encNat) :=
    PrimeOrderGroupFamily.computableInPolyTime_foldl_polyMulLinear
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [normVanishingCoeffsNat]

/-- Uniform strict-PPT Feldman view simulator: for polynomial-time threshold and coalition maps,
`simViewWord` is uniformly strict PPT on inputs `(n, d, S)`. -/
theorem isPPTOn_simViewWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat)) :
    IsPPTOn F.encDiscreteLogInput encWordView
      (fun inp => simViewWord F threshold coalition inp.1 inp.2.1 inp.2.2) := by
  have _ := F.computableInPolyTime_order
  unfold PrimeOrderGroupFamily.encDiscreteLogInput simViewWord
  have hsample :
      IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encList encNat)
        (fun inp => OracleComp.replicate (threshold inp.2.1)
          (ProbComp.sampleModNat (inp.1 + threshold inp.2.1 + (F.order inp.2.1).size)
            (F.order inp.2.1))) :=
    (isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)).replicate (by realize_ppt)
  refine hsample.map_with ?_
  realize_ppt [simWordViewOf]

/-- The discrete-logarithm adversary `recoveryToDLWord` is uniformly strict PPT whenever the
secret-recovery adversary is. -/
theorem isPPTOn_recoveryToDLWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun inp => recoveryToDLWord F threshold coalition A inp.1 inp.2) := by
  have hsim := isPPTOn_simViewWord F hthreshold hcoalition
  unfold PrimeOrderGroupFamily.encDiscreteLogInput at hsim ⊢
  unfold encAdvInput at hA
  realize_ppt [recoveryToDLWord]

end Efficiency

/-! ### Statistical closeness of the simulator and the asymptotic DL reduction -/

section Reduction

open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

private theorem natCast_mul_div_two_pow_le (n t q : ℕ) :
    (t : ℝ≥0∞) * (q : ℝ≥0∞) / 2 ^ (n + t + q.size) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hq : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
  have ht : (t : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hX : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ 0 := by positivity
  have hXt : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ ⊤ := by finiteness
  calc (t : ℝ≥0∞) * q / 2 ^ (n + t + q.size)
      ≤ (2 ^ t * 2 ^ q.size) / 2 ^ (n + t + q.size) := by gcongr
    _ = 1 * (2 ^ t * 2 ^ q.size) / (2 ^ n * (2 ^ t * 2 ^ q.size)) := by
        rw [one_mul, pow_add, pow_add, mul_assoc]
    _ = 1 / 2 ^ n := ENNReal.mul_div_mul_right _ _ hX hXt
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [one_div, ENNReal.inv_pow]

/-- Word-level statistical simulation of Feldman views (this module's asymptotic formulation of
Feldman's discrete-logarithm secrecy argument): for a coalition of at most `t` nonzero nodes and
every secret `s`, the uniform strict-PPT simulator fed only `(n, d, s • g)` outputs a view within
total-variation distance `2⁻ⁿ` of the real Feldman view. -/
theorem closeTo_realWordViewDist_simViewWord (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (n : ℕ) (d : F.Desc)
    (hlen : (coalition d).length ≤ threshold d)
    (hxs : ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) (s : ZMod (F.order d)) :
    CloseTo (realWordViewDist F d (threshold d) (coalition d) s)
      (ProbComp.eval (simViewWord F threshold coalition n d (F.encode d (s • F.generator d))))
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [realWordViewDist_eq_map_simWordViewOf F d hlen hxs s, simViewWord, ProbComp.eval_map]
  have h := ProbComp.closeTo_replicate_sampleModIndex (threshold d)
    (n + threshold d + (F.order d).size) (F.order d)
  rw [ProbComp.sampleModIndex_eq_sampleModNat _ (F.prime_order d).pos] at h
  simpa only [PMF.map_comp, Function.comp_def] using
    (h.mono (natCast_mul_div_two_pow_le n (threshold d) (F.order d))).map
      (simWordViewOf F d (threshold d) (coalition d) (F.encode d (s • F.generator d)))

/-- Per-parameter word-level secret-recovery reduction (this module's asymptotic formulation of
Feldman's discrete-logarithm secrecy argument): at every security parameter `n`, the probability
that `A` recovers the secret from the real view is at most the discrete-logarithm success
probability of `recoveryToDLWord` plus `2⁻ⁿ`. -/
theorem succProbability_secretRecoveryGame_le (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) :
    Game.succProbability (secretRecoveryGame F setup threshold coalition A n) ≤
      Game.succProbability (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n) +
        (2 : ℝ≥0)⁻¹ ^ n := by
  have hclose : CloseTo (secretRecoveryGame F setup threshold coalition A n)
      (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n)
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
    unfold secretRecoveryGame PrimeOrderGroupFamily.discreteLogGame recoveryToDLWord
    peel_binds
    have key := (closeTo_realWordViewDist_simViewWord F threshold coalition n d (hvalid d d_mem).1
      (hvalid d d_mem).2 s).bind_left fun view =>
        (ProbComp.eval (A n (d, view))).bind fun out =>
          PMF.pure (decide ((ofBits out : ZMod (F.order d)) = s))
    simp only [ProbComp.eval_bind]
    convert key using 1
    exact PMF.bind_bind _ _ _
  have h := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal]
  simpa [ENNReal.inv_pow] using h

/-- Original word-level asymptotic computational secrecy (secret recovery / one-wayness)
formulation for Feldman VSS extending `Shamir.Feldman` under `PrimeOrderGroupFamily.DiscreteLog`
([BonehShoup2023], Section 10.5): for polynomial-time threshold and coalition maps whose coalitions
have at most `threshold d` nonzero nodes modulo `q`, every uniform strict-PPT adversary recovers a
uniformly random dealer secret from the real Feldman view with negligible probability. -/
theorem negligible_secretRecoveryGame_of_discreteLog (setup : ℕ → PMF F.Desc)
    (hDL : F.DiscreteLog setup) {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    Negligible fun n => Game.succProbability (secretRecoveryGame F setup threshold coalition A n) :=
  by
  have hdl := hDL _ (isPPTOn_recoveryToDLWord F hthreshold hcoalition hA)
  negligible using fun n =>
    succProbability_secretRecoveryGame_le F setup threshold coalition A n (hvalid n)

end Reduction

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman
