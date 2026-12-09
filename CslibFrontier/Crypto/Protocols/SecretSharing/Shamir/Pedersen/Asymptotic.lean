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
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Pedersen VSS: word-level asymptotic discrete-logarithm binding reduction

This module complements `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen` and
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Concrete` with a computable,
uniform strict probabilistic polynomial-time (`IsPPTOn`) reduction from word-level Pedersen VSS
binding to `PrimeOrderGroupFamily.DiscreteLog setup`.

## Wire model and reduction

A dealer in `bindingGame` receives public group parameters `d ← setup n` and a uniformly random
second base encoded as `F.encode d (α • F.generator d)`, and outputs a `WordEquivocation`
consisting of encoded commitments `[C_0, ..., C_t]` and two lists of `WordShare` entries
`(node, value, blinding)`. The equivocation is valid (`WordEquivocation.Valid`) when the commitment
words encode a vector `C : Fin (t + 1) → F.Carrier d`, both openings contain at least `t + 1`
shares at distinct evaluation points modulo `F.order d` satisfying the Pedersen verification
equation `value • g + blinding • h = Feldman.evalCommit C node`, and their Lagrange-reconstructed
secrets at `0` (`lagrangeReconstructNat`) disagree modulo `F.order d`. Nonzero evaluation points
are not required for extraction, because Lagrange interpolation at `0` recovers `C 0` even if `0`
is among the nodes.

Given any word-level equivocator `A`, the discrete-logarithm adversary `vssToDLWord F A` forwards
`(d, hWord)` to `A`, reconstructs the two constant-term openings `(s₁, r₁)` and `(s₂, r₂)` in
polynomial time using `PrimeOrderGroupFamily.lagrangeWeightNat`, and outputs the binary word of
`PrimeOrderGroupFamily.extractNat q r₂ s₁ r₁ s₂`. Because every valid equivocation yields two
distinct openings of `C 0 = F.pedersenCommit d h sᵢ rᵢ`, `extractNat_eq_of_pedersenCommit_eq`
extracts `α` with zero loss.

Every valid typed `Pedersen.Equivocation` from `Shamir.Pedersen.Concrete` encodes to a valid
`WordEquivocation` via `encodeEquivocation` (`encodeEquivocation_valid`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encWordShare`: labeled binary share record
  `(node, value, blinding)` and its `enc_structure` encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordEquivocation`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encWordEquivocation`: word-level dealer
  equivocation record and its `enc_structure` encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.lagrangeReconstructNat`: constant-term
  Lagrange reconstruction modulo `q` on natural numbers via `lagrangeWeightNat`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.WordEquivocation.Valid`: validity predicate
  for word-level Pedersen VSS equivocations.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encodeEquivocation`: wire encoding of a
  typed `Pedersen.Equivocation`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.bindingGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.vssToDLWord`: the asymptotic word-level
  binding game and the explicit discrete-logarithm reduction.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.lagrangeReconstructNat_cast`: `ZMod q`
  characterization of `lagrangeReconstructNat`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.encodeEquivocation_valid`: valid typed
  `Pedersen.Equivocation` values encode to valid `WordEquivocation` values.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.isPPTOn_vssToDLWord`: explicit uniform
  strict-PPT certificate for `vssToDLWord F A`.
* `succProbability_bindingGame_le_discreteLogGame`: tight per-parameter binding reduction to
  `PrimeOrderGroupFamily.discreteLogGame`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen.negligible_bindingGame_of_discreteLog`:
  asymptotic computational binding under `PrimeOrderGroupFamily.DiscreteLog`.

## References

This word-level asymptotic binding game (`bindingGame`, drawing `α` uniformly via
`PMF.uniformOfFintype (ZMod (F.order d))` over an arbitrary `setup`, rather than fair-coin
`sampleExp` as in `PedersenCommitment.ProbComp`) and strict-PPT reduction are an **original**
asymptotic formulation extending `Shamir.Pedersen.Concrete` (relates to #5684), not a registered
formalization of a cited theorem from [Pedersen1991], Sections 4–6.

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 10.5
  (Attack Game 10.4 / Definition 10.6, p. 409; Section 10.5.2, pp. 413–414) for `DiscreteLog`, and
  Section 10.6.1, Fact 10.3 (pp. 414–415) for Pedersen commitment extraction.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1 (via `extractNat_eq_of_pedersenCommit_eq`);
  Sections 4–6 are cited only as historical context for threshold VSS.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-! ### Wire records and encodings -/

/-- A labeled Pedersen VSS share on the wire: evaluation node, secret share, and blinding share,
represented as natural numbers (read modulo the group order `F.order d`). -/
structure WordShare where
  /-- The party's evaluation point modulo the group order. -/
  node : ℕ
  /-- The share of the secret polynomial. -/
  value : ℕ
  /-- The share of the blinding polynomial. -/
  blinding : ℕ
  deriving DecidableEq

/-- Multi-tape encoding of `WordShare` in field order `(node, value, blinding)`, with all three
natural numbers encoded in binary (`encNat`); `enc_structure` frames `node` and `value` and leaves
the trailing `blinding` field unframed. -/
enc_structure encWordShare : WordShare where
  node : encNat, value : encNat, blinding : encNat

/-- A word-level Pedersen VSS equivocation: encoded commitments `[C_0, ..., C_t]` together with two
coalitions' lists of labeled `WordShare` entries. -/
structure WordEquivocation where
  /-- Encoded group commitments `C_0, ..., C_t`. -/
  commitments : List (List Bool)
  /-- First coalition's labeled shares. -/
  first : List WordShare
  /-- Second coalition's labeled shares. -/
  second : List WordShare
  deriving DecidableEq

/-- Multi-tape encoding of `WordEquivocation` in field order `(commitments, first, second)`, using
`encList encBits` for `commitments` and `encList encWordShare` (binary `encNat` fields) for `first`
and `second`; `enc_structure` frames `commitments` and `first` and leaves the trailing `second`
field unframed. -/
enc_structure encWordEquivocation : WordEquivocation where
  commitments : (encList encBits),
  first : (encList encWordShare),
  second : (encList encWordShare)

/-! ### Constant-term Lagrange reconstruction on natural numbers -/

/-- Lagrange reconstruction of a polynomial's constant term (`x = 0`) modulo `q` from a list of
`(node, value)` pairs, computed directly on natural numbers via `lagrangeWeightNat`. -/
@[expose] def lagrangeReconstructNat (q : ℕ) (pts : List (ℕ × ℕ)) : ℕ :=
  let nodes := pts.map Prod.fst
  pts.foldl (fun acc p =>
    (acc + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q) 0

private theorem foldl_lagrangeReconstruct_cast {q : ℕ} [Fact q.Prime]
    (nodes : List ℕ) (pts : List (ℕ × ℕ)) (acc : ℕ) :
    ((pts.foldl (fun a p =>
        (a + PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 * (p.2 % q)) % q)
        acc : ℕ) : ZMod q) =
      acc + (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  induction pts generalizing acc with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_mod]
    ring

/-- Modulo a prime `q`, `lagrangeReconstructNat` equals the Lagrange linear combination at `0`. -/
theorem lagrangeReconstructNat_cast {q : ℕ} [Fact q.Prime] (pts : List (ℕ × ℕ)) :
    (lagrangeReconstructNat q pts : ZMod q) =
      (pts.map fun p =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q (pts.map Prod.fst) p.1 0 : ZMod q) *
          (p.2 : ZMod q)).sum := by
  rw [lagrangeReconstructNat, foldl_lagrangeReconstruct_cast, Nat.cast_zero, zero_add]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeReconstructNat (F : PrimeOrderGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {pts : α → List (ℕ × ℕ)}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hpts : ComputableInPolyTime pts input (encList (encProd encNat encNat))) :
    ComputableInPolyTime
      (fun a => lagrangeReconstructNat (F.order (d a)) (pts a)) input encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have hnodes : ComputableInPolyTime (fun a => (pts a).map Prod.fst) input (encList encNat) := by
    realize_ppt
  unfold lagrangeReconstructNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat)) (encB := encNat)
    (encP := encProd F.encDesc (encList encNat))
    (par := fun a => (d a, (pts a).map Prod.fst)) (list := pts) (init := fun _ => 0)
    (step := fun p acc entry =>
      (acc + PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.1) p.2 entry.1 0 *
        (entry.2 % F.order p.1)) % F.order p.1)
    (hd.prod hnodes) hpts (.const 0) ?_
    (growth := fun a => (encNat (F.order (d a))).length)
    hq.polyBounded_length ?_
  · have _ := F.computableInPolyTime_order
    realize_ppt
  · intro a state entry _
    have hlt := Nat.mod_lt
      (state + PrimeOrderGroupFamily.lagrangeWeightNat (F.order (d a))
        ((pts a).map Prod.fst) entry.1 0 * (entry.2 % F.order (d a)))
      (F.prime_order (d a)).pos
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

private theorem list_map_finset_sum {α ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (l : List α) (f : α → ι → M) :
    (l.map fun a => ∑ j : ι, f a j).sum = ∑ j : ι, (l.map fun a => f a j).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, Finset.sum_add_distrib]

private theorem lagrangeReconstructNat_coeff_basis {q : ℕ} [Fact q.Prime] {t : ℕ}
    {M : Type*} [AddCommGroup M] [Module (ZMod q) M]
    (shares : List WordShare) (hlen : t + 1 ≤ shares.length)
    (hnodup : (shares.map fun s => (s.node : ZMod q)).Nodup)
    (j : Fin (t + 1)) (c : M) :
    (shares.map fun s =>
      ((PrimeOrderGroupFamily.lagrangeWeightNat q (shares.map WordShare.node) s.node 0 : ZMod q) *
        (s.node : ZMod q) ^ (j : ℕ)) • c).sum =
      if j = 0 then c else 0 := by
  let nodes := shares.map WordShare.node
  have hmap :
      (shares.map fun s =>
        ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes s.node 0 : ZMod q) *
          (s.node : ZMod q) ^ (j : ℕ)) • c) =
      (nodes.map fun x =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes x 0 : ZMod q) *
          (x : ZMod q) ^ (j : ℕ)).map (· • c) := by
    simp [nodes, List.map_map, Function.comp_def]
  rw [hmap, ← List.sum_smul]
  have hnodes_nodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
    simpa [nodes, List.map_map, Function.comp_def] using hnodup
  have hdeg : ((_root_.Polynomial.X : _root_.Polynomial (ZMod q)) ^ (j : ℕ)).degree <
      nodes.length := by
    rw [_root_.Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le j.isLt (by simpa [nodes] using hlen))
  have heval := PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval
    hnodes_nodup hdeg 0
  simp only [_root_.Polynomial.eval_pow, _root_.Polynomial.eval_X, Nat.cast_zero] at heval
  rw [← heval]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, zero_pow (Fin.val_ne_of_ne hj)]

private theorem lagrangeReconstructNat_pedersen_eq_commit_zero (F : PrimeOrderGroupFamily)
    (d : F.Desc) (t : ℕ) (h : F.Carrier d) (C : Fin (t + 1) → F.Carrier d)
    (shares : List WordShare) (hlen : t + 1 ≤ shares.length)
    (hnodup : (shares.map fun s => (s.node : ZMod (F.order d))).Nodup)
    (hver : ∀ s ∈ shares,
      (s.value : ZMod (F.order d)) • F.generator d +
        (s.blinding : ZMod (F.order d)) • h =
          Feldman.evalCommit C (s.node : ZMod (F.order d))) :
    (lagrangeReconstructNat (F.order d) (shares.map fun s => (s.node, s.value)) :
        ZMod (F.order d)) • F.generator d +
      (lagrangeReconstructNat (F.order d) (shares.map fun s => (s.node, s.blinding)) :
        ZMod (F.order d)) • h = C 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let nodes := shares.map WordShare.node
  have hnodes_v : (shares.map fun s => (s.node, s.value)).map Prod.fst = nodes := by
    simp [nodes, List.map_map, Function.comp_def]
  have hnodes_b : (shares.map fun s => (s.node, s.blinding)).map Prod.fst = nodes := by
    simp [nodes, List.map_map, Function.comp_def]
  rw [lagrangeReconstructNat_cast, lagrangeReconstructNat_cast, hnodes_v, hnodes_b,
    List.sum_smul, List.sum_smul, List.map_map, List.map_map, List.map_map, List.map_map,
    ← List.sum_map_add]
  have hstep :
      (shares.map fun s =>
        ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes s.node 0 : ZMod q) *
            (s.value : ZMod q)) • F.generator d +
          ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes s.node 0 : ZMod q) *
            (s.blinding : ZMod q)) • h).sum =
      (shares.map fun s =>
        ∑ j : Fin (t + 1),
          ((PrimeOrderGroupFamily.lagrangeWeightNat q nodes s.node 0 : ZMod q) *
            (s.node : ZMod q) ^ (j : ℕ)) • C j).sum := by
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [mul_smul, mul_smul, ← smul_add, hver s hs, Feldman.evalCommit, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
  simp only [Function.comp_apply]
  rw [hstep, list_map_finset_sum]
  simp only [nodes, q]
  rw [Finset.sum_congr rfl fun j _ => lagrangeReconstructNat_coeff_basis shares hlen hnodup j (C j)]
  simp

/-! ### Validity and bridge to typed `Pedersen.Equivocation` -/

/-- A word-level opening verifies against `C` at threshold `t`: it has at least `t + 1` shares at
distinct evaluation points modulo `F.order d`, each satisfying the Pedersen verification equation.
Zero evaluation points are permitted because Lagrange reconstruction at `0` still holds. -/
@[expose] def wordOpeningVerifies (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (h : F.Carrier d) (C : Fin (t + 1) → F.Carrier d) (shares : List WordShare) : Prop :=
  t + 1 ≤ shares.length ∧
    (shares.map fun s => (s.node : ZMod (F.order d))).Nodup ∧
    ∀ s ∈ shares,
      (s.value : ZMod (F.order d)) • F.generator d +
        (s.blinding : ZMod (F.order d)) • h =
          Feldman.evalCommit C (s.node : ZMod (F.order d))

/-- Propositional validity of a word-level threshold-`t` Pedersen VSS equivocation at `(d, h)`:
the commitment words encode `C : Fin (t + 1) → F.Carrier d`, both openings satisfy
`wordOpeningVerifies`, and their Lagrange-reconstructed secrets at `0` differ modulo `F.order d`. -/
@[expose] def WordEquivocation.Valid (F : PrimeOrderGroupFamily) (d : F.Desc) (t : ℕ)
    (h : F.Carrier d) (e : WordEquivocation) : Prop :=
  (∃ C : Fin (t + 1) → F.Carrier d,
    e.commitments = List.ofFn (fun j => F.encode d (C j)) ∧
    wordOpeningVerifies F d t h C e.first ∧
    wordOpeningVerifies F d t h C e.second) ∧
  (lagrangeReconstructNat (F.order d) (e.first.map fun s => (s.node, s.value)) :
      ZMod (F.order d)) ≠
    (lagrangeReconstructNat (F.order d) (e.second.map fun s => (s.node, s.value)) :
      ZMod (F.order d))

/-- Encode a typed `Pedersen.Equivocation` under `params` as a `WordEquivocation`. -/
@[expose] noncomputable def encodeEquivocation (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party)
    (e : Equivocation (ZMod (F.order d)) (F.Carrier d) Party params.threshold) :
    WordEquivocation where
  commitments := List.ofFn fun j => F.encode d (e.commitments j)
  first := e.first.parties.toList.map fun i =>
    { node := (params.point i).val
      value := (e.first.value i).val
      blinding := (e.first.blinding i).val }
  second := e.second.parties.toList.map fun i =>
    { node := (params.point i).val
      value := (e.second.value i).val
      blinding := (e.second.blinding i).val }

private noncomputable def encodeOpening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) (o : Opening (ZMod (F.order d)) Party) :
    List WordShare :=
  o.parties.toList.map fun i =>
    { node := (params.point i).val
      value := (o.value i).val
      blinding := (o.blinding i).val }

private theorem lagrangeBasis_nodes_eq_finset {q : ℕ} [Fact q.Prime] [NeZero q]
    {Party : Type*} [Fintype Party] (params : Params (ZMod q) Party)
    (S : Finset Party) (i : S) :
    (PrimeOrderGroupFamily.lagrangeWeightNat q
      (S.toList.map fun j => (params.point j).val) (params.point i.val).val 0 : ZMod q) =
      (@Lagrange.basis _ _ _ (Classical.decEq S) Finset.univ
        (fun j : S => params.point j.val) i).eval 0 := by
  let nodes := S.toList.map fun j => (params.point j).val
  have hnodes_nodup : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup := by
    have hmap : nodes.map (Nat.cast : ℕ → ZMod q) = S.toList.map params.point := by
      simp [nodes, List.map_map, Function.comp_def]
    rw [hmap]
    exact (Finset.nodup_toList S).map params.point_injective
  have hi_mem : (params.point i.val).val ∈ nodes :=
    List.mem_map.mpr ⟨i.val, Finset.mem_toList.mpr i.property, rfl⟩
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodes_nodup hi_mem 0]
  simp only [Nat.cast_zero, Lagrange.eval_basis, @Lagrange.eval_basis _ _ _ (Classical.decEq S)]
  let f : S → ℕ := fun j => (params.point j.val).val
  have hfinj : Function.Injective f := fun j₁ j₂ h => Subtype.ext (params.point_injective
    (by simpa [f, ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod q) h))
  have htoFinset : nodes.toFinset = (Finset.univ : Finset S).image f := by ext x; simp [nodes, f]
  classical
  rw [htoFinset, ← Finset.image_erase hfinj, Finset.prod_image (fun _ _ _ _ h => hfinj h)]
  exact Finset.prod_congr (by ext; simp) fun j _ => by simp [f]

private theorem lagrangeReconstructNat_encodeOpening_eq_secret (F : PrimeOrderGroupFamily)
    (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) (o : Opening (ZMod (F.order d)) Party) :
    (lagrangeReconstructNat (F.order d)
      ((encodeOpening F d params o).map fun s => (s.node, s.value)) : ZMod (F.order d)) =
        o.secret params := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  let nodes := o.parties.toList.map fun j => (params.point j).val
  have hfst : ((encodeOpening F d params o).map fun s => (s.node, s.value)).map Prod.fst =
      nodes := by
    simp [encodeOpening, nodes, List.map_map, Function.comp_def]
  rw [lagrangeReconstructNat_cast, hfst, encodeOpening, List.map_map, List.map_map]
  simp only [Function.comp_def, ZMod.natCast_zmod_val]
  have hsum :
      (o.parties.toList.map fun j =>
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes (params.point j).val 0 : ZMod q) *
          o.value j).sum =
      ∑ j : o.parties,
        (PrimeOrderGroupFamily.lagrangeWeightNat q nodes (params.point j.val).val 0 : ZMod q) *
          o.value j.val := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact (Finset.sum_attach o.parties _).symm
  rw [hsum, Opening.secret, Shamir.reconstruct, Shamir.Polynomial.reconstruct,
    _root_.Polynomial.constantCoeff_apply, _root_.Polynomial.coeff_zero_eq_eval_zero,
    @Lagrange.interpolate_apply _ _ _ (Classical.decEq o.parties)]
  change _ = (_root_.Polynomial.evalRingHom (0 : ZMod q)) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (_root_.Polynomial.C (o.value i.val) *
    @Lagrange.basis _ _ _ (Classical.decEq o.parties) Finset.univ
      (fun j : o.parties => params.point j.val) i).eval 0
  rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, mul_comm,
    lagrangeBasis_nodes_eq_finset params o.parties i]

private theorem wordOpeningVerifies_encodeOpening (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party] (params : Params (ZMod (F.order d)) Party)
    {h : F.Carrier d} {C : Fin (params.threshold + 1) → F.Carrier d}
    {o : Opening (ZMod (F.order d)) Party}
    (ho : o.Verifies params (F.generator d) h C) :
    wordOpeningVerifies F d params.threshold h C (encodeOpening F d params o) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [encodeOpening, Finset.length_toList, Shamir.authorized] using ho.1
  · simp only [encodeOpening, List.map_map, Function.comp_def, ZMod.natCast_zmod_val]
    exact (Finset.nodup_toList o.parties).map params.point_injective
  · intro s hs
    rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩
    simpa [verifyShare, ZMod.natCast_zmod_val] using ho.2 i (Finset.mem_toList.mp hi)

/-- Every valid typed `Pedersen.Equivocation` encodes to a valid `WordEquivocation`. -/
theorem encodeEquivocation_valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    {Party : Type*} [Fintype Party]
    (params : Params (ZMod (F.order d)) Party) {h : F.Carrier d}
    {e : Equivocation (ZMod (F.order d)) (F.Carrier d) Party params.threshold}
    (he : e.Valid params (F.generator d) h) :
    (encodeEquivocation F d params e).Valid F d params.threshold h :=
  ⟨⟨e.commitments, rfl,
      wordOpeningVerifies_encodeOpening F d params he.1,
      wordOpeningVerifies_encodeOpening F d params he.2.1⟩, by
    change (lagrangeReconstructNat (F.order d)
        ((encodeOpening F d params e.first).map fun s => (s.node, s.value)) : ZMod (F.order d)) ≠
      (lagrangeReconstructNat (F.order d)
        ((encodeOpening F d params e.second).map fun s => (s.node, s.value)) : ZMod (F.order d))
    rw [lagrangeReconstructNat_encodeOpening_eq_secret,
      lagrangeReconstructNat_encodeOpening_eq_secret]
    exact he.2.2⟩

/-! ### Asymptotic word-level binding game and strict-PPT reduction -/

/-- Word-level family Pedersen VSS binding game: draw group parameters `d ← setup n` and a uniform
exponent `α ← ZMod (F.order d)`, give the adversary `(d, F.encode d (α • F.generator d))`, and
accept when it outputs a valid threshold-`threshold d` `WordEquivocation`. -/
@[expose] noncomputable def bindingGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation) (n : ℕ) : Game :=
  open scoped Classical in do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let h := α • F.generator d
  let e ← ProbComp.eval (A n (d, F.encode d h))
  return decide (e.Valid F d (threshold d) h)

/-- Computable word-level discrete-logarithm adversary built from a word-level Pedersen VSS
equivocator `A`: forward `(d, hWord)` directly to `A`, reconstruct both coalitions' constant-term
secret and blinding values via `lagrangeReconstructNat`, and output the binary word of
`extractNat (F.order d) r₂ s₁ r₁ s₂`. -/
@[expose] def vssToDLWord (F : PrimeOrderGroupFamily)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let e ← A n input
  let q := F.order input.1
  let s₁ := lagrangeReconstructNat q (e.first.map fun s => (s.node, s.value))
  let r₁ := lagrangeReconstructNat q (e.first.map fun s => (s.node, s.blinding))
  let s₂ := lagrangeReconstructNat q (e.second.map fun s => (s.node, s.value))
  let r₂ := lagrangeReconstructNat q (e.second.map fun s => (s.node, s.blinding))
  return (PrimeOrderGroupFamily.extractNat q r₂ s₁ r₁ s₂).bits

/-- `vssToDLWord F A` is uniform strict PPT whenever the word-level Pedersen VSS equivocator `A`
is uniform strict PPT. -/
theorem isPPTOn_vssToDLWord (F : PrimeOrderGroupFamily)
    {A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation}
    (hA : IsPPTOn F.encDiscreteLogInput encWordEquivocation (fun input => A input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits (fun input => vssToDLWord F A input.1 input.2) := by
  dsimp only [vssToDLWord]
  unfold PrimeOrderGroupFamily.encDiscreteLogInput at hA ⊢
  realize_ppt

/-- Tight per-parameter binding reduction for Pedersen VSS: at every security parameter `n`, the
success probability of `A` in `bindingGame` is at most the discrete-logarithm success probability
of `vssToDLWord F A`. -/
theorem succProbability_bindingGame_le_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation) (n : ℕ) :
    Game.succProbability (bindingGame F setup threshold A n) ≤
      Game.succProbability (F.discreteLogGame setup (vssToDLWord F A) n) := by
  refine Game.succProbability_mono ?_
  unfold bindingGame PrimeOrderGroupFamily.discreteLogGame vssToDLWord
  refine PMF.bind_apply_mono_on_support (setup n) true fun d _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ true fun e _ => ?_
  classical
  by_cases he : e.Valid F d (threshold d) (α • F.generator d)
  · obtain ⟨⟨C, -, ⟨hlen₁, hnodup₁, hver₁⟩, ⟨hlen₂, hnodup₂, hver₂⟩⟩, hne⟩ := he
    have hc₁ := lagrangeReconstructNat_pedersen_eq_commit_zero F d (threshold d)
      (α • F.generator d) C e.first hlen₁ hnodup₁ hver₁
    have hc₂ := lagrangeReconstructNat_pedersen_eq_commit_zero F d (threshold d)
      (α • F.generator d) C e.second hlen₂ hnodup₂ hver₂
    have hped :
        F.pedersenCommit d (α • F.generator d)
          (lagrangeReconstructNat (F.order d) (e.first.map fun s => (s.node, s.value)))
          (lagrangeReconstructNat (F.order d) (e.first.map fun s => (s.node, s.blinding))) =
        F.pedersenCommit d (α • F.generator d)
          (lagrangeReconstructNat (F.order d) (e.second.map fun s => (s.node, s.value)))
          (lagrangeReconstructNat (F.order d) (e.second.map fun s => (s.node, s.blinding))) := by
      simpa only [PrimeOrderGroupFamily.pedersenCommit] using hc₁.trans hc₂.symm
    have hextract := F.extractNat_eq_of_pedersenCommit_eq d α
      (fun hpair => hne (congrArg Prod.fst hpair)) hped
    simp only [ofBits_bits, hextract, decide_true, PMF.pure_apply_self]
    exact PMF.coe_le_one _ _
  · simp [he]

/-- Original word-level asymptotic computational binding formulation for Pedersen VSS extending
`Shamir.Pedersen.Concrete` (relates to #5684; not a registered formalization of a cited theorem
from [Pedersen1991], Sections 4–6): under `PrimeOrderGroupFamily.DiscreteLog` ([BonehShoup2023],
Section 10.5), every uniform strict-PPT word-level equivocator `A` succeeds in `bindingGame`
(which draws `α` uniformly via `PMF.uniformOfFintype (ZMod (F.order d))` over an arbitrary `setup`)
with negligible probability. -/
theorem negligible_bindingGame_of_discreteLog (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setup)
    (threshold : F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool → ProbComp WordEquivocation)
    (hA : IsPPTOn F.encDiscreteLogInput encWordEquivocation (fun input => A input.1 input.2)) :
    Negligible fun n => Game.succProbability (bindingGame F setup threshold A n) := by
  have hdl := hDL (vssToDLWord F A) (isPPTOn_vssToDLWord F hA)
  negligible using succProbability_bindingGame_le_discreteLogGame F setup threshold A

end Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen
