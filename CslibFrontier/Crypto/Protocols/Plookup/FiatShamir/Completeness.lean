/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KZG.Scheme
public import CslibFrontier.Crypto.Protocols.Plookup.AGM
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.RealizePPT

/-!
# Non-Interactive Plookup over KZG: Proof Format, Verifier, and ROM Completeness

Defines the public Fiat–Shamir query and proof encodings (`PlookupFSQuery`, `PlookupFSProof`),
inverse-DFT table interpolation (`plookupTableCoeffsWord`), word-level and oracle-level
verifiers (`plookupFSVerifyWord`, `plookupFSVerify`), and honest non-interactive prover
(`plookupFSHonestProve`), proving zero-error completeness outside grand-product poles and ROM
completeness error at most `(2 * d + 3) / q`.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.PlookupFSQuery`: domain-separated Fiat–Shamir oracle queries.
* `Cslib.Crypto.Protocols.Plookup.PlookupFSProof`: public non-interactive Plookup proof words.
* `Cslib.Crypto.Protocols.Plookup.plookupFSChallengeQueries`: canonical four challenge keys.
* `Cslib.Crypto.Protocols.Plookup.plookupTableCoeffsWord`: DFT subgroup table interpolant words.
* `Cslib.Crypto.Protocols.Plookup.plookupOpeningsToWords`: pack evaluations and openings.
* `Cslib.Crypto.Protocols.Plookup.plookupFSVerifyWord`, `plookupFSVerify`: non-interactive check.
* `Cslib.Crypto.Protocols.Plookup.plookupFSHonestProveOfMerged`, `plookupFSHonestProve`,
  `plookupFSHonestProveWithRO`: honest Fiat–Shamir provers in the ROM.
* `Cslib.Crypto.Protocols.Plookup.plookupFSCompleteGame`: lazy-ROM completeness game.

## Main results

* `Cslib.Crypto.Protocols.Plookup.ofNatCoeffList_plookupTableCoeffsWord`: DFT correctness.
* `Cslib.Crypto.Protocols.Plookup.computableInPolyTime_plookupTableCoeffsWord`: poly-time DFT.
* `Cslib.Crypto.Protocols.Plookup.plookupFSVerifyWord_of_plookupFSVerify`: word-verifier bridge.
* `Cslib.Crypto.Protocols.Plookup.plookupFS_complete_of_nonPole`: zero-error deterministic
  completeness outside grand-product poles.
* `Cslib.Crypto.Protocols.Plookup.plookupFS_complete_rom`: ROM completeness error
  `≤ (2 * d + 3) / q`.

## References

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM
open Cslib.Crypto Protocols.KZG
open scoped BigOperators ENNReal NNReal

/-- Domain-separated Fiat–Shamir random-oracle queries for non-interactive Plookup over KZG.
Each query hashes only the encoded public input and prover commitment words, never AGM
coefficient vectors. -/
public inductive PlookupFSQuery where
  /-- Round-1 challenge `β` bound to public parameters and `(commF, commH₁, commH₂)`. -/
  | beta (pubBytes commF commH₁ commH₂ : List Bool)
  /-- Round-1 challenge `γ` bound to public parameters and `(commF, commH₁, commH₂)`. -/
  | gamma (pubBytes commF commH₁ commH₂ : List Bool)
  /-- Round-2 challenge `v` bound additionally to grand-product commitment `commZ`. -/
  | v (pubBytes commF commH₁ commH₂ commZ : List Bool)
  /-- Round-3 evaluation point `ζ` bound additionally to quotient commitment `commQ`. -/
  | zeta (pubBytes commF commH₁ commH₂ commZ commQ : List Bool)
  deriving DecidableEq

/-- Bit-string encoding, total decoder, and sum equivalence for `PlookupFSQuery`. -/
dec_inductive encPlookupFSQuery plookupFSQueryDecoder plookupFSQueryEquiv : PlookupFSQuery where
  | beta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | gamma : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | v : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits
  | zeta : Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits, Decoder.bits

public section

section ProofsAndQueries

/-- Public non-interactive Plookup proof words: five commitments `(commF, commH₁, commH₂, commZ,
commQ)` together with the ten single-point KZG opening pairs `(value, proof)`. -/
@[ext] structure PlookupFSProof where
  /-- Commitment word `[f(τ)]₀`. -/
  commF : List Bool
  /-- Commitment word `[h₁(τ)]₀`. -/
  commH₁ : List Bool
  /-- Commitment word `[h₂(τ)]₀`. -/
  commH₂ : List Bool
  /-- Commitment word `[Z(τ)]₀`. -/
  commZ : List Bool
  /-- Commitment word `[Q(τ)]₀`. -/
  commQ : List Bool
  /-- Ten encoded KZG openings at `ζ` and `ω * ζ`. -/
  opens : PlookupOpenWords

/-- Framed encoding and total decoder for `PlookupFSProof`. -/
enc_structure encPlookupFSProof : PlookupFSProof where
  commF : encBits,
  commH₁ : encBits,
  commH₂ : encBits,
  commZ : encBits,
  commQ : encBits,
  opens : encPlookupOpenWords

/-- Project a public proof onto `PlookupCommitments (List Bool)` using precomputed `commT`. -/
@[expose] def PlookupFSProof.toCommitments (commT : List Bool) (prf : PlookupFSProof) :
    PlookupCommitments (List Bool) where
  commF := prf.commF
  commT := commT
  commH₁ := prf.commH₁
  commH₂ := prf.commH₂
  commZ := prf.commZ
  commQ := prf.commQ

/-- Four canonical random-oracle query keys for public input bytes `pubBytes` and proof `prf`. -/
@[expose] def plookupFSChallengeQueries (pubBytes : List Bool) (prf : PlookupFSProof) :
    PlookupFSQuery × PlookupFSQuery × PlookupFSQuery × PlookupFSQuery :=
  (.beta pubBytes prf.commF prf.commH₁ prf.commH₂,
   .gamma pubBytes prf.commF prf.commH₁ prf.commH₂,
   .v pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ,
   .zeta pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ prf.commQ)

end ProofsAndQueries

section TableDFT

private theorem natCast_add_two_ne_zero {q d : ℕ} [Fact (Nat.Prime q)] {ω : ZMod q}
    (hω : IsPrimitiveRoot ω (d + 2)) : ((d + 2 : ℕ) : ZMod q) ≠ 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  let u : (ZMod q)ˣ := Units.mk0 ω hω0
  have hpowu : ∀ k, u ^ k = 1 ↔ ω ^ k = 1 := fun k => by
    simp [Units.ext_iff, u]
  have hu : orderOf u = d + 2 := by
    rw [orderOf_eq_iff (by omega)]
    exact ⟨(hpowu (d + 2)).mpr hω.pow_eq_one, fun m hm0 hm h =>
      hω.pow_ne_one_of_pos_of_lt hm.ne' hm0 ((hpowu m).mp h)⟩
  have hdvd : d + 2 ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : Nat.Prime q)]
    rw [← hu, ← hcard]
    exact orderOf_dvd_card
  have hle : d + 2 ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : Nat.Prime q).one_lt) hdvd
  intro h0
  have hqle : q ≤ d + 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (d + 2) q).mp h0)
  omega

/-- Inverse-DFT coefficient list (length `d + 2`) of the Lagrange interpolant of `table` over
the multiplicative subgroup generated by primitive `(d + 2)`-th root of unity `ω` modulo `q`. -/
def plookupTableCoeffsWord (q d ω : ℕ) (table : List ℕ) : List ℕ :=
  let n := d + 2
  let invN := PrimeOrderGroupFamily.invModNat q n
  (List.range n).map fun j =>
    let expStep := if j = 0 then 0 else n - j
    let ωInvJ := powMod q ω expStep
    (invN * PrimeOrderGroupFamily.dotProductNat q table
      (PrimeOrderGroupFamily.powVecWord q n ωInvJ)) % q

theorem plookupTableCoeffsWord_length (q d ω : ℕ) (table : List ℕ) :
    (plookupTableCoeffsWord q d ω table).length = d + 2 := by
  simp [plookupTableCoeffsWord]

private theorem eval_ofNatCoeffList (q : ℕ) (coeffs : List ℕ) (x : ZMod q) :
    (ofNatCoeffList q coeffs).eval x =
      ∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : ZMod q) * x ^ j := by
  induction coeffs generalizing x with
  | nil => simp [ofNatCoeffList]
  | cons c cs ih =>
    simp only [ofNatCoeffList, List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X]
    rw [show (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod q))).eval x =
        (ofNatCoeffList q cs).eval x from rfl, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ', mul_assoc, mul_comm, add_comm]

private theorem geom_sum_root_eq_zero {F : Type*} [Field F] {r : F} {n : ℕ}
    (hr : r ^ n = 1) (hne : r ≠ 1) : ∑ j ∈ Finset.range n, r ^ j = 0 := by
  have hmul : (∑ j ∈ Finset.range n, r ^ j) * (r - 1) = r ^ n - 1 := geom_sum_mul r n
  rw [hr, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private theorem dotProductNat_powVecWord_cast {q n a : ℕ} [Fact (Nat.Prime q)] {t : Fin n → ZMod q}
    {table : List ℕ} (hlen : table.length = n)
    (ht : ∀ k : Fin n, (table.getD k.val 0 : ZMod q) = t k) :
    (PrimeOrderGroupFamily.dotProductNat q table (PrimeOrderGroupFamily.powVecWord q n a) :
        ZMod q) = ∑ k : Fin n, t k * (a : ZMod q) ^ k.val := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rw [PrimeOrderGroupFamily.dotProductNat_cast, PrimeOrderGroupFamily.powVecWord_ofFn]
  have htab : table = List.ofFn fun k : Fin n => table.getD k.val 0 :=
    List.ext_getElem (by simp [hlen]) fun i hi _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hzip : ((List.ofFn fun k : Fin n => table.getD k.val 0).zip
      (List.ofFn fun i : Fin n => ((a : ZMod q) ^ (i : ℕ)).val)) =
      List.ofFn fun k : Fin n => (table.getD k.val 0, ((a : ZMod q) ^ (k : ℕ)).val) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  conv_lhs => rw [htab]
  rw [hzip, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← ht k]
    simp

private theorem pow_dft_swap {F : Type*} [CommMonoid F] {ω : F} {n : ℕ} (hω : ω ^ n = 1)
    {j k m : ℕ} (hj : j < n) (hk : k < n) :
    (ω ^ (n - j)) ^ k * (ω ^ m) ^ j = (ω ^ m * ω ^ (n - k)) ^ j := by
  rw [mul_pow, mul_comm ((ω ^ m) ^ j), ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1
  have hsub : (n - j) * k + n * j = (n - k) * j + n * k := by
    zify [hj.le, hk.le]
    ring
  calc ω ^ ((n - j) * k)
      = ω ^ ((n - j) * k + n * j) := by simp [pow_add, pow_mul, hω]
    _ = ω ^ ((n - k) * j + n * k) := by rw [hsub]
    _ = ω ^ ((n - k) * j) := by simp [pow_add, pow_mul, hω]

private theorem eval_plookupTableCoeffsWord_root {q d ω : ℕ} [Fact (Nat.Prime q)]
    {t : Fin (d + 2) → ZMod q} {table : List ℕ} (hlen : table.length = d + 2)
    (hω : IsPrimitiveRoot (ω : ZMod q) (d + 2))
    (ht : ∀ k : Fin (d + 2), (table.getD k.val 0 : ZMod q) = t k) (m : Fin (d + 2)) :
    (ofNatCoeffList q (plookupTableCoeffsWord q d ω table)).eval ((ω : ZMod q) ^ m.val) = t m := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hn0 : ((d + 2 : ℕ) : ZMod q) ≠ 0 := natCast_add_two_ne_zero hω
  have hinv := PrimeOrderGroupFamily.invModNat_cast hn0
  have hterm : ∀ j ∈ Finset.range (d + 2),
      ((plookupTableCoeffsWord q d ω table).getD j 0 : ZMod q) * ((ω : ZMod q) ^ m.val) ^ j =
        ((d + 2 : ℕ) : ZMod q)⁻¹ * ((∑ k : Fin (d + 2), t k *
          ((ω : ZMod q) ^ (d + 2 - j)) ^ k.val) * ((ω : ZMod q) ^ m.val) ^ j) := by
    intro j hj
    have hj' : j < d + 2 := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD, plookupTableCoeffsWord]
    simp only [List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some,
      ZMod.natCast_mod, Nat.cast_mul, hinv, dotProductNat_powVecWord_cast hlen ht,
      powMod_of_ne_zero hq0, Nat.cast_pow]
    by_cases hj0 : j = 0
    · subst hj0
      simp [hω.pow_eq_one]
    · simp [hj0]
      ring
  rw [eval_ofNatCoeffList, plookupTableCoeffsWord_length, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (k : Fin (d + 2)) : (∑ j ∈ Finset.range (d + 2),
      t k * ((ω : ZMod q) ^ (d + 2 - j)) ^ k.val * ((ω : ZMod q) ^ m.val) ^ j) =
      t k * ∑ j ∈ Finset.range (d + 2),
        ((ω : ZMod q) ^ m.val * (ω : ZMod q) ^ (d + 2 - k.val)) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [mul_assoc, pow_dft_swap hω.pow_eq_one (Finset.mem_range.mp hj) k.isLt]
  simp_rw [hinner]
  rw [Finset.sum_eq_single m (fun k _ hk => ?_) (fun hm => absurd (Finset.mem_univ m) hm)]
  · have h1 : (ω : ZMod q) ^ m.val * (ω : ZMod q) ^ (d + 2 - m.val) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le m.isLt.le, hω.pow_eq_one]
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm (t m), ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  · have hrn : ((ω : ZMod q) ^ m.val * (ω : ZMod q) ^ (d + 2 - k.val)) ^ (d + 2) = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm m.val, pow_mul, hω.pow_eq_one, one_pow, one_mul,
        ← pow_mul, mul_comm (d + 2 - k.val), pow_mul, hω.pow_eq_one, one_pow]
    have hne : (ω : ZMod q) ^ m.val * (ω : ZMod q) ^ (d + 2 - k.val) ≠ 1 := fun h1 => hk <| by
      have hk0 := congrArg (· * (ω : ZMod q) ^ k.val) h1
      have hpowK : (ω : ZMod q) ^ (d + 2 - k.val) * (ω : ZMod q) ^ k.val = 1 := by
        rw [← pow_add, Nat.sub_add_cancel k.isLt.le, hω.pow_eq_one]
      rw [one_mul, mul_assoc, hpowK, mul_one] at hk0
      exact Fin.ext (hω.pow_inj k.isLt m.isLt hk0.symm)
    rw [geom_sum_root_eq_zero hrn hne, mul_zero]

/-- Exact polynomial identity linking `plookupTableCoeffsWord` to `plookupInterp`. -/
theorem ofNatCoeffList_plookupTableCoeffsWord {q d ω : ℕ} [Fact (Nat.Prime q)]
    {t : Fin (d + 2) → ZMod q} {table : List ℕ} (hlen : table.length = d + 2)
    (hω : IsPrimitiveRoot (ω : ZMod q) (d + 2))
    (ht : ∀ k : Fin (d + 2), (table.getD k.val 0 : ZMod q) = t k) :
    ofNatCoeffList q (plookupTableCoeffsWord q d ω table) = plookupInterp d (ω : ZMod q) t := by
  classical
  let p := ofNatCoeffList q (plookupTableCoeffsWord q d ω table)
  let qPoly := plookupInterp d (ω : ZMod q) t
  have hdegSub : (p - qPoly).natDegree ≤ d + 1 := (natDegree_sub_le p qPoly).trans
    (max_le ((natDegree_ofCoeffList_le _).trans (by simp [plookupTableCoeffsWord_length]))
      (natDegree_plookupInterp_le t))
  by_contra hne
  have hroots : ∀ m : Fin (d + 2), (ω : ZMod q) ^ m.val ∈ (p - qPoly).roots := fun m =>
    (mem_roots (sub_ne_zero.mpr hne)).mpr (by
      simp [eval_plookupTableCoeffsWord_root hlen hω ht m, eval_plookupInterp hω t m])
  have hinj : Function.Injective (fun m : Fin (d + 2) => (ω : ZMod q) ^ m.val) :=
    fun a b hab => Fin.ext (hω.pow_inj a.isLt b.isLt hab)
  have hle : d + 2 ≤ (p - qPoly).roots.toFinset.card := by
    rw [← Finset.card_fin (d + 2), ← Finset.card_image_of_injective Finset.univ hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun m _ =>
      Multiset.mem_toFinset.mpr (hroots m))
  have hcard : d + 2 ≤ (p - qPoly).roots.card := hle.trans (Multiset.toFinset_card_le _)
  have hdeg := Polynomial.card_roots' (p - qPoly)
  omega

/-- `plookupTableCoeffsWord` is uniformly computable in polynomial time over a pairing group
family when `d` is encoded in unary. -/
@[fun_prop]
theorem computableInPolyTime_plookupTableCoeffsWord (P : PairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {desc : α → P.G₀.Desc} {d : α → ℕ} {ω : α → ℕ} {table : α → List ℕ}
    (hdesc : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hd : ComputableInPolyTime d enc encUnary)
    (hω : ComputableInPolyTime ω enc encNat)
    (htab : ComputableInPolyTime table enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => plookupTableCoeffsWord (P.G₀.order (desc a)) (d a) (ω a) (table a))
      enc (encList encNat) := by
  let S := P.G₀.Desc × ℕ × ℕ × List ℕ
  let encS := encProd P.G₀.encDesc (encProd encUnary (encProd encNat (encList encNat)))
  let encX := encProd encS encNat
  have hpar : ComputableInPolyTime (fun a => (desc a, d a, ω a, table a)) enc encS :=
    hdesc.prod (hd.prod (hω.prod htab))
  have hdescX : ComputableInPolyTime (fun ((d0, _), _) => d0) encX P.G₀.encDesc := by
    realize_ppt
  have hqX := P.G₀.computableInPolyTime_order.comp hdescX
  have hnX : ComputableInPolyTime (fun ((_, d1, _, _), _) => d1 + 2) encX encUnary := by
    realize_ppt
  have hinvN := P.G₀.computableInPolyTime_invModNat hdescX
    (by realize_ppt : ComputableInPolyTime (fun ((_, d1, _, _), _) => d1 + 2) encX encNat)
  have hωX : ComputableInPolyTime (fun ((_, _, ω0, _), _) => ω0) encX encNat := by realize_ppt
  have hexpX : ComputableInPolyTime
      (fun ((_, d1, _, _), j) => if j = 0 then 0 else d1 + 2 - j) encX encNat := by
    realize_ppt
  have hωInvJ := computableInPolyTime_powMod hqX hωX hexpX
  have hpowVec := PrimeOrderGroupFamily.computableInPolyTime_powVecWord hqX hnX hωInvJ
  have htabX : ComputableInPolyTime (fun ((_, _, _, tab0), _) => tab0) encX (encList encNat) := by
    realize_ppt
  have hdot := P.G₀.computableInPolyTime_dotProductNat hdescX htabX hpowVec
  have hstep : ComputableInPolyTime
      (fun ((d0, d1, ω0, tab0), j) =>
        let q := P.G₀.order d0
        let n := d1 + 2
        let ωInvJ := powMod q ω0 (if j = 0 then 0 else n - j)
        (PrimeOrderGroupFamily.invModNat q n *
          PrimeOrderGroupFamily.dotProductNat q tab0
            (PrimeOrderGroupFamily.powVecWord q n ωInvJ)) % q) encX encNat :=
    ComputableInPolyTime.binary_mod.comp
      ((ComputableInPolyTime.binary_mul.comp (hinvN.prod hdot)).prod hqX)
  exact (ComputableInPolyTime.mapWith hstep hpar
    (ComputableInPolyTime.range_binary.comp (by realize_ppt :
      ComputableInPolyTime (fun a => d a + 2) enc encUnary))).of_enc_eq fun _ => rfl

end TableDFT

section VerifierAndCompleteness

/-- Pack `PlookupEvaluations` and `PlookupOpenings` into encoded `PlookupOpenWords`. -/
@[expose] def plookupOpeningsToWords (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) : PlookupOpenWords where
  slotF := ⟨evals.evalF.val, P.G₀.encode desc opens.proofF⟩
  slotT := ⟨evals.evalT.val, P.G₀.encode desc opens.proofT⟩
  slotTShift := ⟨evals.evalTShift.val, P.G₀.encode desc opens.proofTShift⟩
  slotH₁ := ⟨evals.evalH₁.val, P.G₀.encode desc opens.proofH₁⟩
  slotH₁Shift := ⟨evals.evalH₁Shift.val, P.G₀.encode desc opens.proofH₁Shift⟩
  slotH₂ := ⟨evals.evalH₂.val, P.G₀.encode desc opens.proofH₂⟩
  slotH₂Shift := ⟨evals.evalH₂Shift.val, P.G₀.encode desc opens.proofH₂Shift⟩
  slotZ := ⟨evals.evalZ.val, P.G₀.encode desc opens.proofZ⟩
  slotZShift := ⟨evals.evalZShift.val, P.G₀.encode desc opens.proofZShift⟩
  slotQ := ⟨evals.evalQ.val, P.G₀.encode desc opens.proofQ⟩

private theorem plookupOpenWordsToEvals_openingsToWords (P : PairingGroupFamily)
    (desc : P.G₀.Desc) (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) :
    plookupOpenWordsToEvals (P.G₀.order desc) (plookupOpeningsToWords P desc evals opens) =
      evals := by
  cases evals
  simp [plookupOpenWordsToEvals, plookupOpeningsToWords]

private theorem isValidEncodedKZGSlot_encode {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {deg : ℕ} (τ : ZMod (P.G₀.order desc)) (C : P.G₀.Carrier desc) (z y : ZMod (P.G₀.order desc))
    (π : P.G₀.Carrier desc) :
    IsValidEncodedKZGSlot P desc deg τ (P.G₀.encode desc C) z ⟨y.val, P.G₀.encode desc π⟩ ↔
      kzgVerifySingle (KZGSRS.setup P desc deg τ) C z y π = true := by
  constructor
  · rintro ⟨C', π', hC, hπ, hv⟩
    rw [← P.G₀.encode_injective desc hC, ← P.G₀.encode_injective desc hπ] at hv
    simpa [ZMod.natCast_zmod_val] using hv
  · intro hv
    exact ⟨C, π, rfl, rfl, by simpa [ZMod.natCast_zmod_val] using hv⟩

private theorem isValidEncodedPlookupOpenings_openingsToWords {P : PairingGroupFamily}
    {desc : P.G₀.Desc} {tSrs : ℕ} (τ : ZMod (P.G₀.order desc))
    (comms : PlookupCommitments (P.G₀.Carrier desc)) (ω ζ : ZMod (P.G₀.order desc))
    (evals : PlookupEvaluations (ZMod (P.G₀.order desc)))
    (opens : PlookupOpenings (P.G₀.Carrier desc)) :
    let commW : PlookupCommitments (List Bool) :=
      { commF := P.G₀.encode desc comms.commF
        commT := P.G₀.encode desc comms.commT
        commH₁ := P.G₀.encode desc comms.commH₁
        commH₂ := P.G₀.encode desc comms.commH₂
        commZ := P.G₀.encode desc comms.commZ
        commQ := P.G₀.encode desc comms.commQ }
    IsValidEncodedPlookupOpenings P desc tSrs τ commW ω.val ζ.val
        (plookupOpeningsToWords P desc evals opens) ↔
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commF ζ evals.evalF opens.proofF = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commT ζ evals.evalT opens.proofT = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commT (ω * ζ) evals.evalTShift
        opens.proofTShift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₁ ζ evals.evalH₁
        opens.proofH₁ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₁ (ω * ζ) evals.evalH₁Shift
        opens.proofH₁Shift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₂ ζ evals.evalH₂
        opens.proofH₂ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commH₂ (ω * ζ) evals.evalH₂Shift
        opens.proofH₂Shift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commZ ζ evals.evalZ opens.proofZ = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commZ (ω * ζ) evals.evalZShift
        opens.proofZShift = true ∧
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) comms.commQ ζ evals.evalQ
        opens.proofQ = true := by
  simp only [IsValidEncodedPlookupOpenings, plookupOpeningsToWords, Nat.cast_mul,
    ZMod.natCast_zmod_val, isValidEncodedKZGSlot_encode]

/-- Word-level non-interactive Plookup verification against precomputed `commT`, `g1Tau`, and
derived challenges `(β, γ, v, ζ)`: checks all ten `kzgVerifySingleWord` pairing equations and
`plookupCheckEq`. -/
@[expose] noncomputable def plookupFSVerifyWord (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (g1Tau commT : List Bool) (d ω : ℕ) (prf : PlookupFSProof) (β γ v ζ : ℕ) : Bool :=
  let q := P.G₀.order desc
  let srsW : PairingGroupFamily.KZGSRSWord := ⟨[], g1Tau, []⟩
  let z := ζ
  let zs := (ω * ζ) % q
  let op := prf.opens
  let evals := plookupOpenWordsToEvals q op
  P.kzgVerifySingleWord desc srsW prf.commF z op.slotF.val op.slotF.proof &&
  P.kzgVerifySingleWord desc srsW commT z op.slotT.val op.slotT.proof &&
  P.kzgVerifySingleWord desc srsW commT zs op.slotTShift.val op.slotTShift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₁ z op.slotH₁.val op.slotH₁.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₁ zs op.slotH₁Shift.val op.slotH₁Shift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₂ z op.slotH₂.val op.slotH₂.proof &&
  P.kzgVerifySingleWord desc srsW prf.commH₂ zs op.slotH₂Shift.val op.slotH₂Shift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commZ z op.slotZ.val op.slotZ.proof &&
  P.kzgVerifySingleWord desc srsW prf.commZ zs op.slotZShift.val op.slotZShift.proof &&
  P.kzgVerifySingleWord desc srsW prf.commQ z op.slotQ.val op.slotQ.proof &&
  decide (plookupCheckEq d (ω : ZMod q) (β : ZMod q) (γ : ZMod q) (v : ZMod q) (ζ : ZMod q)
    evals)

/-- Non-interactive Plookup Fiat–Shamir verification predicate in the random-oracle model for
trapdoor setup `KZGSRS.setup P desc tSrs τ`, table `t`, public input encoding `pubBytes`, proof
`prf`, and random-oracle function `ro : PlookupFSQuery → ZMod q`. -/
@[expose] noncomputable def plookupFSVerify (P : PairingGroupFamily) {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (t : Fin (d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (prf : PlookupFSProof) (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : Prop :=
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
  let tPoly := plookupInterp d (ω : ZMod q) t
  let comms := prf.toCommitments (P.G₀.encode desc (kzgCommit srs tPoly))
  IsValidEncodedPlookupOpenings P desc tSrs τ comms ω (ro kζ).val prf.opens ∧
    plookupCheckEq d (ω : ZMod q) (ro kβ) (ro kγ) (ro kv) (ro kζ)
      (plookupOpenWordsToEvals q prf.opens)

private theorem kzgVerifySingleWord_eq_of_srsW {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (C : P.G₀.Carrier desc) (z y : ℕ)
    (π : P.G₀.Carrier desc) :
    P.kzgVerifySingleWord desc ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
        (P.G₀.encode desc C) z y (P.G₀.encode desc π) =
      kzgVerifySingle (KZGSRS.setup P desc tSrs τ) C (z : ZMod (P.G₀.order desc))
        (y : ZMod (P.G₀.order desc)) π := by
  have heq : PairingGroupFamily.kzgVerifySingleWord P desc
      ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
      (P.G₀.encode desc C) z y (P.G₀.encode desc π) =
      PairingGroupFamily.kzgVerifySingleWord P desc
        (PairingGroupFamily.kzgSRSToWord (KZGSRS.setup P desc tSrs τ))
        (P.G₀.encode desc C) z y (P.G₀.encode desc π) := rfl
  rw [heq]
  exact PairingGroupFamily.kzgVerifySingleWord_eq P desc tSrs (KZGSRS.setup P desc tSrs τ) C z y π

/-- Any valid encoded proof satisfying `plookupFSVerify` also satisfies `plookupFSVerifyWord`. -/
theorem plookupFSVerifyWord_of_plookupFSVerify {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {τ : ZMod (P.G₀.order desc)} {d ω : ℕ}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)} {pubBytes : List Bool}
    {prf : PlookupFSProof} {ro : PlookupFSQuery → ZMod (P.G₀.order desc)}
    (h : plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes prf ro) :
    let q := P.G₀.order desc
    let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
    let srs := KZGSRS.setup P desc tSrs τ
    let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod q) t))
    plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
        (ro kβ).val (ro kγ).val (ro kv).val (ro kζ).val = true := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  rcases h with ⟨⟨hF, hT, hTs, hH₁, hH₁s, hH₂, hH₂s, hZ, hZs, hQ⟩, hchk⟩
  have slot_eq : ∀ {commWord : List Bool} {z : ZMod (P.G₀.order desc)} (zNat : ℕ)
      {slot : PlookupSlotWord}, (zNat : ZMod (P.G₀.order desc)) = z →
      IsValidEncodedKZGSlot P desc tSrs τ commWord z slot →
      P.kzgVerifySingleWord desc ⟨[], P.G₁.encode desc (τ • P.G₁.generator desc), []⟩
        commWord zNat slot.val slot.proof = true := by
    rintro commWord z zNat slot rfl ⟨C, π, rfl, hp, hv⟩
    rw [hp, kzgVerifySingleWord_eq_of_srsW (tSrs := tSrs) τ C zNat slot.val π]
    exact hv
  let ζZ := ro (.zeta pubBytes prf.commF prf.commH₁ prf.commH₂ prf.commZ prf.commQ)
  have hzshift : (((ω * ζZ.val) % P.G₀.order desc : ℕ) : ZMod (P.G₀.order desc)) = ↑(ω * ζZ.val) :=
    by simp [ZMod.natCast_mod]
  dsimp only [plookupFSVerifyWord, plookupFSChallengeQueries]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨slot_eq _ (by simp) hF, slot_eq _ (by simp) hT⟩, slot_eq _ hzshift hTs⟩,
    slot_eq _ (by simp) hH₁⟩, slot_eq _ hzshift hH₁s⟩, slot_eq _ (by simp) hH₂⟩,
    slot_eq _ hzshift hH₂s⟩, slot_eq _ (by simp) hZ⟩, slot_eq _ hzshift hZs⟩,
    slot_eq _ (by simp) hQ⟩, by simpa [plookupFSChallengeQueries, ZMod.natCast_zmod_val] using hchk⟩

/-- Honest non-interactive prover with direct oracle access `ro : PlookupFSQuery → ZMod q` for a
merged sorted lookup vector `s` matching `(f, t)`. -/
@[expose] noncomputable def plookupFSHonestProveOfMerged (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (srs : KZGSRS P desc tSrs) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : PlookupFSProof :=
  let q := P.G₀.order desc
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let tPoly := plookupInterp d ωZ t
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β := ro (.beta pubBytes commF commH₁ commH₂)
  let γ := ro (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v := ro (.v pubBytes commF commH₁ commH₂ commZ)
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := P.G₀.encode desc (kzgCommit srs qPoly)
  let ζ := ro (.zeta pubBytes commF commH₁ commH₂ commZ commQ)
  let evals := plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  let opens := plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  ⟨commF, commH₁, commH₂, commZ, commQ, plookupOpeningsToWords P desc evals opens⟩

/-- Canonical honest non-interactive prover picking a valid merged vector via
`exists_plookup_polyIdentity_of_subset` when `∀ i, f i ∈ Set.range t`. -/
@[expose] noncomputable def plookupFSHonestProve (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (srs : KZGSRS P desc tSrs) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool)
    (ro : PlookupFSQuery → ZMod (P.G₀.order desc)) : PlookupFSProof :=
  let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
  plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro

private theorem plookupKZGVerify_honest_of_nonPole {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : plookupLHS f t = plookupRHS s) (β γ v ζ : ZMod (P.G₀.order desc))
    (hden : ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
    let q := P.G₀.order desc
    let srs := KZGSRS.setup P desc tSrs τ
    let ωZ : ZMod q := ω
    let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
    let tPoly := plookupInterp d ωZ t
    let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
    let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
    let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
    let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
    plookupKZGVerify srs d ωZ β γ v ζ
        (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
        (plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true := by
  have : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let tPoly := plookupInterp d ωZ t
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  refine plookupKZG_complete_of_subgroupCheck (P := P) (desc := desc) (tSrs := tSrs) τ d ωZ β γ v ζ
    ((natDegree_plookupInterp_le _).trans (by omega))
    ((natDegree_plookupInterp_le _).trans (by omega))
    ((natDegree_plookupInterp_le _).trans (by omega))
    ((natDegree_plookupInterp_le _).trans (by omega))
    ((natDegree_plookupInterp_le _).trans (by omega))
    ((natDegree_plookupQuotPoly_le β γ v
      (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
      (natDegree_plookupInterp_le _) (natDegree_plookupInterp_le _)
      (natDegree_plookupInterp_le _)).trans htSrs)
    ?_
  have hevalEq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ := by
    rw [← eval₂_plookupLHS, ← eval₂_plookupRHS, hs]
  refine (plookupSubgroupCheck_iff hω).mpr ⟨?_, ?_, ?_, ?_⟩
  · simpa [ωZ, zPoly] using (eval_plookupInterp hω _ 0).trans (plookupGrandProd_zero f t _ _ β γ)
  · intro k
    simp only [eval_plookupInterp hω, Fin.snoc_castSucc]
    have hstep := plookupGrandProd_step f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ hden k
    unfold plookupDen at hstep
    linear_combination hstep
  · have h12 : plookupSplitH₁ s (Fin.last (d + 1)) = plookupSplitH₂ s 0 :=
      congrArg s (by
        ext
        simp)
    simpa [ωZ, h₁Poly, h₂Poly, h12] using
      (eval_plookupInterp hω (plookupSplitH₁ s) (Fin.last (d + 1))).trans
        (eval_plookupInterp hω (plookupSplitH₂ s) 0).symm
  · have hlast := plookupGrandProd_last f t s β γ hevalEq hden
    simpa [ωZ, zPoly] using (eval_plookupInterp hω _ (Fin.last (d + 1))).trans hlast

/-- **Exact zero-error Fiat–Shamir completeness outside grand-product poles**: for every oracle
function `ro` whose round-1 challenges `(β, γ)` satisfy `plookupDen ... β γ k ≠ 0` at every step,
`plookupFSVerify` (and `plookupFSVerifyWord`) accepts the honest proof identically with zero
error. -/
theorem plookupFS_complete_of_nonPole {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)}
    {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : plookupLHS f t = plookupRHS s) (pubBytes : List Bool)
    (ro : PlookupFSQuery → ZMod (P.G₀.order desc))
    (hden :
      let srs := KZGSRS.setup P desc tSrs τ
      let ωZ : ZMod (P.G₀.order desc) := ω
      let commF := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (Fin.snoc f 0)))
      let commH₁ := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (plookupSplitH₁ s)))
      let commH₂ := P.G₀.encode desc (kzgCommit srs (plookupInterp d ωZ (plookupSplitH₂ s)))
      let β := ro (.beta pubBytes commF commH₁ commH₂)
      let γ := ro (.gamma pubBytes commF commH₁ commH₂)
      ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
    let srs := KZGSRS.setup P desc tSrs τ
    let prf := plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro
    plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes prf ro ∧
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
      let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod (P.G₀.order desc)) t))
      plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
        (ro kβ).val (ro kγ).val (ro kv).val (ro kζ).val = true := by
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let tPoly := plookupInterp d ωZ t
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β := ro (.beta pubBytes commF commH₁ commH₂)
  let γ := ro (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v := ro (.v pubBytes commF commH₁ commH₂ commZ)
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let ζ := ro (.zeta pubBytes commF commH₁ commH₂ commZ (P.G₀.encode desc (kzgCommit srs qPoly)))
  have hvs := plookupKZGVerify_honest_of_nonPole (P := P) τ hω htSrs hs β γ v ζ hden
  simp only [plookupKZGVerify, Bool.and_eq_true, decide_eq_true_eq] at hvs
  rcases hvs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  have hfs : plookupFSVerify P (tSrs := tSrs) τ d ω t pubBytes
      (plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro) ro := by
    let comms := plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly
    have hval := (isValidEncodedPlookupOpenings_openingsToWords (P := P) (tSrs := tSrs) τ
      comms ωZ ζ (plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
      (plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)).mpr
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have : NeZero q := ⟨(P.G₀.prime_order desc).ne_zero⟩
    have hopen : IsValidEncodedPlookupOpenings P desc tSrs τ
        ((plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro).toCommitments
          (P.G₀.encode desc (kzgCommit srs tPoly)))
        ω ζ.val (plookupFSHonestProveOfMerged P srs d ω f t s pubBytes ro).opens := by
      dsimp only [IsValidEncodedPlookupOpenings] at hval ⊢
      simpa only [comms, plookupKZGCommit, ωZ, Nat.cast_mul, ZMod.natCast_zmod_val,
        plookupFSHonestProveOfMerged, PlookupFSProof.toCommitments] using hval
    exact ⟨hopen, by simpa [plookupFSHonestProveOfMerged, plookupOpenWordsToEvals_openingsToWords,
      plookupFSChallengeQueries] using h11⟩
  exact ⟨hfs, plookupFSVerifyWord_of_plookupFSVerify hfs⟩

/-- Honest non-interactive prover executing inside `ProbOracleComp` over pure commitment queries
`PlookupFSQuery → ZMod (P.G₀.order desc)`. -/
@[expose] noncomputable def plookupFSHonestProveWithRO (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (srs : KZGSRS P desc tSrs) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool) :
    ProbOracleComp (fun _ : PlookupFSQuery => ZMod (P.G₀.order desc)) PlookupFSProof := do
  let q := P.G₀.order desc
  let ωZ : ZMod q := ω
  let fPoly := plookupInterp d ωZ (Fin.snoc f 0)
  let h₁Poly := plookupInterp d ωZ (plookupSplitH₁ s)
  let h₂Poly := plookupInterp d ωZ (plookupSplitH₂ s)
  let commF := P.G₀.encode desc (kzgCommit srs fPoly)
  let commH₁ := P.G₀.encode desc (kzgCommit srs h₁Poly)
  let commH₂ := P.G₀.encode desc (kzgCommit srs h₂Poly)
  let β ← ProbOracleComp.query (.beta pubBytes commF commH₁ commH₂)
  let γ ← ProbOracleComp.query (.gamma pubBytes commF commH₁ commH₂)
  let zPoly := plookupInterp d ωZ (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
  let commZ := P.G₀.encode desc (kzgCommit srs zPoly)
  let v ← ProbOracleComp.query (.v pubBytes commF commH₁ commH₂ commZ)
  let tPoly := plookupInterp d ωZ t
  let qPoly := plookupQuotPoly d ωZ β γ v fPoly tPoly h₁Poly h₂Poly zPoly
  let commQ := P.G₀.encode desc (kzgCommit srs qPoly)
  let ζ ← ProbOracleComp.query (.zeta pubBytes commF commH₁ commH₂ commZ commQ)
  let evals := plookupKZGEvals ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  let opens := plookupKZGOpen srs ωZ ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly
  return ⟨commF, commH₁, commH₂, commZ, commQ, plookupOpeningsToWords P desc evals opens⟩

/-- Lazy-ROM completeness experiment for `plookupFSHonestProveWithRO` and `plookupFSVerifyWord`.
-/
@[expose] noncomputable def plookupFSCompleteGame (P : PairingGroupFamily)
    {desc : P.G₀.Desc} {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc))
    (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) : Game := do
  let q := P.G₀.order desc
  let srs := KZGSRS.setup P desc tSrs τ
  let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
  let dist : PlookupFSQuery → PMF (ZMod q) := fun _ => PMF.uniformOfFintype (ZMod q)
  let (prf, cache) ← ProbOracleComp.runWith (memoize dist)
    (plookupFSHonestProveWithRO P srs d ω f t s pubBytes) []
  let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes prf
  let (β, c₁) ← memoize dist kβ cache
  let (γ, c₂) ← memoize dist kγ c₁
  let (v, c₃) ← memoize dist kv c₂
  let (ζ, _) ← memoize dist kζ c₃
  let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod q) t))
  return plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω prf
    β.val γ.val v.val ζ.val

private theorem card_filter_plookupDen_le {q d : ℕ} [Fact (Nat.Prime q)]
    (h₁ h₂ : Fin (d + 2) → ZMod q) :
    (Finset.univ.filter fun p : ZMod q × ZMod q =>
      ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card ≤ q + (q - 1) * (2 * (d + 1)) := by
  classical
  have hsplit : (Finset.univ.filter fun p : ZMod q × ZMod q =>
      ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card =
      ∑ β : ZMod q, (Finset.univ.filter fun γ : ZMod q =>
        ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun β _ => (Finset.card_filter _ _).symm
  rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (-1 : ZMod q))]
  refine Nat.add_le_add ((Finset.card_filter_le _ _).trans (by simp [ZMod.card])) ?_
  calc ∑ β ∈ Finset.univ.erase (-1 : ZMod q),
        (Finset.univ.filter fun γ : ZMod q =>
          ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0).card
      ≤ ∑ _β ∈ Finset.univ.erase (-1 : ZMod q), (2 * (d + 1)) := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have h1b : (1 : ZMod q) + β ≠ 0 := fun h0 =>
          (Finset.mem_erase.mp hβ).1 (by linear_combination h0)
        let f₁ : Fin (d + 1) → ZMod q :=
          fun k => -(h₁ k.castSucc + β * h₁ k.succ) * (1 + β)⁻¹
        let f₂ : Fin (d + 1) → ZMod q :=
          fun k => -(h₂ k.castSucc + β * h₂ k.succ) * (1 + β)⁻¹
        have hsub : (Finset.univ.filter fun γ : ZMod q =>
            ∃ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = 0) ⊆
            Finset.univ.image f₁ ∪ Finset.univ.image f₂ := by
          intro γ hγ
          rcases (Finset.mem_filter.mp hγ).2 with ⟨k, hk⟩
          simp only [plookupDen, mul_eq_zero] at hk
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases hk with h0 | h0
          · refine Or.inl ⟨k, ?_⟩
            have : γ * (1 + β) = -(h₁ k.castSucc + β * h₁ k.succ) := by linear_combination h0
            calc
              f₁ k = (γ * (1 + β)) * (1 + β)⁻¹ := by
                dsimp [f₁]
                rw [this]
              _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1b, mul_one]
          · refine Or.inr ⟨k, ?_⟩
            have : γ * (1 + β) = -(h₂ k.castSucc + β * h₂ k.succ) := by linear_combination h0
            calc
              f₂ k = (γ * (1 + β)) * (1 + β)⁻¹ := by
                dsimp [f₂]
                rw [this]
              _ = γ := by rw [mul_assoc, mul_inv_cancel₀ h1b, mul_one]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        simpa [two_mul] using Nat.add_le_add
          (Finset.card_image_le (f := f₁) (s := Finset.univ))
          (Finset.card_image_le (f := f₂) (s := Finset.univ))
    _ = (q - 1) * (2 * (d + 1)) := by simp [ZMod.card]

private theorem toOuterMeasure_plookupDen_bad_le {q d : ℕ} [Fact (Nat.Prime q)]
    (h₁ h₂ : Fin (d + 2) → ZMod q) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).toOuterMeasure
        {p : ZMod q × ZMod q | ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0} ≤
      ((2 * d + 3 : ℕ) : ℝ≥0∞) / q := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (Fact.out : Nat.Prime q).pos ?_
  rw [Fintype.card_prod, ZMod.card]
  calc q * (Finset.univ.filter fun p : ZMod q × ZMod q =>
        ∃ k : Fin (d + 1), plookupDen h₁ h₂ p.1 p.2 k = 0).card
      ≤ q * (q + (q - 1) * (2 * (d + 1))) :=
        Nat.mul_le_mul_left q (card_filter_plookupDen_le h₁ h₂)
    _ ≤ q * (q + q * (2 * (d + 1))) :=
        Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le q 1)) q)
    _ = (2 * d + 3) * (q * q) := by ring

private def plookupFSRoOf {q : ℕ} (β γ v ζ : ZMod q) : PlookupFSQuery → ZMod q
  | .beta _ _ _ _ => β
  | .gamma _ _ _ _ => γ
  | .v _ _ _ _ _ => v
  | .zeta _ _ _ _ _ _ => ζ

private noncomputable def plookupFSCompleteStep (P : PairingGroupFamily) {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)) (pubBytes : List Bool)
    (β γ : ZMod (P.G₀.order desc)) : Game :=
  let srs := KZGSRS.setup P desc tSrs τ
  let commT := P.G₀.encode desc (kzgCommit srs (plookupInterp d (ω : ZMod (P.G₀.order desc)) t))
  let u := PMF.uniformOfFintype (ZMod (P.G₀.order desc))
  u.bind fun v => u.bind fun ζ =>
    let prf := plookupFSHonestProveOfMerged P srs d ω f t s pubBytes (plookupFSRoOf β γ v ζ)
    PMF.pure (plookupFSVerifyWord P desc (P.G₁.encode desc (τ • P.G₁.generator desc)) commT d ω
      prf β.val γ.val v.val ζ.val)

private theorem plookupFSCompleteGame_eq {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) (d ω : ℕ)
    (f : Fin (d + 1) → ZMod (P.G₀.order desc)) (t : Fin (d + 2) → ZMod (P.G₀.order desc))
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) :
    plookupFSCompleteGame P (tSrs := tSrs) τ d ω f t hf pubBytes =
      let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
      let u := PMF.uniformOfFintype (ZMod (P.G₀.order desc))
      u.bind fun β => u.bind fun γ =>
        plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ := by
  have : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  dsimp only [plookupFSCompleteGame, plookupFSHonestProveWithRO, plookupFSCompleteStep]
  have hbind : ∀ {α β : Type} (p : PMF α) (f : α → PMF β), (p >>= f) = p.bind f := fun _ _ => rfl
  have hpure : ∀ {α : Type} (a : α), (pure a : PMF α) = PMF.pure a := fun _ => rfl
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    memoize, List.lookup, BEq.beq, reduceCtorEq, decide_false, hbind, hpure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun β => congrArg (PMF.bind _) (funext fun γ =>
    congrArg (PMF.bind _) (funext fun v => congrArg (PMF.bind _) (funext fun ζ => ?_))))
  simp only [plookupFSChallengeQueries, List.lookup, BEq.beq, reduceCtorEq, decide_false,
    decide_true, PMF.pure_bind]
  rfl

private theorem plookupFSCompleteStep_pair_le {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    {s : Fin ((d + 1) + d + 2) → ZMod (P.G₀.order desc)}
    (hs : plookupLHS f t = plookupRHS s) (pubBytes : List Bool)
    (β γ : ZMod (P.G₀.order desc)) :
    (plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ).toOuterMeasure {false} ≤
      if ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k = 0
      then (1 : ℝ≥0∞) else 0 := by
  have hne : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  split_ifs with hbad
  · rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun b => Set.indicator_le_self _ _ b).trans_eq (PMF.tsum_coe _)
  · push Not at hbad
    dsimp only [plookupFSCompleteStep]
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine le_of_eq (Finset.sum_eq_zero fun v _ => ?_)
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun ζ _ => ?_))
    have hc := plookupFS_complete_of_nonPole (P := P) (desc := desc) (tSrs := tSrs) τ hω htSrs hs
      pubBytes (plookupFSRoOf β γ v ζ) (by simpa [plookupFSRoOf] using hbad)
    have hval := hc.2
    simp only [plookupFSChallengeQueries, plookupFSRoOf] at hval
    change (PMF.uniformOfFintype (ZMod (P.G₀.order desc)) ζ * (PMF.pure _).toOuterMeasure {false})
      = 0
    rw [hval, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff]
    simp

/-- **Unconditioned ROM completeness of non-interactive Plookup**: the honest prover fails with
probability at most `(2 * d + 3) / q` over a lazy uniform random oracle (exact `0` error outside
the grand-product poles by `plookupFS_complete_of_nonPole`). -/
theorem plookupFS_complete_rom {P : PairingGroupFamily} {desc : P.G₀.Desc} {tSrs : ℕ}
    (τ : ZMod (P.G₀.order desc)) {d ω : ℕ}
    (hω : IsPrimitiveRoot (ω : ZMod (P.G₀.order desc)) (d + 2)) (htSrs : 2 * d + 2 ≤ tSrs)
    {f : Fin (d + 1) → ZMod (P.G₀.order desc)} {t : Fin (d + 2) → ZMod (P.G₀.order desc)}
    (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) (pubBytes : List Bool) :
    (plookupFSCompleteGame P (tSrs := tSrs) τ d ω f t hf pubBytes).toOuterMeasure {false} ≤
      ((2 * d + 3 : ℕ) : ℝ≥0∞) / P.G₀.order desc := by
  have : Fact (Nat.Prime (P.G₀.order desc)) := ⟨P.G₀.prime_order desc⟩
  have hne : NeZero (P.G₀.order desc) := ⟨(P.G₀.prime_order desc).ne_zero⟩
  let q := P.G₀.order desc
  let s := Classical.choose (exists_plookup_polyIdentity_of_subset hf)
  have hs : plookupLHS f t = plookupRHS s :=
    Classical.choose_spec (exists_plookup_polyIdentity_of_subset hf)
  rw [plookupFSCompleteGame_eq]
  let u := PMF.uniformOfFintype (ZMod q)
  have hsum_le :
      (u.bind fun β => u.bind fun γ =>
        plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ).toOuterMeasure {false} ≤
        ∑' p : ZMod q × ZMod q, (PMF.uniformOfFintype (ZMod q × ZMod q)) p *
          (if ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) p.1 p.2 k = 0
           then (1 : ℝ≥0∞) else 0) := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp_rw [PMF.toOuterMeasure_bind_apply]
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [tsum_fintype]
    calc (u β : ℝ≥0∞) * ∑ γ : ZMod q,
            u γ * (plookupFSCompleteStep P (tSrs := tSrs) τ d ω f t s pubBytes β γ).toOuterMeasure
              {false}
        ≤ (u β : ℝ≥0∞) * ∑ γ : ZMod q, u γ *
            (if ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k = 0
             then (1 : ℝ≥0∞) else 0) := by
          gcongr with γ
          exact plookupFSCompleteStep_pair_le (P := P) (tSrs := tSrs) τ hω htSrs hs pubBytes β γ
      _ = ∑ γ : ZMod q, (u β * u γ) *
            (if ∃ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k = 0
             then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          simp only [u, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
          rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by simpa [ZMod.card] using hne.ne)))
            (Or.inl (ENNReal.natCast_ne_top _))]
  refine hsum_le.trans ((le_of_eq ?_).trans
    (toOuterMeasure_plookupDen_bad_le (plookupSplitH₁ s) (plookupSplitH₂ s)))
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : ∃ k : Fin (d + 1),
      plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) p.1 p.2 k = 0 <;> simp [hp, q]

end VerifierAndCompleteness

end

end Cslib.Crypto.Protocols.Plookup
