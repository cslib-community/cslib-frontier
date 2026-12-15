/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.RP
import CslibFrontier.Computability.Circuit.Arithmetic.Encoding.Check
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Complexity.Classes.RP.Reduction
import CslibFrontier.Computability.Complexity.Problems.Primes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod

/-!
# Large-prime modular polynomial identity testing in `coRP`

This module defines encoded *large-prime modular polynomial identity testing*
(`Cslib.Circuits.Arithmetic.ModPIT`) and proves that both `ModPIT` and its raw bit-string image
`encModPIT '' ModPIT` lie in `coRP` ([Schwartz1980], [Zippel1979], [AKS2004],
[KabanetsImpagliazzo2004]).

An instance is a pair `(p, ⟨n, c⟩)` of a modulus `p : ℕ` (encoded in binary by `encNat`) and a
single-output division-free integer arithmetic circuit `c` on `n` inputs (encoded by
`encIntArithCircuit 1`). It belongs to `ModPIT` when:

1. `p` is prime (`p.Prime`),
2. `2 ^ (c.size + 1) ≤ p` (the large-prime threshold), and
3. the formal output polynomial `c.polynomial 0` vanishes after reducing coefficients modulo `p`,
   i.e., `MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) = 0`.

## Algorithm and scope

Because a circuit of `s = c.size` gates has formal total degree at most `2 ^ s`
(`Circuit.totalDegree_polynomial_le_two_pow`), the threshold `2 ^ (s + 1) ≤ p` ensures that the
first `2 ^ (s + 1)` natural numbers embed injectively into the prime field `ZMod p` as a grid of
size at least twice the degree. A single randomized trial decides `ModPITᶜ` with one-sided error
and no repetition or field-extension arithmetic:

* Check `p.Prime` deterministically in polynomial time using `Cslib.Complexity.primes_mem_P`
  ([AKS2004]) and check `2 ^ (s + 1) ≤ p` in binary; if either fails, accept (`true`, witnessing
  non-membership in `ModPIT`).
* Otherwise parse `n` blocks of `s + 1` random bits as `x ∈ {0, …, 2 ^ (s + 1) - 1} ^ n`, evaluate
  `c` modulo `p` via `intModularOutputs`, and accept when the output residue is nonzero.

On every member of `ModPIT`, every random string yields residue `0` and is rejected. On a
non-member passing the prime and size checks, Schwartz–Zippel
(`MvPolynomial.card_filter_eval_eq_zero_piFinset_mul_card_le`) shows that at most half of the grid
points are zeros, so at least half of all random strings are accepted.

**Scope note.** `ModPIT` is distinct from `IntPIT` (for instance, the constant-`5` circuit lies in
`ModPIT` at `p = 5` while lying outside `IntPIT`), and it excludes small primes
`p < 2 ^ (c.size + 1)` (where formal and functional vanishing over `ZMod p` can diverge and direct
sampling in `ZMod p` would require an extension field). No reduction from `ModPIT` to `IntPIT` is
claimed here. This module does not import any `Circuit/Arithmetic/Separation/*` module.

## Main definitions

* `Cslib.Circuits.Arithmetic.encModPIT`: binary encoding of `(p, ⟨n, c⟩)` pairs for `ModPIT`.
* `Cslib.Circuits.Arithmetic.ModPIT`: large-prime modular polynomial identity testing over `ZMod p`.

## Main results

* `Cslib.Circuits.Arithmetic.mem_ModPIT`: unfolding membership in `ModPIT`.
* `Cslib.Circuits.Arithmetic.mem_ModPIT_iff_forall_eval_zero`: for a prime `p ≥ 2 ^ (c.size + 1)`,
  `(p, ⟨n, c⟩) ∈ ModPIT` iff `c` evaluates to `0` modulo `p` at every integer point.
* `Cslib.Circuits.Arithmetic.ModPIT_mem_coRP`: `ModPIT ∈ coRP encModPIT`.
* `Cslib.Circuits.Arithmetic.image_ModPIT_mem_coRP`: `encModPIT '' ModPIT ∈ coRP encBits`.
* `Cslib.Circuits.Arithmetic.polyTimeReducible_ModPIT_image`: `ModPIT` reduces in polynomial time
  to its raw bit-string image `encModPIT '' ModPIT`.
* `Cslib.Circuits.Arithmetic.ModPIT_mem_P_of_coRP_subset_P`: `coRP encBits ⊆ P encBits` implies
  `ModPIT ∈ P encModPIT`.

## References

* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980]
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979]
* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Binary encoding of a modular identity-testing instance `(p, ⟨n, c⟩)`: the modulus `p` in binary
(`encNat`), framed before the single-output integer arithmetic circuit (`encIntArithCircuit 1`). -/
abbrev encModPIT : (ℕ × (Σ n, Circuit (arithSignature ℤ) n 1)) ↪ List Bool :=
  encProd encNat (encIntArithCircuit 1)

/-- **Large-prime modular polynomial identity testing (`ModPIT`)**: pairs `(p, ⟨n, c⟩)` where `p`
is prime, `2 ^ (c.size + 1) ≤ p`, and the formal output polynomial of the division-free integer
circuit `c` reduces to `0` in `MvPolynomial (Fin n) (ZMod p)`. The threshold `2 ^ (c.size + 1) ≤ p`
is part of the language so that Schwartz–Zippel samples directly in `ZMod p` without passing to a
field extension. -/
@[expose] def ModPIT : Set (ℕ × (Σ n, Circuit (arithSignature ℤ) n 1)) :=
  {q | match q with
    | (p, ⟨_, c⟩) =>
      p.Prime ∧ 2 ^ (c.size + 1) ≤ p ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) = 0}

/-- Membership in `ModPIT` unpacks to primality of `p`, the threshold `2 ^ (c.size + 1) ≤ p`, and
vanishing of `c.polynomial 0` after mapping coefficients to `ZMod p`. -/
@[simp] theorem mem_ModPIT (p : ℕ) {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    (p, (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)) ∈ ModPIT ↔
      p.Prime ∧ 2 ^ (c.size + 1) ≤ p ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) = 0 :=
  Iff.rfl

/-- Reducing an integer circuit's output at `x` modulo `p` equals evaluating its reduced polynomial
at the reduced input vector. -/
private theorem intCast_eval_eq_eval_map (p : ℕ) {n : ℕ} (c : Circuit (arithSignature ℤ) n 1)
    (x : Fin n → ℤ) :
    ((c.eval (arithInterpretation ℤ) x 0 : ℤ) : ZMod p) =
      MvPolynomial.eval (fun i => (x i : ZMod p))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)) := by
  rw [← Circuit.eval_polynomial, MvPolynomial.eval_map]
  change Int.castRingHom (ZMod p) (MvPolynomial.eval₂ (RingHom.id ℤ) x (c.polynomial 0)) = _
  rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
  rfl

/-- The reduced output polynomial of an integer circuit of `s` gates has total degree at most
`2 ^ s`. -/
private theorem totalDegree_map_polynomial_le (p : ℕ) {n : ℕ}
    (c : Circuit (arithSignature ℤ) n 1) :
    (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)).totalDegree ≤ 2 ^ c.size := by
  rw [← Circuit.polynomial_mapOp_ringHom]
  simpa only [Circuit.size_mapOp] using
    (c.mapOp (ArithOp.map (Int.castRingHom (ZMod p)))).totalDegree_polynomial_le_two_pow 0

/-- For a prime `p` with `2 ^ (c.size + 1) ≤ p`, the pair `(p, ⟨n, c⟩)` lies in `ModPIT` if and
only if `c` evaluates to `0` modulo `p` at every integer input vector. -/
theorem mem_ModPIT_iff_forall_eval_zero {p n : ℕ} (hp : p.Prime)
    (c : Circuit (arithSignature ℤ) n 1) (hs : 2 ^ (c.size + 1) ≤ p) :
    (p, (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)) ∈ ModPIT ↔
      ∀ x : Fin n → ℤ, ((c.eval (arithInterpretation ℤ) x 0 : ℤ) : ZMod p) = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [mem_ModPIT, and_iff_right hp, and_iff_right hs]
  refine ⟨fun h x => by rw [intCast_eval_eq_eval_map, h, map_zero], fun h => ?_⟩
  by_contra hne
  have hdeg : (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)).totalDegree <
      (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have hlt : 2 ^ c.size < 2 ^ (c.size + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
    exact (totalDegree_map_polynomial_le p c).trans_lt (hlt.trans_le hs)
  obtain ⟨y, -, hy⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hne hdeg
  have h0 := h fun i => ((y i).val : ℤ)
  rw [intCast_eval_eq_eval_map] at h0
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
  exact hy h0

/-! ### One-sided-error verifier for `ModPITᶜ` -/

/-- Single-trial verifier for `ModPITᶜ`, parameterized by a primality decider `isPrime`. It accepts
whenever `p` fails primality or `2 ^ (c.size + 1) ≤ p`, and otherwise samples `n` blocks of
`c.size + 1` bits and accepts when `c` evaluates to a nonzero residue modulo `p`. -/
private def modPITVerifier (isPrime : ℕ → Bool) :
    (ℕ × (Σ n, Circuit (arithSignature ℤ) n 1)) × List Bool → Bool
  | ((p, ⟨n, c⟩), r) =>
    let w := c.code.1.length + 1
    !(isPrime p && decide (2 ^ w ≤ p)) ||
      decide (1 ≤ (intModularOutputs p ((BitString.listRows n w r).map ofBits) c.code).headD 0)

private theorem computableInPolyTime_modPITVerifier {isPrime : ℕ → Bool}
    (hPrime : ComputableInPolyTime isPrime encNat encBool) :
    ComputableInPolyTime (modPITVerifier isPrime) (encProd encModPIT encBits) encBool := by
  let encIn := encProd encModPIT encBits
  have hinst : ComputableInPolyTime Prod.fst encIn encModPIT := .fst _ _
  have hcoins : ComputableInPolyTime Prod.snd encIn encBits := .snd _ _
  have hp := hinst.fst'
  have hview := (Circuit.computableInPolyTime_arity_code (σ := arithSignature ℤ)
    (ArithOp.encoding encIntBin) 1).comp hinst.snd'
  have hn := hview.fst'
  have hcode := hview.snd'
  have hw := unary_add' (length_list' hcode.fst') (.const 1)
  have hguard := bool_and' (hPrime.comp hp) (binary_le' (binary_pow' (.const 2) hw) hp)
  have hxs := (ComputableInPolyTime.map bitsToNat).comp (bitsRowsWithInput hn hw hcoins)
  have hout := listHeadDWithInput
    (computableInPolyTime_intModularOutputs.comp (hp.prod (hxs.prod hcode))) (.const 0)
  exact (bool_or' (bool_not.comp hguard) (binary_le' (.const 1) hout)).of_enc_eq
    fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl

/-- The `i`-th sampled grid coordinate in `Fin (2 ^ w)` read from a random bit list `r`. -/
private def sampleCoord (n w : ℕ) (r : List Bool) (i : Fin n) : Fin (2 ^ w) :=
  BitString.equivFin w (BitString.block (BitString.ofList (n * w) r) i)

/-- When `p` is prime and `2 ^ (c.size + 1) ≤ p`, the verifier accepts `r` exactly when the reduced
polynomial of `c` is nonzero at the sampled grid point. -/
private theorem modPITVerifier_eq_true_iff {isPrime : ℕ → Bool}
    {p n : ℕ} (hp : p.Prime) (hpt : isPrime p = true) (c : Circuit (arithSignature ℤ) n 1)
    (hs : 2 ^ (c.size + 1) ≤ p) (r : List Bool) :
    modPITVerifier isPrime ((p, ⟨n, c⟩), r) = true ↔
      MvPolynomial.eval (fun i => ((sampleCoord n (c.size + 1) r i).val : ZMod p))
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)) ≠ 0 := by
  have hne0 : NeZero p := ⟨hp.ne_zero⟩
  set w := c.size + 1
  have hrows : (BitString.listRows n w r).map ofBits =
      List.ofFn fun i => (((sampleCoord n w r i).val : ℤ) : ZMod p).val := by
    rw [BitString.listRows_eq_ofFn, List.map_ofFn]
    congr 1; funext i
    rw [Function.comp_apply, ofBits_ofFn, Int.cast_natCast,
      ZMod.val_natCast_of_lt ((sampleCoord n w r i).isLt.trans_le hs)]
    rfl
  unfold modPITVerifier
  dsimp only
  rw [Circuit.length_code_fst, show c.size + 1 = w from rfl]
  simp only [hpt, hs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq]
  change 1 ≤ (intModularOutputs p ((BitString.listRows n w r).map ofBits) c.code).headD 0 ↔ _
  rw [hrows, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero, List.headD_cons,
    intCast_eval_eq_eval_map]
  simp only [Int.cast_natCast, Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]

/-- At least half of the `n * (s + 1)`-bit strings hit a non-root of a nonzero polynomial of total
degree at most `2 ^ s` over a prime field `ZMod p` with `2 ^ (s + 1) ≤ p`. -/
private theorem two_pow_le_two_mul_card_nonzeros {p n s : ℕ} (hp : p.Prime)
    (hs : 2 ^ (s + 1) ≤ p) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ 2 ^ s) :
    2 ^ (n * (s + 1)) ≤ 2 * (Finset.univ.filter fun u : BitString (n * (s + 1)) =>
      MvPolynomial.eval (fun i => ((sampleCoord n (s + 1) (List.ofFn u) i).val : ZMod p))
        P ≠ 0).card := by
  have hfact : Fact p.Prime := ⟨hp⟩
  set w := s + 1
  let S : Finset (ZMod p) := (Finset.range (2 ^ w)).image (Nat.cast : ℕ → ZMod p)
  have hcast_inj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range (2 ^ w)) := by
    intro a ha b hb hab
    have ha' : a < p := (Finset.mem_range.mp ha).trans_le hs
    have hb' : b < p := (Finset.mem_range.mp hb).trans_le hs
    simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hab
  have hScard : S.card = 2 ^ w := by
    rw [Finset.card_image_of_injOn hcast_inj, Finset.card_range]
  have hsz := MvPolynomial.card_filter_eval_eq_zero_piFinset_mul_card_le hP hdeg S
  rw [hScard] at hsz
  let ex : BitString (n * w) ≃ (Fin n → Fin (2 ^ w)) :=
    BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.equivFin w)
  let emb : BitString (n * w) → Fin n → ZMod p := fun u i => ((ex u i).val : ZMod p)
  have hemb (u : BitString (n * w)) :
      (fun i => ((sampleCoord n w (List.ofFn u) i).val : ZMod p)) = emb u := by
    funext i
    simp [sampleCoord, emb, ex, BitString.ofList_ofFn]
  simp_rw [hemb]
  have hzero : (Finset.univ.filter fun u : BitString (n * w) =>
      MvPolynomial.eval (emb u) P = 0).card ≤
      ((Fintype.piFinset fun _ : Fin n => S).filter fun f =>
        MvPolynomial.eval f P = 0).card := by
    refine Finset.card_le_card_of_injOn emb (fun u hu => ?_) (fun u _ v _ huv => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, S, Finset.mem_image, Finset.mem_range] at hu ⊢
      exact ⟨fun i => ⟨(ex u i).val, (ex u i).isLt, rfl⟩, hu⟩
    · refine ex.injective (funext fun i => Fin.ext ?_)
      exact hcast_inj (Finset.mem_range.mpr (ex u i).isLt)
        (Finset.mem_range.mpr (ex v i).isLt) (congrFun huv i)
  have htot : (Finset.univ.filter fun u : BitString (n * w) =>
        MvPolynomial.eval (emb u) P = 0).card +
      (Finset.univ.filter fun u : BitString (n * w) =>
        MvPolynomial.eval (emb u) P ≠ 0).card = 2 ^ (n * w) := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [BitString]
  have hpow : (2 ^ w) ^ n = 2 ^ (n * w) := by rw [← pow_mul, mul_comm]
  have hw2 : 2 ^ w = 2 * 2 ^ s := by rw [show w = s + 1 from rfl, pow_succ']
  have hmul : 2 ^ s * (2 * (Finset.univ.filter fun u : BitString (n * w) =>
      MvPolynomial.eval (emb u) P = 0).card) ≤ 2 ^ s * 2 ^ (n * w) := by
    calc 2 ^ s * (2 * _) = _ * 2 ^ w := by rw [hw2]; ring
      _ ≤ _ * 2 ^ w := Nat.mul_le_mul_right _ hzero
      _ ≤ 2 ^ s * (2 ^ w) ^ n := hsz
      _ = 2 ^ s * 2 ^ (n * w) := by rw [hpow]
  have h2z := Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos s)
  omega

/-- Coin-length bound for `modPITVerifier`: `L * (L + 1)` bits on an encoded instance of length
`L`. -/
private noncomputable def modPITCoinPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.X + 1)

private theorem modPITVerifier_acceptCount_ge {isPrime : ℕ → Bool}
    (hPrime : ∀ m, m.Prime ↔ isPrime m = true)
    {q : ℕ × (Σ n, Circuit (arithSignature ℤ) n 1)} (hq : q ∉ ModPIT) :
    2 ^ modPITCoinPoly.eval (encModPIT q).length ≤
      2 * acceptCount (modPITVerifier isPrime) q (modPITCoinPoly.eval (encModPIT q).length) := by
  rcases q with ⟨p, ⟨n, c⟩⟩
  set L := (encModPIT (p, ⟨n, c⟩)).length
  set M := modPITCoinPoly.eval L
  by_cases hok : p.Prime ∧ 2 ^ (c.size + 1) ≤ p
  · obtain ⟨hp, hs⟩ := hok
    have hP : MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0) ≠ 0 :=
      fun h0 => hq ⟨hp, hs, h0⟩
    set w := c.size + 1
    have hcL : (encIntArithCircuit 1 ⟨n, c⟩).length ≤ L := by
      dsimp only [L, encModPIT]; enc_len
    have hn : n ≤ L :=
      (Circuit.le_length_encCircuit (σ := arithSignature ℤ) (ArithOp.encoding encIntBin)
        (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hcL
    have hsL : c.size ≤ L :=
      (Circuit.size_le_length_encCircuit (σ := arithSignature ℤ) (ArithOp.encoding encIntBin)
        (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)).trans hcL
    have hk : n * w ≤ M := by
      have hM : M = L * (L + 1) := by simp [M, modPITCoinPoly]
      rw [hM]
      exact Nat.mul_le_mul hn (Nat.add_le_add_right hsL 1)
    have htake (r : List Bool) :
        modPITVerifier isPrime ((p, ⟨n, c⟩), r.take (n * w)) =
          modPITVerifier isPrime ((p, ⟨n, c⟩), r) := by
      unfold modPITVerifier
      dsimp only
      rw [Circuit.length_code_fst, show c.size + 1 = w from rfl, BitString.listRows_eq_ofFn,
        BitString.listRows_eq_ofFn, BitString.ofList_take]
    have hacc : acceptCount (modPITVerifier isPrime) (p, ⟨n, c⟩) M =
        2 ^ (M - n * w) * (Finset.univ.filter fun u : BitString (n * w) =>
          modPITVerifier isPrime ((p, ⟨n, c⟩), List.ofFn u) = true).card := by
      unfold acceptCount
      rw [← BitString.card_filter_take hk fun s =>
        modPITVerifier isPrime ((p, ⟨n, c⟩), s) = true]
      exact congrArg Finset.card (Finset.filter_congr fun r _ => by rw [htake])
    have hcore := two_pow_le_two_mul_card_nonzeros hp hs hP (totalDegree_map_polynomial_le p c)
    have hcard_eq : (Finset.univ.filter fun u : BitString (n * w) =>
          modPITVerifier isPrime ((p, ⟨n, c⟩), List.ofFn u) = true).card =
        (Finset.univ.filter fun u : BitString (n * w) =>
          MvPolynomial.eval (fun i => ((sampleCoord n w (List.ofFn u) i).val : ZMod p))
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (c.polynomial 0)) ≠ 0).card :=
      congrArg Finset.card (Finset.filter_congr fun u _ =>
        modPITVerifier_eq_true_iff hp ((hPrime p).mp hp) c hs (List.ofFn u))
    rw [hacc, hcard_eq, ← Nat.pow_sub_mul_pow 2 hk, mul_left_comm]
    exact Nat.mul_le_mul_left _ hcore
  · have hfalse : (isPrime p && decide (2 ^ (c.size + 1) ≤ p)) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, ← hPrime p]
      exact hok
    have hacc : acceptCount (modPITVerifier isPrime) (p, ⟨n, c⟩) M = 2 ^ M := by
      have hall (r : List Bool) : modPITVerifier isPrime ((p, ⟨n, c⟩), r) = true := by
        unfold modPITVerifier
        dsimp only
        rw [Circuit.length_code_fst, hfalse]
        rfl
      simp [acceptCount, hall]
    rw [hacc]
    omega

/-- **Large-prime modular polynomial identity testing lies in `coRP`** ([Schwartz1980],
[Zippel1979], [AKS2004], [KabanetsImpagliazzo2004]): a single Schwartz–Zippel trial in `ZMod p`,
guarded by deterministic polynomial-time primality testing (`primes_mem_P`) and the threshold
`2 ^ (c.size + 1) ≤ p`, decides `ModPITᶜ` with one-sided error. -/
theorem ModPIT_mem_coRP : ModPIT ∈ coRP encModPIT := by
  obtain ⟨isPrime, hIsPrime, hPrimeIff⟩ := mem_P.mp primes_mem_P
  rw [mem_coRP]
  refine ⟨modPITCoinPoly, modPITVerifier isPrime,
    computableInPolyTime_modPITVerifier hIsPrime,
    fun q => ⟨fun hq => modPITVerifier_acceptCount_ge hPrimeIff hq, fun hq r => ?_⟩⟩
  rcases q with ⟨p, ⟨n, c⟩⟩
  have hmem : (p, (⟨n, c⟩ : Σ m, Circuit (arithSignature ℤ) m 1)) ∈ ModPIT := by simpa using hq
  obtain ⟨hp, hs, h0⟩ := hmem
  rw [← Bool.not_eq_true, modPITVerifier_eq_true_iff hp ((hPrimeIff p).mp hp) c hs, h0, map_zero,
    not_not]

/-! ### Raw bit-string image and `coRP` transfer -/

/-- A fixed non-member of `ModPIT` (modulus `0` is not prime), used as the fallback when decoding
malformed bit strings. -/
private def badModPIT : ℕ × (Σ n, Circuit (arithSignature ℤ) n 1) :=
  (0, ⟨0, Circuit.oneGate (σ := arithSignature ℤ) (ArithOp.const 0) Fin.elim0⟩)

private theorem badModPIT_notMem : badModPIT ∉ ModPIT :=
  fun h => Nat.not_prime_zero h.1

/-- Strict partial decoder for the underlying raw tuple `(p, (n, code))` of `encModPIT`. -/
private def rawModPITDecoder :
    PartialDecoder (encProd encNat (encProd encUnary encIntArithCode)) :=
  PartialDecoder.pair (.ofDecoder Decoder.nat)
    (PartialDecoder.pair (.ofDecoder Decoder.unary) partialDecoderIntCode)

/-- Decode a canonical `encModPIT` word, returning `badModPIT` on any malformed word or invalid
circuit code. -/
private def decodeModPITOrBad (w : List Bool) : ℕ × (Σ n, Circuit (arithSignature ℤ) n 1) :=
  match rawModPITDecoder.decode w with
  | none => badModPIT
  | some (p, (n, code)) =>
    match Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
    | some c => (p, ⟨n, c⟩)
    | none => badModPIT

private theorem computableInPolyTime_decodeModPITOrBad :
    ComputableInPolyTime decodeModPITOrBad encBits encModPIT := by
  let encRaw := encProd encNat (encProd encUnary encIntArithCode)
  let badRaw : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) :=
    (0, (0, (Circuit.oneGate (σ := arithSignature ℤ) (n := 0) (ArithOp.const 0) Fin.elim0).code))
  have hraw : ComputableInPolyTime Prod.snd (encProd encBits encRaw) encRaw := .snd _ _
  have hnc := hraw.snd'
  have hok : ComputableInPolyTime
      (fun x => decide ((Circuit.ofCode (σ := arithSignature ℤ)
        (Prod.fst (Prod.snd x.2)) 1 (Prod.snd (Prod.snd x.2))).isSome = true))
      (encProd encBits encRaw) encBool :=
    (Arithmetic.computableInPolyTime_isSome_ofCode hnc.fst' (.const 1) hnc.snd').of_enc_eq
      fun _ => by simp
  have hstep : ComputableInPolyTime
      (fun w => (rawModPITDecoder.decode w).elim badRaw fun r =>
        if (Circuit.ofCode (σ := arithSignature ℤ)
            (Prod.fst (Prod.snd r)) 1 (Prod.snd (Prod.snd r))).isSome = true
        then r else badRaw)
      encBits (encProd encNat (encProd encUnary encIntArithCode)) :=
    rawModPITDecoder.computable.optionElimWithInput (.const badRaw)
      (ComputableInPolyTime.ite_decide hok hraw (.const badRaw))
  refine hstep.of_enc_eq fun w => ?_
  cases hd : rawModPITDecoder.decode w with
  | none =>
    simp [decodeModPITOrBad, hd, badModPIT, badRaw, encModPIT, Circuit.encCircuit_apply]
  | some r =>
    rcases r with ⟨p, n, code⟩
    cases hof : Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
    | none =>
      simp [decodeModPITOrBad, hd, hof, badModPIT, badRaw, encModPIT, Circuit.encCircuit_apply]
    | some c =>
      simp [decodeModPITOrBad, hd, hof, encModPIT, Circuit.encCircuit_apply,
        Circuit.code_of_ofCode_eq_some hof]

private theorem polyTimeReducible_image_ModPIT :
    PolyTimeReducible encBits encModPIT (encModPIT '' ModPIT) ModPIT := by
  refine ⟨decodeModPITOrBad, computableInPolyTime_decodeModPITOrBad, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p, ⟨n, c⟩⟩, hmem, rfl⟩
    have hd : rawModPITDecoder.decode (encModPIT (p, ⟨n, c⟩)) = some (p, (n, c.code)) :=
      (rawModPITDecoder.decode_eq_some_iff _ _).mpr
        (by simp [encModPIT, Circuit.encCircuit_apply])
    rw [decodeModPITOrBad, hd]
    dsimp only
    rw [Circuit.ofCode_code]
    exact hmem
  · intro hmem
    cases hd : rawModPITDecoder.decode w with
    | none =>
      simp only [decodeModPITOrBad, hd] at hmem
      exact (badModPIT_notMem hmem).elim
    | some r =>
      rcases r with ⟨p, n, code⟩
      cases hof : Circuit.ofCode (σ := arithSignature ℤ) n 1 code with
      | none =>
        simp only [decodeModPITOrBad, hd, hof] at hmem
        exact (badModPIT_notMem hmem).elim
      | some c =>
        simp only [decodeModPITOrBad, hd, hof] at hmem
        refine ⟨(p, ⟨n, c⟩), hmem, ?_⟩
        have hw := (rawModPITDecoder.decode_eq_some_iff w (p, (n, code))).mp hd
        simpa [encModPIT, Circuit.encCircuit_apply, Circuit.code_of_ofCode_eq_some hof] using hw

/-- **Encoded large-prime modular PIT as a raw bit-string language lies in `coRP encBits`**
([Schwartz1980], [Zippel1979], [AKS2004], [KabanetsImpagliazzo2004]), reducing malformed words to a
fixed non-member with modulus `0` and applying `ModPIT_mem_coRP`. -/
theorem image_ModPIT_mem_coRP : encModPIT '' ModPIT ∈ coRP encBits :=
  polyTimeReducible_image_ModPIT.mem_coRP ModPIT_mem_coRP

/-- `ModPIT` reduces in polynomial time to its raw bit-string image `encModPIT '' ModPIT` along
the encoding `encModPIT`. -/
theorem polyTimeReducible_ModPIT_image :
    PolyTimeReducible encModPIT encBits ModPIT (encModPIT '' ModPIT) :=
  ⟨encModPIT, ComputableInPolyTime.of_eq fun _ => rfl,
    fun _ => encModPIT.injective.mem_set_image.symm⟩

/-- **Derandomizing `coRP` on bit strings places `ModPIT` in `P`**: if
`coRP encBits ⊆ P encBits` (in particular if `BPP encBits = P encBits`), then large-prime modular
polynomial identity testing lies in `P encModPIT`. -/
theorem ModPIT_mem_P_of_coRP_subset_P (h : coRP encBits ⊆ P encBits) :
    ModPIT ∈ P encModPIT :=
  polyTimeReducible_ModPIT_image.mem_P (h image_ModPIT_mem_coRP)

end Cslib.Circuits.Arithmetic
