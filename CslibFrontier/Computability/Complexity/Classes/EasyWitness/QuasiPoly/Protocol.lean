/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ProtocolSemantics
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Data.Fin.Tuple.Take

/-!
# The Merlin–Arthur protocol of Murray and Williams, Theorem 3.1

For a structured language `K` (`Cslib.Complexity.EasyWitness.QuasiPoly.Structured`: the
properties of the language of [MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses,
after [Santhanam2009]) this file builds the Merlin–Arthur protocol with advice of
[MurrayWilliams2018], Theorem 3.1, as a `QPMA` (the private `Protocol.Data.qpma`), and combines
it with the hardness argument (`eventually_lt_or_lt_of_le`) and the padded diagonal language
(`exists_padded_PSPACE_eventually_lt`).

The advice at length `n` is the largest `ℓ ≤ s₂ n` such that `K` at length `ℓ` has a circuit of at
most `s₁ n` gates, in binary; Merlin sends the framed code of such a circuit, padded to a fixed
length, and Arthur (`Protocol.arthur`) runs the checker of `K` on it. At length `n` the language
of the protocol is `K` on the stripped words when the advice is below `s₂ n`, and the diagonal
language when the advice is `s₂ n`.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_QPMA_almost_everywhere_hard_of_structured`:
  for a structured `K` and every exponent `κ`, a protocol, with advice, whose language needs more
  than `2 ^ (C (log₂ n + 1) ^ κ)` gates at length `n` or the same bound at length `s₂ n`, for every
  `C` and all large `n`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorems 2.2, 2.3 and 3.1
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
-/

open Turing.MultiTapeTM Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Finset Filter

namespace Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

/-- The data of the protocol for a structured language `K`: a polynomial-time reduction `f` to `K`
with a polynomial bound on its output length (at the exponent `c`), and a checker `chk` of `K`
with a polynomial bound `2 ^ d * (x + 1) ^ d` on the number `q x` of its coins. -/
private structure Data (K : Language Bool) where
  /-- The language is structured. -/
  hK : Structured K
  /-- The polynomial-time many-one reduction to `K`. -/
  f : List Bool → List Bool
  /-- The exponent of the padding. -/
  r : ℕ
  /-- The exponent of the padding is not zero. -/
  hr : r ≠ 0
  /-- The exponent of the length bound of the reduction. -/
  c : ℕ
  /-- The exponent of the bound on the number of coins. -/
  d : ℕ
  /-- The number of coins of the checker. -/
  q : Polynomial ℕ
  /-- The checker. -/
  chk : List Bool × List Bool × List Bool → Bool
  /-- The reduction is polynomial-time. -/
  f_poly : ComputableInPolyTime f encBits encBits
  /-- The reduction of a padded instance is shorter than `instBound r c n`. -/
  f_len : ∀ x : List Bool, 2 ≤ x.length →
    (f (x ++ List.replicate (padLen r x.length) true)).length ≤ instBound r c x.length
  /-- The checker is polynomial-time. -/
  chk_poly : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool
  /-- The number of coins is polynomially bounded. -/
  q_le : ∀ x, q.eval x ≤ 2 ^ d * (x + 1) ^ d
  /-- Completeness of the checker. -/
  complete : ∀ (y : List Bool) (C : Circuit signature y.length 1),
    C.Computes interpretation (single (K.slice y.length)) → y ∈ K →
      ∀ ρ : BitString (q.eval y.length), chk (y, evalPrefix C, List.ofFn ρ) = true
  /-- Soundness of the checker. -/
  sound : ∀ y, y ∉ K → ∀ w : List Bool,
    3 * #{ρ : BitString (q.eval y.length) | chk (y, w, List.ofFn ρ) = true} ≤
      2 ^ q.eval y.length

variable {K : Language Bool} (D : Data K)

/-- The advice at length `n`: the largest `ℓ ≤ advBound n` such that `K` at length `ℓ` has a
circuit of at most `gateBound n` gates. -/
private noncomputable def Data.advNum (n : ℕ) : ℕ :=
  adviceLength K (gateBound D.r D.c n) (advBound D.r D.c n)

/-- The advice is at most `instBound r c n`, at `n ≥ 2`. -/
private theorem Data.advNum_le {n : ℕ} (hn : 2 ≤ n) : D.advNum n ≤ instBound D.r D.c n :=
  advBound_of_two_le hn ▸ adviceLength_le _ _ _

/-- **The circuit of the advice.** At the advice length, `K` has a circuit of at most
`gateBound r c n` gates. -/
private theorem Data.exists_circuit (n : ℕ) :
    ∃ C : Circuit signature (D.advNum n) 1,
      C.Computes interpretation (single (K.slice (D.advNum n))) ∧ C.size ≤ gateBound D.r D.c n := by
  have h0 : complexity interpretation (single (K.slice 0)) ≤ gateBound D.r D.c n := by
    have : K.slice 0 = fun _ => true := by
      funext x
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      simpa using D.hK.nil_mem
    rw [this, complexity_const]
    unfold gateBound
    omega
  exact complexity_le_iff.mp (Nat.findGreatest_spec
    (P := fun ℓ => complexity interpretation (single (K.slice ℓ)) ≤ gateBound D.r D.c n)
    (Nat.zero_le (advBound D.r D.c n)) h0)

/-- Arthur rejects instances shorter than `2`. -/
private theorem arthur_eq_false_of_lt (f : List Bool → List Bool) (r c d : ℕ) (q : Polynomial ℕ)
    (chk : List Bool × List Bool × List Bool → Bool) {x : List Bool} (hn : x.length < 2)
    (adv π ρ : List Bool) : arthur f r c d q chk ⟨x, adv, π, ρ⟩ = false := by
  simp [arthur, passes, hn]

/-- **Soundness at the advice length.** If the instance is well formed and not in `K`, every proof
is accepted on at most a third of the coin strings. -/
private theorem Data.card_le {x : List Bool} (hn : 2 ≤ x.length)
    (hv : semValid D.r D.c x (D.advNum x.length))
    (hz : semInst D.f D.r D.c x (D.advNum x.length) ∉ K)
    (π : BitString (proofLen D.r D.c x.length)) :
    3 * #{ρ : BitString (coinLen D.r D.c D.d x.length) |
      arthur D.f D.r D.c D.d D.q D.chk
        ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ = true} ≤
      2 ^ coinLen D.r D.c D.d x.length := by
  have ha := D.advNum_le hn
  have hlen := semInst_length D.f D.r D.c (D.f_len x hn) hv
  have hm : D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length ≤
      coinLen D.r D.c D.d x.length :=
    eval_le_coinLen D.q D.q_le hn (by rw [hlen]; exact ha)
  have hsum : ∀ ρ : BitString (coinLen D.r D.c D.d x.length),
      arthur D.f D.r D.c D.d D.q D.chk ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ =
        D.chk (semInst D.f D.r D.c x (D.advNum x.length),
          delimit (undelimit (List.ofFn π)),
          (List.ofFn ρ).take (D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length)) := by
    intro ρ
    rw [arthur_eq D.f D.r D.c D.d D.q D.chk D.hr hn (by simp) (by simp) ha]
    simp [hv]
  simp only [hsum]
  rw [BitString.card_filter_take hm (fun l => D.chk (semInst D.f D.r D.c x (D.advNum x.length),
    delimit (undelimit (List.ofFn π)), l) = true)]
  have hs := D.sound _ hz (delimit (undelimit (List.ofFn π)))
  calc 3 * (2 ^ (coinLen D.r D.c D.d x.length -
        D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length) * _)
      = 2 ^ (coinLen D.r D.c D.d x.length -
        D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length) * (3 * _) := by ring
    _ ≤ 2 ^ (coinLen D.r D.c D.d x.length -
        D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length) *
        2 ^ D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length :=
        Nat.mul_le_mul_left _ hs
    _ = 2 ^ coinLen D.r D.c D.d x.length := by rw [← pow_add, Nat.sub_add_cancel hm]

/-- **Completeness at the advice length.** If the instance is well formed and in `K`, some proof is
accepted on every coin string: the framed code of a circuit for `K` at the advice length, padded.
-/
private theorem Data.exists_accepting {x : List Bool} (hn : 2 ≤ x.length)
    (hv : semValid D.r D.c x (D.advNum x.length))
    (hz : semInst D.f D.r D.c x (D.advNum x.length) ∈ K) :
    ∃ π : BitString (proofLen D.r D.c x.length), ∀ ρ : BitString (coinLen D.r D.c D.d x.length),
      arthur D.f D.r D.c D.d D.q D.chk
        ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ = true := by
  have ha := D.advNum_le hn
  have hlen := semInst_length D.f D.r D.c (D.f_len x hn) hv
  obtain ⟨C, hC, hsize⟩ := D.exists_circuit x.length
  have hpre : (evalPrefix C).length ≤ proofLen D.r D.c x.length :=
    (length_evalPrefix_le C).trans (length_evalPrefix_le_proofLen D.hr hn ha hsize)
  have hπlen : (evalPrefix C ++ List.replicate (proofLen D.r D.c x.length - (evalPrefix C).length)
      false).length = proofLen D.r D.c x.length := by simp; omega
  obtain ⟨π, hπ⟩ : ∃ π : BitString (proofLen D.r D.c x.length), List.ofFn π =
      evalPrefix C ++ List.replicate (proofLen D.r D.c x.length - (evalPrefix C).length) false :=
    ⟨BitString.ofList _ _, BitString.ofFn_ofList hπlen⟩
  have hm : D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length ≤
      coinLen D.r D.c D.d x.length :=
    eval_le_coinLen D.q D.q_le hn (by rw [hlen]; exact ha)
  have key : ∀ (m : ℕ) (C : Circuit signature m 1) (z : List Bool), z.length = m →
      C.Computes interpretation (single (K.slice m)) → z ∈ K →
      ∀ ρ : BitString (D.q.eval z.length), D.chk (z, evalPrefix C, List.ofFn ρ) = true := by
    intro m C z hz hC hzK
    subst hz
    exact D.complete z C hC hzK
  refine ⟨π, fun ρ => ?_⟩
  rw [arthur_eq D.f D.r D.c D.d D.q D.chk D.hr hn (by simp) (by simp) ha]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : BitString
      (D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length),
      List.ofFn ρ' = (List.ofFn ρ).take
        (D.q.eval (semInst D.f D.r D.c x (D.advNum x.length)).length) :=
    ⟨Fin.take _ hm ρ, Fin.ofFn_take_eq_take_ofFn hm ρ⟩
  have hframe : evalPrefix C = delimit (encProd (encList encGate) encNat
      (C.code.1, (C.outputs 0).toNat)) := rfl
  have hw : delimit (undelimit (List.ofFn π)) = evalPrefix C := by
    rw [hπ, hframe, undelimit_delimit_append]
  rw [hw, ← hρ']
  simp only [hv, decide_true, Bool.true_and]
  exact key _ C _ hlen hC hz ρ'

/-- **The protocol of [MurrayWilliams2018], Theorem 3.1**, as a `QPMA`. The advice is the binary
form of `advNum` at lengths `n ≥ 2` and empty below; the proofs and the coins have the lengths
`proofLen` and `coinLen`; Arthur is `arthur`. -/
private noncomputable def Data.qpma : QPMA where
  advice n := if n < 2 then [] else (D.advNum n).bits
  proofLen := proofLen D.r D.c
  coinLen := coinLen D.r D.c D.d
  arthur := arthur D.f D.r D.c D.d D.q D.chk
  k := qpmaExp D.r D.c D.d
  arthur_polyTime := arthur_polyTime D.f_poly D.r D.c D.d D.q D.chk_poly
  proofLen_polyTime := proofLen_polyTime D.r D.c
  coinLen_polyTime := coinLen_polyTime D.r D.c D.d
  advice_le n := by
    by_cases hn : n < 2
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact length_bits_le D.hr (not_lt.mp hn) (D.advNum_le (not_lt.mp hn))
  len_le n := proofLen_add_coinLen_le D.hr D.c D.d n
  promise x hx π := by
    by_cases hn : x.length < 2
    · have : ∀ ρ : BitString (coinLen D.r D.c D.d x.length),
          arthur D.f D.r D.c D.d D.q D.chk
            ⟨x, (if x.length < 2 then [] else (D.advNum x.length).bits), List.ofFn π,
              List.ofFn ρ⟩ ≠ true := fun ρ => by
        rw [arthur_eq_false_of_lt _ _ _ _ _ _ hn]
        simp
      rw [Finset.filter_false_of_mem fun ρ _ => this ρ]
      simp
    · have hn2 : 2 ≤ x.length := not_lt.mp hn
      simp only [hn, ↓reduceIte]
      by_cases hv : semValid D.r D.c x (D.advNum x.length)
      · have hz : semInst D.f D.r D.c x (D.advNum x.length) ∉ K := fun hz => hx (by
          obtain ⟨π', hπ'⟩ := D.exists_accepting hn2 hv hz
          refine ⟨π', fun ρ => ?_⟩
          simpa [hn] using hπ' ρ)
        exact D.card_le hn2 hv hz π
      · have : ∀ ρ : BitString (coinLen D.r D.c D.d x.length),
            arthur D.f D.r D.c D.d D.q D.chk
              ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ ≠ true := fun ρ => by
          rw [arthur_eq D.f D.r D.c D.d D.q D.chk D.hr hn2 (by simp) (by simp) (D.advNum_le hn2)]
          simp [hv]
        rw [Finset.filter_false_of_mem fun ρ _ => this ρ]
        simp

/-- Membership in the language of the protocol at an instance of length `n ≥ 2`. -/
private theorem Data.mem_qpma_language_unfold {x : List Bool} (hn : 2 ≤ x.length) :
    x ∈ D.qpma.language ↔ ∃ π : BitString (proofLen D.r D.c x.length),
      ∀ ρ : BitString (coinLen D.r D.c D.d x.length),
        arthur D.f D.r D.c D.d D.q D.chk
          ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ = true := by
  have hn' : ¬ x.length < 2 := not_lt.mpr hn
  have h := D.qpma.mem_language_iff x
  simp only [Data.qpma, hn', ↓reduceIte] at h
  exact h

/-- **The language of the protocol** at lengths `n ≥ 2`: the instance is well formed (the advice
is the largest, or the stripped word fits in it) and the instance of `K` that Arthur builds is in
`K`. -/
private theorem Data.mem_qpma_language_iff {x : List Bool} (hn : 2 ≤ x.length) :
    x ∈ D.qpma.language ↔ semValid D.r D.c x (D.advNum x.length) ∧
      semInst D.f D.r D.c x (D.advNum x.length) ∈ K := by
  rw [D.mem_qpma_language_unfold hn]
  constructor
  · rintro ⟨π, hπ⟩
    have hv : semValid D.r D.c x (D.advNum x.length) := by
      by_contra hv
      have h := hπ (fun _ => false)
      rw [arthur_eq D.f D.r D.c D.d D.q D.chk D.hr hn (by simp) (by simp) (D.advNum_le hn)] at h
      simp [hv] at h
    refine ⟨hv, ?_⟩
    by_contra hz
    have h := D.card_le hn hv hz π
    have hall : #{ρ : BitString (coinLen D.r D.c D.d x.length) |
        arthur D.f D.r D.c D.d D.q D.chk
          ⟨x, (D.advNum x.length).bits, List.ofFn π, List.ofFn ρ⟩ = true} =
        2 ^ coinLen D.r D.c D.d x.length := by
      rw [Finset.filter_true_of_mem fun ρ _ => hπ ρ]
      simp
    rw [hall] at h
    have := Nat.two_pow_pos (coinLen D.r D.c D.d x.length)
    omega
  · rintro ⟨hv, hz⟩
    exact D.exists_accepting hn hv hz

end Cslib.Complexity.EasyWitness.QuasiPoly.Protocol

namespace Cslib.Complexity.EasyWitness.QuasiPoly

open Protocol

/-- **An intermediate step toward [MurrayWilliams2018], Theorem 3.1**, with [Santhanam2009]. This
is not the unconditional theorem: it assumes that `K` is `Structured` (the properties of the
language of their Theorem 2.2 that the proof uses; discharging this for the anchored language is
tracked in #889) and it fixes the quasi-polynomial parameters. For a structured language `K` and
every exponent `κ` there are a `QPMA` protocol `M` and a length map `s₂` with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k`, such that for every constant `C` and all large `n`, the slice of
the language of `M` at length `n` needs more than `2 ^ (C (log₂ n + 1) ^ κ)` gates, or its slice at
length `s₂ n` needs more than `2 ^ (C (log₂ (s₂ n) + 1) ^ κ)` gates. The case `κ = 1` is a bound
above every polynomial.

The parameters are those of `Cslib.Complexity.EasyWitness.QuasiPoly.Protocol` at the padding
exponent `κ + 2` (`s₁ = gateBound (κ + 2) c`, `s₂ = advBound (κ + 2) c`, with `c` from the
reduction to `K`). The protocol is a `QPMA`: Arthur is polynomial-time in his whole input, whose
proofs and coins have quasi-polynomial length, with the binary digits of a number at most `s₂ n`
as advice; it is not the `O(s₁(n) ^ 2 s₂(n) ^ d₃)`-time protocol with `2 log s₂(n)` bits of advice
of the theorem. -/
public theorem exists_QPMA_almost_everywhere_hard_of_structured {K : Language Bool}
    (hK : Structured K) (κ : ℕ) :
    ∃ (M : QPMA) (s₂ : ℕ → ℕ) (k : ℕ),
      (∀ n, n ≤ s₂ n ∧ s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k) ∧
      ∀ C : ℕ, ∀ᶠ n in atTop,
        2 ^ (C * (Nat.log 2 n + 1) ^ κ) <
          complexity interpretation (single (M.language.slice n)) ∨
        2 ^ (C * (Nat.log 2 (s₂ n) + 1) ^ κ) <
          complexity interpretation (single (M.language.slice (s₂ n))) := by
  have hr : κ + 2 ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨A, hA, hdiag⟩ := exists_padded_PSPACE_eventually_lt hr
  obtain ⟨f, hf, hfK⟩ := hK.hard encBits A hA
  obtain ⟨q, chk, hchk, hcomp, hsound⟩ := hK.check
  obtain ⟨C₀, D₀, hlen⟩ := hf.polyBounded_length.exists_le
  obtain ⟨Cq, Dq, hq⟩ := Cslib.polynomiallyBounded_iff_le.mp
    (Cslib.PolynomiallyBounded.polynomial_eval q)
  let D : Data K :=
    { hK := hK, f := f, r := κ + 2, hr := hr, c := C₀ + 2 * D₀, d := Cq + Dq, q := q, chk := chk
      f_poly := hf, chk_poly := hchk, complete := hcomp, sound := hsound
      f_len := fun x _ => length_le_instBound hr (m := x.length + padLen (κ + 2) x.length)
        (by simp) (by simpa using hlen (x ++ List.replicate (padLen (κ + 2) x.length) true))
      q_le := fun x => by
        refine (hq x).trans ?_
        calc Cq * (x + 1) ^ Dq ≤ 2 ^ Cq * (x + 1) ^ Dq :=
              Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
          _ ≤ 2 ^ (Cq + Dq) * (x + 1) ^ (Cq + Dq) :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
                (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)) }
  let Ld : Language Bool := {y | y ++ List.replicate (padLen (κ + 2) y.length) true ∈ A}
  have hbr₁ : ∀ᶠ n in atTop,
      adviceLength K (gateBound D.r D.c n) (advBound D.r D.c n) = advBound D.r D.c n →
      ∀ y : List Bool, y.length = n → (y ∈ D.qpma.language ↔ y ∈ Ld) := by
    filter_upwards [eventually_ge_atTop 2] with n h2 hn y hy
    subst hy
    have hadv : D.advNum y.length = instBound D.r D.c y.length :=
      (advBound_of_two_le h2) ▸ hn
    rw [D.mem_qpma_language_iff h2, semInst_mem D.hK]
    simp only [semValid, hadv, ↓reduceIte, true_or, true_and]
    exact (hfK _).symm
  have hbr₂ : ∀ᶠ n in atTop,
      adviceLength K (gateBound D.r D.c n) (advBound D.r D.c n) < advBound D.r D.c n →
      ∀ y : List Bool, y.length = n →
        (y ∈ D.qpma.language ↔ (y.dropWhile (· = true)).length ≤
          adviceLength K (gateBound D.r D.c n) (advBound D.r D.c n) ∧ y ∈ K) := by
    filter_upwards [eventually_ge_atTop 2] with n h2 hn y hy
    subst hy
    have hlt : D.advNum y.length < instBound D.r D.c y.length :=
      (advBound_of_two_le h2) ▸ hn
    rw [D.mem_qpma_language_iff h2, semInst_mem D.hK]
    simp only [semValid, hlt.ne, ↓reduceIte, false_or]
    exact Iff.rfl
  exact ⟨D.qpma, advBound D.r D.c, qpmaExp D.r D.c D.d,
    fun n => ⟨le_advBound D.hr D.c n, advBound_le D.hr D.c D.d n⟩, fun C =>
    eventually_lt_or_lt_of_le hK (s := padLen (κ + 2)) (s₁ := gateBound D.r D.c)
      (s₂ := advBound D.r D.c) (t := fun n => 2 ^ (C * (Nat.log 2 n + 1) ^ κ))
      hdiag hbr₁ hbr₂ (le_advBound D.hr D.c)
      (eventually_mul_pow_le_gateBound (r := κ + 2) (Nat.le_add_left 2 κ) D.c) (fun n => le_rfl)
      (eventually_two_pow_le_padLen (Nat.lt_add_of_pos_right (by norm_num)) C)⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
