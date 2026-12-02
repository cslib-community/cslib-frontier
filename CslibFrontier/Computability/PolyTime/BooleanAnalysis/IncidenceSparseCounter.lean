/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceCountCertificate
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkCorrect
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Foundations.Data.Nat.SqrtLog

/-!
# The high-incidence branching counter of Lemma D.2

The preprocessing branches on the high-incidence variables. Each reduced branch is solved
by the certified index loop of tensor contractions. Clipping the branch result at the
number of assignments gives the streaming machine an unconditional bound on its accumulator.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.boundedIncidenceCount` bounds
  the modular counter by the number of assignments before it is passed to the branching fold.

## Main results

* `Cslib.Complexity.SubexponentialSAT.IncidenceBranching.exists_sparseIncidenceCounter`
  counts every normalized sparse system with the sharp time bound and polynomial workspace,
  using exhaustive evaluation below a fixed threshold.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.IncidenceBranching

open Cslib.Circuits.Frontier.IncidenceNetwork Cslib.GenericRAM Turing.MultiTapeTM
open ComputableInPolyTime

/-- The incidence-network result on a branch, capped by the number of assignments so that
the streaming fold can bound all intermediate values on arbitrary encodings. -/
@[expose] noncomputable def boundedIncidenceCount (k n : ℕ) (sys : List (List (List ℕ))) : ℕ :=
  min (incidenceCount (degreeCap k n sys.length, n, sys)) (2 ^ n)

/-- The high-incidence solver counts the common zeros of the original sparse system. -/
theorem count_boundedIncidenceCount_eq_rootCount {k c n : ℕ} {sys : List (List (List ℕ))}
    (h : IsSparseSystem k c n sys) (hn : 5 ≤ n) (hk : 2 ^ ((c + 1) * k) ≤ n) :
    count (boundedIncidenceCount k) n sys = HeavyBranchFold.rootCount n sys := by
  apply count_eq_rootCount h.vars_lt
  intro n' sys' hb
  obtain ⟨h', hr⟩ := isSparseBranch_of_isReducedBranch h hn hk hb
  rw [boundedIncidenceCount,
    incidenceCount_eq_rootCount k (degreeCap k n' sys'.length) _ (by omega : 1 ≤ n') sys'
    h'.canonical h'.vars_lt h'.degree_le (Nat.mul_le_mul_right _ (le_max_right 1 k))]
  exact min_eq_left (HeavyBranchFold.rootCount_le_two_pow ..)

/-- Clipping the result of the modular loop adds a polynomial overhead in the branch input
length to each resource. -/
private theorem exists_boundedIncidence_certificate (k : ℕ)
    (cs : NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
        incidenceCount (degreeCap k p.1 p.2.length, p.1, p.2))
      (encProd encUnary encSparseSystem) encNat) :
    ∃ (cs' : NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
        boundedIncidenceCount k p.1 p.2) (encProd encUnary encSparseSystem) encNat) (a : ℕ),
      ∀ p, let L := (encProd encUnary encSparseSystem p).length
        cs'.time p ≤ cs.time p + a * (L + 1) ^ a ∧
        cs'.space p ≤ cs.space p + a * (L + 1) ^ a := by
  let input := encProd encUnary encSparseSystem
  let L (p : ℕ × List (List (List ℕ))) := (input p).length
  let f (p : ℕ × List (List (List ℕ))) := incidenceCount (degreeCap k p.1 p.2.length, p.1, p.2)
  have hpow := binary_two_pow.comp (fst encUnary encSparseSystem)
  have hmin := binary_min' (fst encNat encNat) (snd encNat encNat)
  let c₀ := NativeCertificate.ofPolyTime hpow
  let c₁ := NativeCertificate.ofPolyTime hmin
  obtain ⟨p, hp, mp, bp⟩ := exists_mono_poly_cert hmin
  have hb (x) : (encProd encNat encNat (f x, 2 ^ x.1)).length ≤ 4 * (L x + 1) + 3 := by
    have hf := length_encNat_le_of_le_two_pow (incidenceCount_lt (degreeCap k x.1 x.2.length)
      x.1 x.2).le
    simp only [L, input, f, length_encProd, encUnary_apply, List.length_replicate,
      length_encNat_two_pow]
    omega
  have h₀ := NativeCertificate.ofPolyTime_isPolynomial hpow
  have hpre : PolyBounded L (fun x => c₀.time x + c₀.space x + p (4 * (L x + 1) + 3)) := by
    apply (h₀.1.add h₀.2).add
    exact PolyBounded.of_polynomiallyBounded_comp hp (by growth_poly)
  obtain ⟨a, ha⟩ := hpre.exists_le_succ_pow
  refine ⟨(c₁.comp (cs.prod c₀)).congr (fun _ => rfl), a, fun x => ?_⟩
  have h₁ := bp (f x, 2 ^ x.1)
  have h₂ := mp (hb x)
  have hB := ha a le_rfl x
  change cs.time x + c₀.time x + c₁.time (f x, 2 ^ x.1) ≤ _ ∧
    cs.space x + c₀.space x + c₁.space (f x, 2 ^ x.1) ≤ _
  dsimp only [c₀, c₁, L, input, Function.comp_apply] at *
  omega

private theorem branch_exponent_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hnm : n ≤ 2 * m) (a : ℕ) :
    a * sizeParam m / (Nat.log 2 m).sqrt ≤ (2 * a) * sizeParam n / (Nat.log 2 n).sqrt := by
  have hr := Nat.one_le_sqrt_log_two hm
  have hlog := Nat.log_mono_right (show n ≤ m * 2 by omega) (b := 2)
  rw [Nat.log_mul_base one_lt_two (by omega)] at hlog
  have hsqrt : (Nat.log 2 n).sqrt ≤ 2 * (Nat.log 2 m).sqrt := by
    have := (Nat.sqrt_le_sqrt hlog).trans (Nat.sqrt_succ_le_succ_sqrt _)
    omega
  have hsize : sizeParam m ≤ sizeParam n := Nat.mul_le_mul hmn
    (Nat.clog_mono_right 2 (Nat.clog_mono_right 2 hmn))
  apply (Nat.le_div_iff_mul_le (Nat.one_le_sqrt_log_two (by omega))).mpr
  calc
    _ ≤ a * sizeParam m / (Nat.log 2 m).sqrt * (2 * (Nat.log 2 m).sqrt) :=
      Nat.mul_le_mul_left _ hsqrt
    _ = 2 * (a * sizeParam m / (Nat.log 2 m).sqrt * (Nat.log 2 m).sqrt) := by ring
    _ ≤ 2 * (a * sizeParam m) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ ≤ 2 * a * sizeParam n := by rw [Nat.mul_assoc]; gcongr

/-- The native counter after high-incidence branching meets the time and space bounds of
Lemma D.2 on all sufficiently large normalized sparse systems, including those with
high-incidence variables before the branching. -/
theorem exists_sparseIncidenceCount_certificate (k c : ℕ) :
    ∃ (cs : NativeCertificate (fun p : ℕ × List (List (List ℕ)) =>
          count (boundedIncidenceCount k) p.1 p.2) (encProd encUnary encSparseSystem) encNat)
        (A n₀ : ℕ), ∀ n ≥ n₀, ∀ sys, IsSparseSystem k c n sys →
      let X := (encProd encUnary encSparseSystem (n, sys)).length + 1
      count (boundedIncidenceCount k) n sys = HeavyBranchFold.rootCount n sys ∧
        cs.time (n, sys) ≤ A * X ^ A * 2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt) ∧
        cs.space (n, sys) ≤ A * X ^ A := by
  obtain ⟨c₀, a, n₁, hc₀⟩ := exists_incidenceCount_certificate k (2 * c + 4)
  obtain ⟨c₁, b, hc₁⟩ := exists_boundedIncidence_certificate k c₀
  obtain ⟨d, hd⟩ := exists_count_certificate
  obtain ⟨cs, hcs⟩ := hd _ c₁ (fun _ _ => min_le_right ..)
  let A := d + a + b + 2 * a + 3
  refine ⟨cs, A, max (2 ^ ((c + 1) * k)) (max (2 * n₁) 8), fun n hn sys h => ?_⟩
  have hn₈ : 8 ≤ n := by omega
  have hk : 2 ^ ((c + 1) * k) ≤ n := by omega
  refine ⟨count_boundedIncidenceCount_eq_rootCount h (by omega) hk, ?_⟩
  let X := (encProd encUnary encSparseSystem (n, sys)).length + 1
  let s := sizeParam n
  let r := (Nat.log 2 n).sqrt
  let B := 2 ^ ((2 * a) * s / r)
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have hX : 0 < X := Nat.succ_pos _
  have hbase := fun (e : ℕ) (he : e ≤ A) => Nat.pow_le_pow_right hX he
  have hab : a ≤ A := by dsimp [A]; omega
  have hbb : b ≤ A := by dsimp [A]; omega
  have hdb : d ≤ A := by dsimp [A]; omega
  obtain ⟨ht, hs⟩ := hcs n sys ((a + b) * X ^ A * B) ((a + b) * X ^ A) (by
    intro m q hb
    obtain ⟨hq, hnm⟩ := isSparseBranch_of_isReducedBranch h (by omega) hk hb
    have hmn : m ≤ n := (hb.le_two_mul (by omega)).1.le.trans (Nat.sub_le ..)
    have hm : 2 ≤ m := by omega
    obtain ⟨ht₀, hs₀⟩ := hc₀ m (by omega) q hq
    obtain ⟨ht₁, hs₁⟩ := hc₁ (m, q)
    let Y := (encProd encUnary encSparseSystem (m, q)).length + 1
    have hY : Y ≤ X := Nat.add_le_add_right hb.length_enc_le 1
    have hpa : Y ^ a ≤ X ^ A := (Nat.pow_le_pow_left hY _).trans (hbase a hab)
    have hpb : Y ^ b ≤ X ^ A := (Nat.pow_le_pow_left hY _).trans (hbase b hbb)
    have hbb' := Nat.mul_le_mul_left b hpb
    have hba := Nat.mul_le_mul_left a hpa
    have he : 2 ^ (a * sizeParam m / (Nat.log 2 m).sqrt) ≤ B :=
      Nat.pow_le_pow_right (by decide) (branch_exponent_le hm hmn hnm a)
    refine ⟨ht₁.trans ((Nat.add_le_add ht₀ le_rfl).trans ?_),
      hs₁.trans ((Nat.add_le_add hs₀ le_rfl).trans ?_)⟩
    · rw [Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hba he)
        (hbb'.trans (Nat.le_mul_of_pos_right _ hB))
    · rw [Nat.add_mul]
      exact Nat.add_le_add hba hbb')
  have hr : 0 < r := Nat.one_le_sqrt_log_two (by omega)
  have hlam : 2 ≤ Nat.clog 2 n := (Nat.clog_mono_right 2 (by omega : 4 ≤ n) : Nat.clog 2 4 ≤ _)
  have hns : n ≤ s := Nat.le_mul_of_pos_right _ (Nat.clog_pos one_lt_two hlam)
  have hrs : r ≤ s := (Nat.sqrt_le_self _).trans ((Nat.log_le_self 2 n).trans hns)
  have hcnt : 2 ^ (branchVars n sys).length + 1 ≤ 2 ^ (n / r + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide)
      (length_branchVars_le_div_sqrt_log sys (by omega))) Nat.one_le_two_pow
  have hcoef : d + (a + b) ≤ A := by dsimp [A]; omega
  have hpoly := Nat.mul_le_mul_right (X ^ A) hcoef
  have hp : d * X ^ d + (a + b) * X ^ A ≤ A * X ^ A := by
    rw [Nat.add_mul] at hpoly
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left d (hbase d hdb)) _).trans hpoly
  have hcost : d * X ^ d + (a + b) * X ^ A * B ≤ (A * X ^ A) * B :=
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hB) _).trans
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hp)
  have he : n / r + 1 + (2 * a) * s / r ≤ A * s / r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    calc
      _ = n / r * r + r + ((2 * a) * s / r) * r := by ring
      _ ≤ n + s + (2 * a) * s :=
        Nat.add_le_add (Nat.add_le_add (Nat.div_mul_le_self ..) hrs) (Nat.div_mul_le_self ..)
      _ ≤ A * s := by dsimp [A]; nlinarith
  refine ⟨ht.trans ((Nat.mul_le_mul hcnt hcost).trans ?_), hs.trans hp⟩
  calc
    _ = A * X ^ A * 2 ^ (n / r + 1 + (2 * a) * s / r) := by
      change 2 ^ (n / r + 1) * (A * X ^ A * 2 ^ ((2 * a) * s / r)) = _
      rw [pow_add (2 : ℕ) (n / r + 1)]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)

/-- A single machine counts zeros on normalized sparse systems at every size. The
exhaustive solver handles the finitely many variable counts below the contraction threshold. -/
theorem exists_sparseIncidenceCounter (k c : ℕ) :
    ∃ (f : ℕ × List (List (List ℕ)) → ℕ)
      (cs : NativeCertificate f (encProd encUnary encSparseSystem) encNat) (A : ℕ),
      ∀ n sys, IsSparseSystem k c n sys →
        let X := (encProd encUnary encSparseSystem (n, sys)).length + 1
        f (n, sys) = HeavyBranchFold.rootCount n sys ∧
        cs.time (n, sys) ≤ A * X ^ A * 2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt) ∧
        cs.space (n, sys) ≤ A * X ^ A := by
  obtain ⟨fast, a, N, ha⟩ := exists_sparseIncidenceCount_certificate k c
  have htest := unary_le' (const N) (fst encUnary encSparseSystem)
  let test := NativeCertificate.ofPolyTime htest
  let ex := ExhaustiveCountFallback.countSystemExhaustiveCertificate
  obtain ⟨p, q, hp, hq, htime⟩ := ExhaustiveCountFallback.exists_countSystemExhaustive_time_le
  have htestpoly := NativeCertificate.ofPolyTime_isPolynomial htest
  let L (x : ℕ × List (List (List ℕ))) := (encProd encUnary encSparseSystem x).length
  have hcost : PolyBounded L (fun x => test.time x + test.space x + ex.space x +
      (2 ^ N + 1) * p x + q x) :=
    (((htestpoly.1.add htestpoly.2).add
      ExhaustiveCountFallback.polyBounded_countSystemExhaustive_space).add
        ((PolyBounded.const _).mul hp)).add hq
  obtain ⟨b, hb⟩ := hcost.exists_le_succ_pow
  let A := a + b
  refine ⟨_, NativeCertificate.branch test fast ex, A, fun n sys h => ?_⟩
  let x := (n, sys)
  let X := L x + 1
  have hpowa (hh : ℕ) (hle : hh ≤ A) : X ^ hh ≤ X ^ A :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hle
  have hA : a ≤ A := Nat.le_add_right ..
  have hB : b ≤ A := Nat.le_add_left ..
  have hcost' := hb b le_rfl x
  change test.time x + test.space x + ex.space x + (2 ^ N + 1) * p x + q x ≤ b * X ^ b at hcost'
  have hpowb := Nat.mul_le_mul_left b (hpowa b hB)
  have hbase : a * X ^ a + b * X ^ b ≤ A * X ^ A := by
    rw [show A * X ^ A = a * X ^ A + b * X ^ A from Nat.add_mul ..]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hpowa _ hA)) hpowb
  by_cases hn : N ≤ n
  · obtain ⟨hf, ht, hs⟩ := ha n hn sys h
    simp only [NativeCertificate.branch_time, NativeCertificate.branch_space, decide_eq_true hn,
      ↓reduceIte]
    refine ⟨hf, ?_, ?_⟩
    · let B := 2 ^ (A * sizeParam n / (Nat.log 2 n).sqrt)
      have hB₁ : 1 ≤ B := Nat.one_le_two_pow
      have hexp : 2 ^ (a * sizeParam n / (Nat.log 2 n).sqrt) ≤ B :=
        Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_right _ hA))
      have htestt : test.time x ≤ b * X ^ b := by omega
      calc
        _ ≤ b * X ^ b * B + a * X ^ a * B := Nat.add_le_add
          (htestt.trans (Nat.le_mul_of_pos_right _ hB₁)) (ht.trans (Nat.mul_le_mul_left _ hexp))
        _ = (a * X ^ a + b * X ^ b) * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hbase
    · have htests : test.space x ≤ b * X ^ b := by omega
      exact (Nat.add_le_add htests hs).trans ((Nat.add_comm ..).le.trans hbase)
  · simp only [NativeCertificate.branch_time, NativeCertificate.branch_space,
      decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
    have hT := (htime x).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ N)) 1)) _)
    change ex.time x ≤ (2 ^ N + 1) * p x + q x at hT
    have hsmall : test.time x + ex.time x ≤ b * X ^ b := by omega
    have hsmallS : test.space x + ex.space x ≤ b * X ^ b := by omega
    have hbA : b * X ^ b ≤ A * X ^ A :=
      Nat.mul_le_mul hB (hpowa _ hB)
    exact ⟨SparsePolyCounter.countSystemExhaustive_eq_rootCount n sys,
      (hsmall.trans hbA).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow),
      hsmallS.trans hbA⟩

end Cslib.Complexity.SubexponentialSAT.IncidenceBranching
