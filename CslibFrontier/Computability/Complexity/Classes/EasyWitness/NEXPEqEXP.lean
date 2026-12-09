/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# `NEXP ⊆ P/poly` implies `NEXP = EXP = MA`

Impagliazzo, Kabanets and Wigderson's collapse: if every language in `NEXP` has polynomial-size
circuits, then `NEXP = EXP` [ImpagliazzoKabanetsWigderson2002]
[Arora and Barak, Lemma 16.26, web draft 2007-01-08][AroraBarak07], and so `NEXP = MA`. By the
easy-witness lemma (`Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`), every accepted
instance of the `NEXP`-complete problem `Cslib.Complexity.NEXPBoundedAcceptance` then has a
certificate that is the truth table of a polynomial-size circuit. There are `2 ^ poly` such
circuits, and each truth table has `2 ^ poly` bits, so trying them all decides the problem in
exponential time. `MA` then follows from `Cslib.Complexity.EXP_eq_MA_of_EXP_subset_PPoly`.

## Main results

* `Cslib.Complexity.NEXP_eq_EXP_of_NEXP_subset_PPoly`: if `NEXP ⊆ P/poly`, then `NEXP = EXP`.
* `Cslib.Complexity.NEXP_eq_MA_of_NEXP_subset_PPoly`: if `NEXP ⊆ P/poly`, then `NEXP = MA`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean EasyWitness

/-- The verifier of `NEXPBoundedAcceptance` on bit strings: a word encoding an instance `a` takes
witnesses of length `2 * a.steps + 1`, any other word only the empty one. Its witness length and
running time are below `2 ^ poly`. -/
private theorem exists_boundedVerifier : ∃ V : ExactLengthVerifier,
    (∀ a : NEXPBoundedAcceptanceInstance,
      V.witnessLen (encNEXPBoundedAcceptanceInstance a) = 2 * a.steps + 1 ∧
        ∀ y, V.verify (encNEXPBoundedAcceptanceInstance a, y) =
          NEXPBoundedAcceptance.verifier (a, y)) ∧
      ∃ B k : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x →
        V.witnessLen x + V.time (x, y) < 2 ^ (B * (x.length + 1) ^ k) := by
  set D := NEXPBoundedAcceptanceInstance.decoder with hD
  have hdec : ComputableInPolyTime D.decode encBits encNEXPBoundedAcceptanceInstance :=
    D.computableInPolyTime
  have henc : ComputableInPolyTime (fun x : List Bool => encNEXPBoundedAcceptanceInstance
      (D.decode x)) encBits encBits :=
    (ComputableInPolyTime.of_eq (f := fun a => encNEXPBoundedAcceptanceInstance a)
      (encIn := encNEXPBoundedAcceptanceInstance) (encOut := encBits) fun _ => rfl).comp hdec
  have hlen : ComputableInPolyTime (fun x : List Bool =>
      if encNEXPBoundedAcceptanceInstance (D.decode x) = x then 2 * (D.decode x).steps + 1 else 0)
      encBits encNat := by
    have hs := encNEXPBoundedAcceptanceInstance_steps_polyTime hdec
    polytime
  have hver : ComputableInPolyTime
      (fun p : List Bool × List Bool => NEXPBoundedAcceptance.verifier (D.decode p.1, p.2))
      (encProd encBits encBits) encBool := by
    have := NEXPBoundedAcceptance.computableInPolyTime_verifier
    polytime
  obtain ⟨d, _, hd⟩ := hver.exists_degree
  refine ⟨⟨_, _, _, _, hlen, hd.inO⟩, fun a => ?_, 3 * d + 2, 1, fun x y hy => ?_⟩
  · have ha : D.decode (encNEXPBoundedAcceptanceInstance a) = a := D.decode_enc a
    refine ⟨?_, fun y => ?_⟩
    · change (if encNEXPBoundedAcceptanceInstance (D.decode (encNEXPBoundedAcceptanceInstance a)) =
          encNEXPBoundedAcceptanceInstance a then
            2 * (D.decode (encNEXPBoundedAcceptanceInstance a)).steps + 1 else 0) = 2 * a.steps + 1
      simp only [ha, ↓reduceIte]
    · change NEXPBoundedAcceptance.verifier (D.decode (encNEXPBoundedAcceptanceInstance a), y) = _
      rw [ha]
  · dsimp only at hy ⊢
    have hW : y.length < 2 ^ (x.length + 1) := by
      rw [hy]
      split_ifs with h
      · have hs := NEXPBoundedAcceptance.steps_lt_two_pow_length (D.decode x)
        rw [h] at hs
        rw [pow_succ]
        omega
      · exact Nat.two_pow_pos _
    rw [← hy, pow_one]
    have hp : (encProd encBits encBits (x, y)).length + 1 ≤ 2 ^ (x.length + 3) := by
      rw [length_encProd]
      simp only [encBits_apply]
      have : x.length + 1 ≤ 2 ^ x.length := Nat.lt_two_pow_self
      have h1 : 2 ^ (x.length + 1) = 2 * 2 ^ x.length := by rw [pow_succ, mul_comm]
      have h3 : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by rw [pow_add, mul_comm]; norm_num
      omega
    have hpd : ((encProd encBits encBits (x, y)).length + 1) ^ d ≤ 2 ^ ((x.length + 3) * d) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hp d
    have hsum : 2 ^ (x.length + 1) + 2 ^ ((x.length + 3) * d) ≤
        2 ^ ((3 * d + 2) * (x.length + 1)) := by
      have h1 : 2 ^ (x.length + 1) ≤ 2 ^ (x.length + 1 + (x.length + 3) * d) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
      have h2 : 2 ^ ((x.length + 3) * d) ≤ 2 ^ (x.length + 1 + (x.length + 3) * d) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
      have h3 : 2 ^ (x.length + 1 + (x.length + 3) * d + 1) ≤
          2 ^ ((3 * d + 2) * (x.length + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      rw [pow_succ] at h3
      omega
    omega

/-- The first `ℓ` bits of the truth table of the circuit that the certificate `w` describes, with
`m` inputs and at most `S` gates. -/
private def circuitTable (m S ℓ : ℕ) (w : List Bool) : List Bool :=
  (List.range ℓ).map fun i => MCSP.evalCertificate m S w (BitString.lowBits m i)

/-- A prefix of a truth table is the table of a certificate of any circuit computing it. -/
private theorem take_truthTable_eq_circuitTable {m S ℓ : ℕ} (hℓ : ℓ ≤ 2 ^ m)
    {f : BooleanFunction m} (hf : complexity interpretation (single f) ≤ S) :
    ∃ w : List Bool, w.length = certLength m S ∧
      (List.ofFn (MCSP.truthTable m f)).take ℓ = circuitTable m S ℓ w := by
  obtain ⟨C, hC, hsize⟩ := complexity_le_iff.1 hf
  obtain ⟨w, hlen, -, heval⟩ := MCSP.exists_validCertificate_of_circuit C hsize
  refine ⟨w, hlen, List.ext_getElem (by simp [circuitTable, hℓ]) fun i hi _ => ?_⟩
  have hi' : i < 2 ^ m := by
    rw [List.length_take, List.length_ofFn] at hi
    omega
  have hbits := BitString.lowBits_eq_ofFn_equivFin_symm m ⟨i, hi'⟩
  simp only [circuitTable, List.getElem_take, List.getElem_ofFn, List.getElem_map,
    List.getElem_range, MCSP.truthTable_apply]
  rw [show BitString.lowBits m i = _ from hbits, heval,
    Circuit.computes_single_iff.mp hC]

/-- Under `NEXP ⊆ P/poly`, an instance of `NEXPBoundedAcceptance` is accepted exactly when the
truth table of some circuit with polynomially many gates is an accepted certificate. -/
private theorem exists_mem_iff_exists_circuitTable
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    ∃ c : ℕ, ∀ a : NEXPBoundedAcceptanceInstance, a ∈ NEXPBoundedAcceptance ↔
      ∃ w : List Bool,
        w.length = certLength (Nat.clog 2 (2 * a.steps + 1))
            (c * ((encNEXPBoundedAcceptanceInstance a).length + 1) ^ c) ∧
          NEXPBoundedAcceptance.verifier (a, circuitTable (Nat.clog 2 (2 * a.steps + 1))
            (c * ((encNEXPBoundedAcceptanceInstance a).length + 1) ^ c) (2 * a.steps + 1) w)
            = true := by
  obtain ⟨V, hV, hbound⟩ := exists_boundedVerifier
  obtain ⟨c, hc⟩ := easyWitness_of_NEXP_subset_PPoly hN V hbound
  refine ⟨c, fun a => ?_⟩
  rw [NEXPBoundedAcceptance.mem_iff_exists_verifier]
  constructor
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨hlen, hverify⟩ := hV a
    obtain ⟨f, hf, hfV⟩ := hc (encNEXPBoundedAcceptanceInstance a) y (by rw [hlen]; exact hy)
      (by rw [hverify]; exact hacc)
    rw [hverify] at hfV
    obtain ⟨w, hw, htable⟩ := take_truthTable_eq_circuitTable
      (Nat.le_pow_clog one_lt_two (V.witnessLen (encNEXPBoundedAcceptanceInstance a))) hf
    rw [htable] at hfV
    rw [hlen] at hw hfV
    exact ⟨w, hw, hfV⟩
  · rintro ⟨w, -, hacc⟩
    exact ⟨_, by simp [circuitTable], hacc⟩

/-- Searching all certificates up to a unary bound `N` for an accepted table is polynomial time
in the instance and `N`. -/
private theorem computableInPolyTime_search {m S K : NEXPBoundedAcceptanceInstance → ℕ}
    (hm : ComputableInPolyTime m encNEXPBoundedAcceptanceInstance encUnary)
    (hS : ComputableInPolyTime S encNEXPBoundedAcceptanceInstance encUnary)
    (hK : ComputableInPolyTime K encNEXPBoundedAcceptanceInstance encUnary) :
    ComputableInPolyTime (fun p : NEXPBoundedAcceptanceInstance × ℕ =>
      (List.range p.2).any fun j => NEXPBoundedAcceptance.verifier (p.1,
        circuitTable (m p.1) (S p.1) (min p.2 (2 * p.1.steps + 1)) (BitString.lowBits (K p.1) j)))
      (encProd encNEXPBoundedAcceptanceInstance encUnary) encBool := by
  set encQ := encProd (encProd encNEXPBoundedAcceptanceInstance encUnary) encUnary
  have ha : ComputableInPolyTime (fun q : (NEXPBoundedAcceptanceInstance × ℕ) × ℕ => q.1.1)
      encQ encNEXPBoundedAcceptanceInstance := by polytime
  have hsteps := encNEXPBoundedAcceptanceInstance_steps_polyTime ha
  have hlen : ComputableInPolyTime (fun q : (NEXPBoundedAcceptanceInstance × ℕ) × ℕ =>
      min q.1.2 (2 * q.1.1.steps + 1)) encQ encUnary := by polytime
  have hj : ComputableInPolyTime (fun q : (NEXPBoundedAcceptanceInstance × ℕ) × ℕ => q.2)
      encQ encNat := ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hmq := hm.comp ha
  have hSq := hS.comp ha
  have hKq := hK.comp ha
  have htable : ComputableInPolyTime (fun q : (NEXPBoundedAcceptanceInstance × ℕ) × ℕ =>
      circuitTable (m q.1.1) (S q.1.1) (min q.1.2 (2 * q.1.1.steps + 1))
        (BitString.lowBits (K q.1.1) q.2)) encQ encBits := by
    have hi : ComputableInPolyTime
        (fun r : ((NEXPBoundedAcceptanceInstance × ℕ) × ℕ) × ℕ => r.2)
        (encProd encQ encUnary) encNat := ComputableInPolyTime.unary_to_binary.comp (by polytime)
    unfold circuitTable
    polytime
  have hverify := NEXPBoundedAcceptance.computableInPolyTime_verifier
  polytime

/-- **`NEXP ⊆ P/poly` implies `NEXP = EXP`** ([ImpagliazzoKabanetsWigderson2002];
[AroraBarak07], Lemma 16.26): if every language of bit strings in `NEXP` has polynomial-size
circuits, then `NEXP` and `EXP` agree on every instance encoding. -/
theorem NEXP_eq_EXP_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    {α : Type} (enc : α ↪ List Bool) : NEXP enc = EXP enc := by
  refine NEXPBoundedAcceptance.NEXP_eq_EXP_of_mem_EXP ?_ enc
  obtain ⟨c, hc⟩ := exists_mem_iff_exists_circuitTable hN
  set encA := encNEXPBoundedAcceptanceInstance
  set m : NEXPBoundedAcceptanceInstance → ℕ := fun a => Nat.clog 2 (2 * a.steps + 1) with hm
  set S : NEXPBoundedAcceptanceInstance → ℕ := fun a => c * ((encA a).length + 1) ^ c with hS
  set K : NEXPBoundedAcceptanceInstance → ℕ := fun a => certLength (m a) (S a) with hK
  -- try every certificate, with a unary bound `N` on the number of certificates and table bits
  set Ψ : NEXPBoundedAcceptanceInstance × ℕ → Bool := fun p =>
    (List.range p.2).any fun j => NEXPBoundedAcceptance.verifier (p.1,
      circuitTable (m p.1) (S p.1) (min p.2 (2 * p.1.steps + 1)) (BitString.lowBits (K p.1) j))
    with hΨ
  have hlen : ComputableInPolyTime (fun a => (encA a).length) encA encUnary :=
    ComputableInPolyTime.length_bits.comp (.of_eq (f := fun a => encA a) fun _ => rfl)
  have hmp : ComputableInPolyTime m encA encUnary := by
    have hodd : ComputableInPolyTime (fun a => 2 * a.steps + 1) encA encNat := by
      have := encNEXPBoundedAcceptanceInstance_steps_polyTime (ComputableInPolyTime.id'
        (encIn := encA))
      polytime
    exact ComputableInPolyTime.binary_clog_two.comp hodd
  have hSp : ComputableInPolyTime S encA encUnary := by
    rw [hS]
    polytime
  have hKp : ComputableInPolyTime K encA encUnary := by
    simp only [hK, certLength]
    polytime
  have hΨp : ComputableInPolyTime Ψ (encProd encA encUnary) encBool :=
    computableInPolyTime_search hmp hSp hKp
  have hLp : ComputableInPolyTime (fun a => K a + (encA a).length + 1) encA encUnary := by
    polytime
  have hset : NEXPBoundedAcceptance =
      {a | Ψ (a, 2 ^ (K a + (encA a).length + 1)) = true} := by
    ext a
    have hN₁ : 2 * a.steps + 1 ≤ 2 ^ (K a + (encA a).length + 1) := by
      have hs : a.steps < 2 ^ (encA a).length := NEXPBoundedAcceptance.steps_lt_two_pow_length a
      have h1 : 2 ^ ((encA a).length + 1) ≤ 2 ^ (K a + (encA a).length + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h1
      omega
    have hN₂ : 2 ^ K a ≤ 2 ^ (K a + (encA a).length + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Set.mem_ofPred_eq, hΨ, List.any_eq_true, List.mem_range, min_eq_right hN₁]
    rw [hc a]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length = K a := hw
      refine ⟨BitString.lsbValue w, (BitString.lsbValue_lt w).trans_le (hw' ▸ hN₂), ?_⟩
      rwa [← hw', BitString.lowBits_lsbValue]
    · rintro ⟨j, -, hacc⟩
      exact ⟨_, BitString.length_lowBits _ _, hacc⟩
  rw [hset]
  exact setOf_mem_EXP_of_computableInPolyTime_pad hΨp hLp

/-- **`NEXP ⊆ P/poly` implies `NEXP = MA`** [ImpagliazzoKabanetsWigderson2002]: if every language
of bit strings in `NEXP` has polynomial-size circuits, then the languages of bit strings in `NEXP`
are those in `MA`, since `NEXP = EXP` and `EXP ⊆ P/poly` gives `EXP = MA`. -/
theorem NEXP_eq_MA_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    NEXP encBits = MA encBits := by
  rw [NEXP_eq_EXP_of_NEXP_subset_PPoly hN encBits]
  exact EXP_eq_MA_of_EXP_subset_PPoly fun L hL => hN L (EXP_subset_NEXP hL)

end Cslib.Complexity
