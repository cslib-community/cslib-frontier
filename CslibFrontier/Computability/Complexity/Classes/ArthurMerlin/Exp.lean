/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Separation
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Ring

/-!
# Time-bounded and exponential Merlin–Arthur classes (`MATIME` and `MAEXP`)

Defines uniform time-bounded Merlin–Arthur `Cslib.Complexity.MATIME` and exponential Merlin–Arthur
`Cslib.Complexity.MAEXP` on `Turing.MultiTapeTM` verifiers using the threshold-length convention of
`Cslib.Complexity.SigmaTwoTIME`
(`CslibFrontier/Computability/Complexity/Classes/Time/SigmaTwo.lean`)
[Babai1985], [BuhrmanFortnowThierauf1998], [AroraBarak09].

A set `A` belongs to `MATIME enc t` if some deterministic verifier
`V : α × (List Bool × List Bool) → Bool`, computable in linear time and space on encoded triples
`(a, (y, r))` (`encMATriple enc`), and constant `c : ℕ` decide `A` with completeness `≥ 2/3` and
soundness error `≤ 1/3` over proofs `y : Fin L → Bool` and uniform coins `r : Fin L → Bool` at
**every** block length `L ≥ c * t |enc a| + c`. Universally quantifying `L` above the threshold
rules out non-uniform advice hidden in witness or coin lengths. Setting
`MAEXP enc = ⋃ k, MATIME enc (fun n => 2 ^ n ^ k)` gives exponential Merlin–Arthur time.

## Main definitions

* `Cslib.Complexity.encMATriple`: encoding of `(a, (y, r))` as
  `encProd enc (encProd encBits encBits)`.
* `Cslib.Complexity.MATIME`: uniform Merlin–Arthur time `O(t n)` on multi-tape Turing machines.
* `Cslib.Complexity.MAEXP`: uniform exponential Merlin–Arthur (`⋃ k, MATIME enc (2 ^ n ^ k)`).
* `Cslib.Complexity.ArthurMerlin.padWordWith`, `Cslib.Complexity.ArthurMerlin.expPadWord`,
  `Cslib.Complexity.ArthurMerlin.isValidExpPad`: exponential padding words and polynomial-time
  validator.

## Main results

* `Cslib.Complexity.mem_MATIME_iff`, `Cslib.Complexity.mem_MAEXP_iff`: membership characterizations.
* `Cslib.Complexity.mem_MATIME_of_time_le`: `MATIME` membership from a verifier running in linear
  time once witness and coin blocks have length `L ≥ c * t |enc a| + c`.
* `Cslib.Complexity.MATIME_mono_of_le_mul_add`, `Cslib.Complexity.MATIME_mono_of_eventually_le`,
  `Cslib.Complexity.MATIME_two_pow_subset_MAEXP`: affine/eventual monotonicity and `2 ^ poly(n)`
  inclusion into `MAEXP`.
* `Cslib.Complexity.DTIME_subset_MATIME`, `Cslib.Complexity.NTIME_subset_MATIME`,
  `Cslib.Complexity.EXP_subset_MAEXP`, `Cslib.Complexity.NEXP_subset_MAEXP`,
  `Cslib.Complexity.PSPACE_subset_MAEXP`, `Cslib.Complexity.MA_subset_MAEXP`,
  `Cslib.Complexity.MAEXP_subset_EXPSPACE`: baseline inclusions.
* `Cslib.Complexity.MA_ssubset_MAEXP`, `Cslib.Complexity.MAEXP_not_subset_MA`:
  unconditional strict separation `MA ⊊ MAEXP` on bit strings.
* `Cslib.Complexity.ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA`,
  `Cslib.Complexity.padLangWith_mem_PSPACE`,
  `Cslib.Complexity.EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA`: exponential padding lifting
  `PSPACE encBits ⊆ MA encBits` to `EXPSPACE encBits ⊆ MAEXP encBits`.

## References

* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [H. Buhrman, L. Fortnow, T. Thierauf, *Nonrelativizing Separations*][BuhrmanFortnowThierauf1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset Filter _root_.Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- Encoding of a Merlin–Arthur triple `(a, (y, r))`: framed instance `enc a`, followed by framed
witness bit string `y` and raw coin bit string `r` (`encProd enc (encProd encBits encBits)`). -/
abbrev encMATriple (enc : α ↪ List Bool) : α × (List Bool × List Bool) ↪ List Bool :=
  encProd enc (encProd encBits encBits)

/-- **Uniform Merlin–Arthur time `MATIME(t)`**: sets `A` with a linear-time/space verifier `V` on
encoded triples `(a, (y, r))` and threshold `c` achieving completeness `≥ 2/3` and soundness error
`≤ 1/3` for all block lengths `L ≥ c * t |enc a| + c`
[Babai1985], [BuhrmanFortnowThierauf1998]. -/
def MATIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
    ComputableInOWithOutput V (encMATriple enc) encBool
      (fun x => (encMATriple enc x).length)
      (fun x => (encMATriple enc x).length) ∧
    ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : Fin L → Bool,
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = true).card) ∧
      (a ∉ A → ∀ y : Fin L → Bool,
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = false).card)}

/-- Unfolding characterization of `A ∈ MATIME enc t`. -/
theorem mem_MATIME_iff {t : ℕ → ℕ} : A ∈ MATIME enc t ↔
    ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
      ComputableInOWithOutput V (encMATriple enc) encBool
        (fun x => (encMATriple enc x).length)
        (fun x => (encMATriple enc x).length) ∧
      ∀ a L, c * t (enc a).length + c ≤ L →
        (a ∈ A → ∃ y : Fin L → Bool,
          2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
            V (a, (List.ofFn y, List.ofFn r)) = true).card) ∧
        (a ∉ A → ∀ y : Fin L → Bool,
          2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
            V (a, (List.ofFn y, List.ofFn r)) = false).card) :=
  Iff.rfl

/-- **Uniform exponential Merlin–Arthur (`MAEXP`)**: `⋃ k, MATIME enc (fun n => 2 ^ n ^ k)`
[BuhrmanFortnowThierauf1998]. -/
def MAEXP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ k, MATIME enc fun n => 2 ^ n ^ k

/-- `A ∈ MAEXP enc` iff `A ∈ MATIME enc (fun n => 2 ^ n ^ k)` for some `k`. -/
theorem mem_MAEXP_iff : A ∈ MAEXP enc ↔ ∃ k, A ∈ MATIME enc fun n => 2 ^ n ^ k :=
  Set.mem_iUnion

/-- **`MATIME` membership from a verifier linear on sufficiently padded blocks**, mirroring
`Cslib.Complexity.mem_SigmaTwoTIME_of_time_le`. -/
theorem mem_MATIME_of_time_le {t : ℕ → ℕ}
    {V : α × (List Bool × List Bool) → Bool} {T S : α × (List Bool × List Bool) → ℕ} {c K : ℕ}
    (hV : ComputableInOWithOutput V (encMATriple enc) encBool T S)
    (hT : ∀ a L, c * t (enc a).length + c ≤ L → ∀ u v : List Bool, u.length = L →
      v.length = L → T (a, (u, v)) ≤ K * (encMATriple enc (a, (u, v))).length + K)
    (hA : ∀ a L, c * t (enc a).length + c ≤ L →
      (a ∈ A → ∃ y : Fin L → Bool,
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = true).card) ∧
      (a ∉ A → ∀ y : Fin L → Bool,
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = false).card)) :
    A ∈ MATIME enc t := by
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_eq_of_time_le K
  refine ⟨g, c, hg, fun a L hL => ?_⟩
  have heq (y r : Fin L → Bool) :
      g (a, (List.ofFn y, List.ofFn r)) = V (a, (List.ofFn y, List.ofFn r)) :=
    hgV _ (hT a L hL _ _ List.length_ofFn List.length_ofFn)
  exact ⟨fun ha => let ⟨y, hy⟩ := (hA a L hL).1 ha; ⟨y, by simpa only [heq] using hy⟩,
    fun ha y => by simpa only [heq] using (hA a L hL).2 ha y⟩

/-- `MATIME` absorbs affine factors: `t₁ n ≤ C * t₂ n + C` gives `MATIME enc t₁ ⊆ MATIME enc t₂`. -/
theorem MATIME_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    MATIME enc t₁ ⊆ MATIME enc t₂ := by
  rintro A ⟨V, c, hV, hA⟩
  refine ⟨V, c * C + c, hV, fun a L hL => hA a L ?_⟩
  have := Nat.mul_le_mul_left c (h (enc a).length)
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  rw [Nat.add_mul] at hL
  omega

/-- `MATIME` depends only on eventual growth of the time bound. -/
theorem MATIME_mono_of_eventually_le {t₁ t₂ : ℕ → ℕ} (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) :
    MATIME enc t₁ ⊆ MATIME enc t₂ :=
  let ⟨_, hC⟩ := Nat.exists_le_mul_add_of_eventually_le h
  MATIME_mono_of_le_mul_add hC

/-- `MATIME(2 ^ h n) ⊆ MAEXP` for every polynomially bounded `h`. -/
theorem MATIME_two_pow_subset_MAEXP {h : ℕ → ℕ} (hh : PolynomiallyBounded h) :
    MATIME enc (fun n => 2 ^ h n) ⊆ MAEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := hh
  mem_MAEXP_iff.mpr ⟨k, MATIME_mono_of_eventually_le
    (hk.mono fun _ hn => Nat.pow_le_pow_right two_pos hn) hA⟩

/-! ### Basic inclusions: `DTIME`, `EXP`, `PSPACE`, and `MA` inside `MAEXP` -/

/-- `DTIME enc t ⊆ MATIME enc (fun n => t n + n)` via a verifier ignoring witness/coin blocks. -/
theorem DTIME_subset_MATIME {t : ℕ → ℕ} :
    DTIME enc t ⊆ MATIME enc (fun n => t n + n) := by
  rintro A ⟨c₁, c₂, k, State, hfin, tm, htm⟩
  have hf : ComputableInOWithOutput (indicator A) enc encBool
      (fun a => c₁ * t (enc a).length + c₂) (fun a => c₁ * t (enc a).length + c₂ + 1) :=
    ComputableInOWithOutput.of_bounds ⟨k, State, hfin, tm, htm⟩ 1 (fun _ => by omega)
      (fun _ => by omega)
      fun a => by rw [encBool_apply, List.length_singleton]; omega
  refine mem_MATIME_of_time_le (c := 1) (K := c₁ + c₂ + 2)
    (hf.comp (ComputableInDegree.fst enc (encProd encBits encBits)).inO_one) ?_ ?_
  · intro a L hL u v hu hv
    dsimp only
    simp only [encMATriple, length_encProd, encBits_apply, hu, hv]
    have hc1 := Nat.mul_le_mul_left c₁ (show t (enc a).length ≤
      2 * (enc a).length + 1 + (2 * L + 1 + L) by omega)
    have hc2 : c₂ ≤ c₂ * (2 * (enc a).length + 1 + (2 * L + 1 + L)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · intro a L _
    exact ⟨fun ha => ⟨fun _ => false, by simp [indicator, ha]⟩, fun ha _ => by simp [indicator, ha]⟩

/-- **`EXP ⊆ MAEXP`.** -/
theorem EXP_subset_MAEXP : EXP enc ⊆ MAEXP enc := fun _ hA => by
  obtain ⟨k, hk⟩ := mem_EXP_iff.mp hA
  refine MATIME_two_pow_subset_MAEXP (h := fun n => n ^ k + n + 1) (by fun_prop)
    (MATIME_mono_of_eventually_le ?_ (DTIME_subset_MATIME hk))
  refine Eventually.of_forall fun n => ?_
  have h1 : 2 ^ n ^ k ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : n ≤ 2 ^ (n ^ k + n) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  rw [pow_succ']
  omega

/-- **`PSPACE ⊆ MAEXP`.** -/
theorem PSPACE_subset_MAEXP : PSPACE enc ⊆ MAEXP enc :=
  PSPACE_subset_EXP.trans EXP_subset_MAEXP

/-- Pull back a polynomial-time `MA` verifier along a computable instance map `f` paired with its
witness and coin lengths `(q₀(|encB (f a)|), p₀(|encB (f a)|))`, yielding `MATIME` membership for
any time bound dominating the input, map, and verifier costs. -/
private theorem exists_mem_MATIME_of_ma_pullback {β : Type} {encB : β ↪ List Bool}
    {f : α → β} {B : Set β} {q₀ p₀ : Polynomial ℕ} {W : β × List Bool → Bool}
    {Taux Saux : α → ℕ} (hmem : ∀ a, a ∈ A ↔ f a ∈ B)
    (hW : ComputableInPolyTime W (encProd encB encBits) encBool)
    (hMA : IsMerlinArthurVerifier encB q₀ p₀ W B)
    (hauxO : ComputableInOWithOutput
      (fun a => (f a, (q₀.eval (encB (f a)).length, p₀.eval (encB (f a)).length)))
      enc (encProd encB (encProd encUnary encUnary)) Taux Saux) :
    ∃ cW dW, ∀ t : ℕ → ℕ,
      (∀ a,
        let m := (encB (f a)).length
        let M := 2 * m + 1 + (2 * q₀.eval m + 1 + p₀.eval m)
        (enc a).length + Taux a + M + cW * (M + 1) ^ dW ≤ t (enc a).length) →
      A ∈ MATIME enc t := by
  have hWsplit : ComputableInPolyTime (fun z : β × (List Bool × List Bool) =>
      W (z.1, z.2.1 ++ z.2.2)) (encMATriple encB) encBool := by polytime
  obtain ⟨TW, _, hTW, _, hWO⟩ := hWsplit.exists_computableInO
  obtain ⟨cW, dW, hcW⟩ := hTW.exists_le
  refine ⟨cW, dW, fun t ht => ?_⟩
  have hfst := (ComputableInDegree.fst enc (encProd encBits encBits)).inO_one
  have hsnd := (ComputableInDegree.snd enc (encProd encBits encBits)).inO_one
  have hauxZ := hauxO.comp hfst
  have hqpZ := (ComputableInDegree.snd encB (encProd encUnary encUnary)).inO_one.comp hauxZ
  have huTake := ComputableInDegree.bitsTake.inO_one.comp
    (((ComputableInDegree.fst encBits encBits).inO_one.comp hsnd).prod
      ((ComputableInDegree.fst encUnary encUnary).inO_one.comp hqpZ))
  have hvTake := ComputableInDegree.bitsTake.inO_one.comp
    (((ComputableInDegree.snd encBits encBits).inO_one.comp hsnd).prod
      ((ComputableInDegree.snd encUnary encUnary).inO_one.comp hqpZ))
  have hVZ := hWO.comp
    (((ComputableInDegree.fst encB (encProd encUnary encUnary)).inO_one.comp hauxZ).prod
      (huTake.prod hvTake))
  refine mem_MATIME_of_time_le (c := 1) (K := 64) hVZ ?_ ?_
  · intro a L hL u v huL hvL
    set m := (encB (f a)).length
    set M := 2 * m + 1 + (2 * q₀.eval m + 1 + p₀.eval m)
    have hta := ht a
    have h1 : (u.take (q₀.eval m)).length ≤ q₀.eval m := List.length_take_le _ _
    have h2 : (v.take (p₀.eval m)).length ≤ p₀.eval m := List.length_take_le _ _
    have hW_len :
        (encMATriple encB (f a, (u.take (q₀.eval m), v.take (p₀.eval m)))).length ≤ M := by
      enc_len [encMATriple]
    have hTW_le : TW (f a, (u.take (q₀.eval m), v.take (p₀.eval m))) ≤ cW * (M + 1) ^ dW :=
      (hcW _).trans (Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW))
    dsimp only [Function.comp_apply]
    change _ ≤ 64 * (encMATriple enc (a, (u, v))).length + 64
    dsimp only [m, M] at hta h1 h2 hTW_le ⊢
    enc_len [encMATriple, huL, hvL]
  · intro a L hL
    have hta := ht a
    have hqL : q₀.eval (encB (f a)).length ≤ L := by dsimp only at hta; omega
    have hpL : p₀.eval (encB (f a)).length ≤ L := by dsimp only at hta; omega
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · refine (Cslib.BitString.exists_take_ofFn_iff hqL (g := fun u =>
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          W (f a, u ++ (List.ofFn r).take (p₀.eval (encB (f a)).length)) = true).card)).mpr ?_
      obtain ⟨y, hy⟩ := (hMA (f a)).1 ((hmem a).mp ha)
      exact ⟨y, Cslib.BitString.mul_two_pow_le_mul_card_filter_take hpL
        (fun w => W (f a, List.ofFn y ++ w) = true) hy⟩
    · refine (Cslib.BitString.forall_take_ofFn_iff hqL (g := fun u =>
        2 * 2 ^ L ≤ 3 * (univ.filter fun r : Fin L → Bool =>
          W (f a, u ++ (List.ofFn r).take (p₀.eval (encB (f a)).length)) = false).card)).mpr
        fun y => ?_
      exact Cslib.BitString.mul_two_pow_le_mul_card_filter_take hpL
        (fun w => W (f a, List.ofFn y ++ w) = false) ((hMA (f a)).2 (mt (hmem a).mpr ha) y)

/-- **`MA ⊆ MAEXP`.** -/
theorem MA_subset_MAEXP : MA enc ⊆ MAEXP enc := by
  rintro A ⟨q, p, V, hV, hMA⟩
  have hauxPT : ComputableInPolyTime
      (fun a : α => (a, (q.eval (enc a).length, p.eval (enc a).length)))
      enc (encProd enc (encProd encUnary encUnary)) := by polytime
  obtain ⟨Taux, _, hTaux, _, hauxO⟩ := hauxPT.exists_computableInO
  obtain ⟨cA, dA, hcA⟩ := hTaux.exists_le
  obtain ⟨cq, dq, hcq⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval q)).exists_le
  obtain ⟨cp, dp, hcp⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval p)).exists_le
  obtain ⟨cW, dW, hpull⟩ :=
    exists_mem_MATIME_of_ma_pullback (f := id) (fun _ => Iff.rfl) hV hMA hauxO
  let M : ℕ → ℕ := fun n => 2 * n + 1 + (2 * (cq * (n + 1) ^ dq) + 1 + cp * (n + 1) ^ dp)
  let tPoly : ℕ → ℕ := fun n => n + cA * (n + 1) ^ dA + M n + cW * (M n + 1) ^ dW
  have hMAtime : A ∈ MATIME enc tPoly := hpull tPoly fun a => by
    set n := (enc a).length
    have hq_le := hcq n
    have hp_le := hcp n
    have hA_le := hcA a
    have hM_le : 2 * n + 1 + (2 * q.eval n + 1 + p.eval n) ≤ M n := by
      dsimp only [M, id_eq] at hq_le hp_le ⊢
      omega
    have hpow := Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (Nat.add_le_add_right hM_le 1) dW)
    dsimp only [tPoly, id_eq, n] at hA_le hM_le hpow ⊢
    omega
  have htPoly : PolynomiallyBounded tPoly := by
    dsimp only [tPoly, M]
    fun_prop
  exact MATIME_two_pow_subset_MAEXP htPoly (MATIME_mono_of_eventually_le
    (Eventually.of_forall fun n => Nat.lt_two_pow_self.le) hMAtime)

/-! ### Exponential padding for `MA` (`expPadWord` and `MA → MAEXP` unpadding) -/

namespace ArthurMerlin

/-- Encoding of a bit string paired with a unary padding counter: framed bit string `x` followed
by raw unary counter `1^m` (`encProd encBits encUnary`). -/
abbrev expPadEnc : List Bool × ℕ ↪ List Bool := encProd encBits encUnary

/-- Total polynomial-time decoder for `expPadEnc`. -/
def expPadDec : Decoder expPadEnc := Decoder.pair Decoder.bits Decoder.unary

/-- Pad a bit string `x` with unary padding `2 ^ ν x` under `expPadEnc`. -/
@[expose] def padWordWith (ν : List Bool → ℕ) (x : List Bool) : List Bool :=
  expPadEnc (x, 2 ^ ν x)

/-- Length of `padWordWith ν x`: `2 * x.length + 1 + 2 ^ ν x`. -/
theorem length_padWordWith (ν : List Bool → ℕ) (x : List Bool) :
    (padWordWith ν x).length = 2 * x.length + 1 + 2 ^ ν x := by
  simp only [padWordWith, expPadEnc, length_encProd, encBits_apply, encUnary_apply,
    List.length_replicate]

/-- Polynomial-time predicate recognizing valid padded words `padWordWith ν x`. -/
private def isValidPadWith (ν : List Bool → ℕ) (w : List Bool) : Bool :=
  let p := expPadDec.decode w
  decide (w = expPadEnc p) && decide (p.2 = 2 ^ ν p.1)

/-- `isValidPadWith ν w = true` iff `w = padWordWith ν x` for some `x`. -/
private theorem isValidPadWith_eq_true_iff (ν : List Bool → ℕ) (w : List Bool) :
    isValidPadWith ν w = true ↔ ∃ x, w = padWordWith ν x := by
  simp only [isValidPadWith, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨hw, hp2⟩ => ⟨(expPadDec.decode w).1, by rw [padWordWith, ← hp2]; exact hw⟩,
    fun ⟨x, hw⟩ => ?_⟩
  subst hw
  rw [show expPadDec.decode (padWordWith ν x) = _ from expPadDec.decode_enc _]
  exact ⟨rfl, rfl⟩

/-- Recognizing valid `padWordWith ν` words takes polynomial time whenever `ν` does in unary. -/
private theorem computableInPolyTime_isValidPadWith {ν : List Bool → ℕ}
    (hν : ComputableInPolyTime ν encBits encUnary) :
    ComputableInPolyTime (isValidPadWith ν) encBits encBool := by
  have hdec := expPadDec.computableInPolyTime
  have hp1 : ComputableInPolyTime (fun w => (expPadDec.decode w).1) encBits encBits := by polytime
  have hp2bin : ComputableInPolyTime (fun w => (expPadDec.decode w).2) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hexp : ComputableInPolyTime (fun w => 2 ^ ν (expPadDec.decode w).1) encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hν.comp hp1)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.id'.decide_eq' (hdec.of_enc_eq fun _ => rfl))
    (hp2bin.decide_eq' hexp)

/-- Exponentially pad a bit string `x` with unary padding `2 ^ x.length ^ k`. -/
@[expose] def expPadWord (k : ℕ) (x : List Bool) : List Bool :=
  padWordWith (fun y => y.length ^ k) x

/-- `expPadWord k` is injective. -/
theorem expPadWord_injective (k : ℕ) : Function.Injective (expPadWord k) := fun _ _ h =>
  (Prod.ext_iff.mp (expPadEnc.injective h)).1

/-- Length of `expPadWord k x`: `2 * x.length + 1 + 2 ^ x.length ^ k`. -/
theorem length_expPadWord (k : ℕ) (x : List Bool) :
    (expPadWord k x).length = 2 * x.length + 1 + 2 ^ x.length ^ k :=
  length_padWordWith (fun y => y.length ^ k) x

/-- Decoding an exponentially padded word recovers the original string and its unary padding. -/
theorem expPadDec_expPadWord (k : ℕ) (x : List Bool) :
    expPadDec.decode (expPadWord k x) = (x, 2 ^ x.length ^ k) :=
  expPadDec.decode_enc _

/-- Polynomial-time predicate recognizing valid exponentially padded words `expPadWord k x`. -/
def isValidExpPad (k : ℕ) (w : List Bool) : Bool :=
  isValidPadWith (fun y => y.length ^ k) w

/-- `isValidExpPad k w = true` iff `w = expPadWord k x` for some `x`. -/
theorem isValidExpPad_eq_true_iff (k : ℕ) (w : List Bool) :
    isValidExpPad k w = true ↔ ∃ x, w = expPadWord k x :=
  isValidPadWith_eq_true_iff (fun y => y.length ^ k) w

/-- Recognizing valid exponentially padded words takes polynomial time. -/
theorem computableInPolyTime_isValidExpPad (k : ℕ) :
    ComputableInPolyTime (isValidExpPad k) encBits encBool :=
  computableInPolyTime_isValidPadWith (ν := fun y : List Bool => y.length ^ k) (by polytime)

/-- Auxiliary exponential padding map: given `(x, 2 ^ |x|^k)`, emit the padded word paired with
the polynomial witness and coin lengths `(q₀.eval |expPadWord k x|, p₀.eval |expPadWord k x|)` in
`2 ^ O(|x|^k)` time. -/
private theorem exists_computableInO_expPadAux (k : ℕ) (q₀ p₀ : Polynomial ℕ) :
    ∃ C D, ComputableInOWithOutput
      (fun x : List Bool =>
        (expPadWord k x,
          (q₀.eval (encBits (expPadWord k x)).length,
           p₀.eval (encBits (expPadWord k x)).length)))
      encBits (encProd encBits (encProd encUnary encUnary))
      (fun x => C * 2 ^ (D * x.length ^ k) * (x.length + 1) ^ D)
      (fun x => C * 2 ^ (D * x.length ^ k) * (x.length + 1) ^ D) := by
  let auxEnc := encProd encBits (encProd encUnary encUnary)
  let auxFn : List Bool × ℕ → List Bool × (ℕ × ℕ) := fun p =>
    let m := 2 * p.1.length + 1 + p.2
    (expPadEnc p, (q₀.eval m, p₀.eval m))
  have hmPT : ComputableInPolyTime (fun p : List Bool × ℕ => 2 * p.1.length + 1 + p.2)
      expPadEnc encUnary := by polytime
  have hauxPT : ComputableInPolyTime auxFn expPadEnc auxEnc :=
    ((ComputableInPolyTime.id'.encoding_comp).prod
      (((ComputableInPolyTime.unary_eval q₀).comp hmPT).prod
        ((ComputableInPolyTime.unary_eval p₀).comp hmPT))).of_enc_eq fun _ => rfl
  obtain ⟨C, D, hO⟩ := hauxPT.exists_computableInO_pad
    (by polytime : ComputableInPolyTime (fun y : List Bool => y.length ^ k) encBits encUnary)
  refine ⟨C, D, ?_⟩
  have hfun : (fun x : List Bool =>
      (expPadWord k x,
        (q₀.eval (encBits (expPadWord k x)).length,
         p₀.eval (encBits (expPadWord k x)).length))) =
      fun x => auxFn (x, 2 ^ x.length ^ k) :=
    funext fun x => by
      simp only [auxFn, encBits_apply, length_expPadWord]
      rfl
  rw [hfun]
  simpa only [encBits_apply] using hO

private theorem poly_mul_pow_le_two_pow {x e : ℕ} (c d : ℕ) (hx : x ≤ 2 ^ e) :
    c * (x + 1) ^ d ≤ 2 ^ (c + d * (e + 1)) := by
  calc c * (x + 1) ^ d ≤ 2 ^ c * (2 ^ (e + 1)) ^ d :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le
          (Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := e); omega) d)
    _ = 2 ^ (c + d * (e + 1)) := by rw [← pow_mul, mul_comm (e + 1), ← pow_add]

/-- Bounding the unpadded `MA` verifier runtime `tBase n` by `2 ^ (poly n)`. -/
private theorem exists_poly_exp_bound_expPad (k C D cW dW : ℕ) (q₀ p₀ : Polynomial ℕ) :
    ∃ eTot : ℕ → ℕ, PolynomiallyBounded eTot ∧ ∀ n,
      let q := q₀.eval (2 * n + 1 + 2 ^ n ^ k)
      let p := p₀.eval (2 * n + 1 + 2 ^ n ^ k)
      let M := 2 * (2 * n + 1 + 2 ^ n ^ k) + 1 + (2 * q + 1 + p)
      n + C * 2 ^ (D * n ^ k) * (n + 1) ^ D + M + cW * (M + 1) ^ dW ≤ 2 ^ eTot n := by
  obtain ⟨cq, dq, hcq⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval q₀)).exists_le
  obtain ⟨cp, dp, hcp⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval p₀)).exists_le
  let e₀ : ℕ → ℕ := fun n => n ^ k + n + 2
  let e₁ : ℕ → ℕ := fun n =>
    e₀ n + (cq + dq * (e₀ n + 1)) + (cp + dp * (e₀ n + 1)) + 3
  let eTot : ℕ → ℕ := fun n =>
    n + (D * n ^ k + C + D * (n + 1)) + e₁ n + (cW + dW * (e₁ n + 1)) + 2
  refine ⟨eTot, by dsimp only [eTot, e₁, e₀]; fun_prop, fun n => ?_⟩
  have harg : 2 * n + 1 + 2 ^ n ^ k ≤ 2 ^ e₀ n := by
    have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2n : 2 ^ n ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
    have h2k : 2 ^ n ^ k ≤ 2 ^ (n ^ k + n) := Nat.pow_le_pow_right two_pos (by omega)
    dsimp only [e₀]
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
    omega
  have hq_le : q₀.eval (2 * n + 1 + 2 ^ n ^ k) ≤ 2 ^ (cq + dq * (e₀ n + 1)) :=
    (hcq _).trans (poly_mul_pow_le_two_pow cq dq harg)
  have hp_le : p₀.eval (2 * n + 1 + 2 ^ n ^ k) ≤ 2 ^ (cp + dp * (e₀ n + 1)) :=
    (hcp _).trans (poly_mul_pow_le_two_pow cp dp harg)
  set M := 2 * (2 * n + 1 + 2 ^ n ^ k) + 1 +
    (2 * q₀.eval (2 * n + 1 + 2 ^ n ^ k) + 1 + p₀.eval (2 * n + 1 + 2 ^ n ^ k))
  have hM_le : M ≤ 2 ^ e₁ n := by
    set S := e₀ n + (cq + dq * (e₀ n + 1)) + (cp + dp * (e₀ n + 1))
    have ha : 2 ^ e₀ n ≤ 2 ^ S := Nat.pow_le_pow_right two_pos (by omega)
    have hb : 2 ^ (cq + dq * (e₀ n + 1)) ≤ 2 ^ S := Nat.pow_le_pow_right two_pos (by omega)
    have hc : 2 ^ (cp + dp * (e₀ n + 1)) ≤ 2 ^ S := Nat.pow_le_pow_right two_pos (by omega)
    have h1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    change M ≤ 2 ^ (S + 3)
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by rfl]
    omega
  set E := n + (D * n ^ k + C + D * (n + 1)) + e₁ n + (cW + dW * (e₁ n + 1))
  have ht1 : n ≤ 2 ^ E :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have ht2 : C * 2 ^ (D * n ^ k) * (n + 1) ^ D ≤ 2 ^ E := by
    calc C * 2 ^ (D * n ^ k) * (n + 1) ^ D
        = 2 ^ (D * n ^ k) * (C * (n + 1) ^ D) := by ring
      _ ≤ 2 ^ (D * n ^ k) * 2 ^ (C + D * (n + 1)) :=
          Nat.mul_le_mul_left _ (poly_mul_pow_le_two_pow C D Nat.lt_two_pow_self.le)
      _ = 2 ^ (D * n ^ k + (C + D * (n + 1))) := (pow_add ..).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
  have ht3 : M ≤ 2 ^ E := hM_le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have ht4 : cW * (M + 1) ^ dW ≤ 2 ^ E :=
    (poly_mul_pow_le_two_pow cW dW hM_le).trans (Nat.pow_le_pow_right two_pos (by omega))
  change n + C * 2 ^ (D * n ^ k) * (n + 1) ^ D + M + cW * (M + 1) ^ dW ≤ 2 ^ (E + 2)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by rfl]
  omega

/-- **Exponential unpadding for `MA`**: if `expPadWord k '' A ∈ MA encBits`, then
`A ∈ MAEXP encBits` [BuhrmanFortnowThierauf1998]. -/
theorem mem_MAEXP_of_expPadWord_mem_MA {k : ℕ} {A : Set (List Bool)}
    (hMA_pad : expPadWord k '' A ∈ MA encBits) : A ∈ MAEXP encBits := by
  obtain ⟨q₀, p₀, W, hW, hMA⟩ := hMA_pad
  obtain ⟨C, D, hauxO⟩ := exists_computableInO_expPadAux k q₀ p₀
  have hmem : ∀ x, x ∈ A ↔ expPadWord k x ∈ expPadWord k '' A := fun x =>
    (expPadWord_injective k).mem_set_image.symm
  obtain ⟨cW, dW, hpull⟩ := exists_mem_MATIME_of_ma_pullback hmem hW hMA hauxO
  obtain ⟨eTot, heTot, hle⟩ := exists_poly_exp_bound_expPad k C D cW dW q₀ p₀
  refine MATIME_two_pow_subset_MAEXP heTot (hpull (fun n => 2 ^ eTot n) fun x => ?_)
  simpa only [encBits_apply, length_expPadWord] using hle x.length

end ArthurMerlin

/-- **General `2 ^ f n`-space padding into `PSPACE`**: for any unary polynomial-time exponent
`ν x = f x.length`, padding a `DSPACE (2 ^ f n)` language with `ArthurMerlin.padWordWith ν` places
its image in `PSPACE encBits`. -/
theorem padLangWith_mem_PSPACE {ν : List Bool → ℕ} {f : ℕ → ℕ} {A : Set (List Bool)}
    (hν : ComputableInPolyTime ν encBits encUnary) (hν_eq : ∀ x : List Bool, ν x = f x.length)
    (hA : A ∈ DSPACE encBits fun n => 2 ^ f n) :
    ArthurMerlin.padWordWith ν '' A ∈ PSPACE encBits := by
  obtain ⟨c₁, c₂, t, kM, State, hfin, tm, htm⟩ := hA
  have hAspace : ComputableInSpaceWithOutput (indicator A) encBits encBool
      (fun x => c₁ * 2 ^ f x.length + c₂ + 1) :=
    ⟨fun x => t x.length, 1,
      ComputableInTimeAndSpace.mono ⟨kM, State, hfin, tm, htm⟩ (fun _ => le_rfl)
        (fun _ => by enc_len),
      fun x => by enc_len⟩
  obtain ⟨Sv, hSv, hvS⟩ := (ComputableInPolySpace.of_polyTime
    (ArthurMerlin.computableInPolyTime_isValidPadWith hν)).exists_inSpace
  have hdec := ArthurMerlin.expPadDec.computableInPolyTime
  obtain ⟨Sp, hSp, hpS⟩ := (ComputableInPolySpace.of_polyTime
    (by polytime : ComputableInPolyTime
      (fun w => (ArthurMerlin.expPadDec.decode w).1) encBits encBits)).exists_inSpace
  have hcomb := hvS.ite (hAspace.comp hpS)
    (ComputableInSpaceWithOutput.of_inO
      (ComputableInDegree.const (encIn := encBits) (encMid := encBool) false).inO_one)
  refine mem_PSPACE.mpr
    ⟨fun w => if ArthurMerlin.isValidPadWith ν w
        then indicator A (ArthurMerlin.expPadDec.decode w).1 else false,
    ComputableInPolySpace.of_inSpace
      (S := fun w => Sv w + Sp w + ((c₁ + 1) * w.length + c₂ + 1)) ?_ (hcomb.mono_le fun w => ?_),
    fun w => ?_⟩
  · exact (hSv.add hSp).add (PolyBounded.of_polynomiallyBounded
      (bound := fun n => (c₁ + 1) * n + c₂ + 1) (fun w : List Bool => w.length) (by fun_prop))
  · split_ifs with hv
    · obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidPadWith_eq_true_iff ν w).mp hv
      rw [show ArthurMerlin.expPadDec.decode (ArthurMerlin.padWordWith ν x) =
        (x, 2 ^ ν x) from ArthurMerlin.expPadDec.decode_enc _]
      dsimp only
      have hlen := ArthurMerlin.length_padWordWith ν x
      rw [← hν_eq x]
      have := Nat.mul_le_mul_left c₁
        (show 2 ^ ν x ≤ (ArthurMerlin.padWordWith ν x).length by omega)
      rw [Nat.add_mul, one_mul]
      omega
    · enc_len [Nat.add_mul, one_mul]
  · change (w ∈ ArthurMerlin.padWordWith ν '' A) ↔
      (if ArthurMerlin.isValidPadWith ν w then indicator A (ArthurMerlin.expPadDec.decode w).1
        else false) = true
    split_ifs with hv
    · obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidPadWith_eq_true_iff ν w).mp hv
      rw [show ArthurMerlin.expPadDec.decode (ArthurMerlin.padWordWith ν x) =
        (x, 2 ^ ν x) from ArthurMerlin.expPadDec.decode_enc _]
      simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not,
        Set.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => by
          have hinj : y = x := (Prod.ext_iff.mp (ArthurMerlin.expPadEnc.injective hyx)).1
          exact hinj ▸ hy,
        fun hx => ⟨x, hx, rfl⟩⟩
    · simp only [iff_false, Set.mem_image, not_exists, not_and]
      exact fun x _ hx => hv ((ArthurMerlin.isValidPadWith_eq_true_iff ν w).mpr ⟨x, hx.symm⟩)

private theorem padLang_mem_PSPACE {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ DSPACE encBits fun n => 2 ^ n ^ k) :
    ArthurMerlin.expPadWord k '' A ∈ PSPACE encBits :=
  padLangWith_mem_PSPACE (f := fun n => n ^ k) (by polytime) (fun _ => rfl) hA

/-- **Exponential padding for `PSPACE ⊆ MA`**: if `PSPACE encBits ⊆ MA encBits`, then
`EXPSPACE encBits ⊆ MAEXP encBits` [BuhrmanFortnowThierauf1998]. -/
theorem EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA
    (h : PSPACE encBits ⊆ MA encBits) :
    EXPSPACE encBits ⊆ MAEXP encBits := fun _ hA =>
  let ⟨_, hk⟩ := mem_EXPSPACE_iff.mp hA
  ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA (h (padLang_mem_PSPACE hk))

/-! ### `NEXP ⊆ MAEXP ⊆ EXPSPACE` and `MA ⊊ MAEXP` -/

/-- **`NTIME enc t ⊆ MATIME enc t`**: a nondeterministic verifier is a Merlin–Arthur verifier that
ignores Arthur's random coins. -/
theorem NTIME_subset_MATIME {t : ℕ → ℕ} : NTIME enc t ⊆ MATIME enc t := by
  intro A hA
  obtain ⟨V, c, hV, hmem⟩ := exists_verifier_of_mem_NTIME hA
  have hproj :=
    (ComputableInDegree.fst enc (encProd encBits encBits)).inO_one.prod
      ((ComputableInDegree.fst encBits encBits).inO_one.comp
        (ComputableInDegree.snd enc (encProd encBits encBits)).inO_one)
  refine mem_MATIME_of_time_le (c := c) (K := 6) (hV.comp hproj) ?_ ?_
  · intro a L _ u v _ _
    dsimp only [Function.comp_apply]
    enc_len [encMATriple]
  · intro a L hL
    refine ⟨fun ha => ?_, fun ha y => ?_⟩
    · obtain ⟨w, hw, hVw⟩ := (hmem a L hL).mp ha
      refine ⟨Cslib.BitString.ofList L w, ?_⟩
      have hfilt : (univ.filter fun _ : Fin L → Bool =>
          V (a, List.ofFn (Cslib.BitString.ofList L w)) = true) = univ :=
        filter_true_of_mem fun _ _ => by rw [Cslib.BitString.ofFn_ofList hw]; exact hVw
      dsimp only [Function.comp_apply]
      rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    · have hVy : V (a, List.ofFn y) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        exact ha ((hmem a L hL).mpr ⟨List.ofFn y, List.length_ofFn, htrue⟩)
      have hfilt : (univ.filter fun _ : Fin L → Bool =>
          V (a, List.ofFn y) = false) = univ :=
        filter_true_of_mem fun _ _ => hVy
      dsimp only [Function.comp_apply]
      rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega

/-- **`NEXP ⊆ MAEXP`**: Merlin sends the nondeterministic certificate and Arthur ignores his
random coins. -/
theorem NEXP_subset_MAEXP : NEXP enc ⊆ MAEXP enc := fun _ hA =>
  let ⟨k, hk⟩ := mem_NEXP_iff.mp hA
  mem_MAEXP_iff.mpr ⟨k, NTIME_subset_MATIME hk⟩

/-- Low `L` binary digits of `z`, padded with trailing `false` bits to exact length `L`. -/
private def padBits (L z : ℕ) : List Bool :=
  (z.bits ++ List.replicate L false).take L

private theorem length_padBits (L z : ℕ) : (padBits L z).length = L := by
  simp only [padBits, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem lsbValue_padBits {L z : ℕ} (hz : z < 2 ^ L) :
    Cslib.BitString.lsbValue (padBits L z) = z := by
  have hlen : z.bits.length ≤ L := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hz
  have htake : padBits L z = z.bits ++ List.replicate (L - z.bits.length) false := by
    rw [padBits, List.take_append, List.take_of_length_le hlen, List.take_replicate,
      Nat.min_eq_left (Nat.sub_le L _)]
  rw [htake, Cslib.BitString.lsbValue_append, Cslib.BitString.lsbValue_bits,
    Cslib.BitString.lsbValue_replicate_false, mul_zero, add_zero]

private theorem padBits_lsbValue {L : ℕ} (y : Fin L → Bool) :
    padBits L (Cslib.BitString.lsbValue (List.ofFn y)) = List.ofFn y := by
  have hlt : Cslib.BitString.lsbValue (List.ofFn y) < 2 ^ L := by
    simpa only [List.length_ofFn] using Cslib.BitString.lsbValue_lt (List.ofFn y)
  exact Cslib.BitString.lsbValue_injective
    ((length_padBits L _).trans List.length_ofFn.symm) (lsbValue_padBits hlt)

private theorem countP_range_eq_card_filter (m : ℕ) (p : ℕ → Bool) :
    (List.range m).countP p = ((Finset.range m).filter fun i => p i = true).card := by
  induction m with
  | zero => simp only [List.range_zero, List.countP_nil, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty]
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, Finset.range_add_one,
      Finset.filter_insert, ih]
    cases hp : p m
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [↓reduceIte]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and,
          not_false_eq_true])]

private theorem countP_range_padBits (L : ℕ) (P : List Bool → Bool) :
    (List.range (2 ^ L)).countP (fun z => P (padBits L z)) =
      (univ.filter fun r : Fin L → Bool => P (List.ofFn r) = true).card := by
  rw [countP_range_eq_card_filter]
  refine Finset.card_bij (fun i _ => Cslib.BitString.ofList L (padBits L i)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hi ⊢
    rw [Cslib.BitString.ofFn_ofList (length_padBits L i)]
    exact hi.2
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hEq := congrArg List.ofFn hij
    rw [Cslib.BitString.ofFn_ofList (length_padBits L i),
      Cslib.BitString.ofFn_ofList (length_padBits L j)] at hEq
    rw [← lsbValue_padBits hi.1, ← lsbValue_padBits hj.1, hEq]
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨Cslib.BitString.lsbValue (List.ofFn r), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by simpa only [List.length_ofFn] using Cslib.BitString.lsbValue_lt (List.ofFn r), ?_⟩
      rwa [padBits_lsbValue r]
    · rw [padBits_lsbValue r, Cslib.BitString.ofList_ofFn]

private theorem any_range_padBits (L : ℕ) (P : List Bool → Bool) :
    (List.range (2 ^ L)).any (fun z => P (padBits L z)) = true ↔
      ∃ y : Fin L → Bool, P (List.ofFn y) = true := by
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨z, _, hz⟩
    refine ⟨Cslib.BitString.ofList L (padBits L z), ?_⟩
    rwa [Cslib.BitString.ofFn_ofList (length_padBits L z)]
  · rintro ⟨y, hy⟩
    refine ⟨Cslib.BitString.lsbValue (List.ofFn y),
      by simpa only [List.length_ofFn] using Cslib.BitString.lsbValue_lt (List.ofFn y), ?_⟩
    rwa [padBits_lsbValue y]

/-- **`MAEXP ⊆ EXPSPACE`**: enumerating Merlin's exponential witness and counting accepting random
coins of Arthur in place via `ComputableInSpaceWithOutput.majorityWith` and `.anyWith` decides
every language in `MAEXP` in deterministic exponential space. -/
theorem MAEXP_subset_EXPSPACE : MAEXP enc ⊆ EXPSPACE enc := by
  intro A hA
  obtain ⟨k, V, c, hV, hMA⟩ := mem_MAEXP_iff.mp hA
  let L : α → ℕ := fun a => (c + 1) * 2 ^ ((enc a).length ^ k + (enc a).length) + c
  have hL_ge (a : α) : c * 2 ^ (enc a).length ^ k + c ≤ L a := by
    have hpow : 2 ^ (enc a).length ^ k ≤ 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
    have hmul : c * 2 ^ (enc a).length ^ k ≤ (c + 1) * 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.mul_le_mul (Nat.le_succ c) hpow
    dsimp only [L]
    omega
  have hlen_le_L (a : α) : (enc a).length ≤ L a := by
    have h1 : (enc a).length ≤ 2 ^ (enc a).length := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (enc a).length ≤ 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
    have h3 : 2 ^ ((enc a).length ^ k + (enc a).length) ≤
        (c + 1) * 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
    dsimp only [L]
    omega
  have hlog_le_L (a : α) : Nat.log2 (enc a).length ≤ L a :=
    (Nat.log2_le_self _).trans (hlen_le_L a)
  have hexp_le_L (a : α) : (enc a).length ^ k + (enc a).length ≤ L a := by
    have h1 : (enc a).length ^ k + (enc a).length ≤ 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.lt_two_pow_self.le
    have h2 : 2 ^ ((enc a).length ^ k + (enc a).length) ≤
        (c + 1) * 2 ^ ((enc a).length ^ k + (enc a).length) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
    dsimp only [L]
    omega
  have hlen_nat : ComputableInSpaceWithOutput (fun a : α => (enc a).length) enc encNat L :=
    ((ComputableInSpaceWithOutput.of_inO ComputableInOWithOutput.lengthNat).of_encIn_eq enc
      fun a => (encBits_apply (enc a)).symm).mono_le fun a => by
        simpa only [encBits_apply] using hlen_le_L a
  have hexp_nat : ComputableInSpaceWithOutput (fun a : α => (enc a).length ^ k + (enc a).length)
      enc encNat L := by
    have _ := hlen_nat
    space
  have htwo_exp : ComputableInSpaceWithOutput
      (fun a : α => 2 ^ ((enc a).length ^ k + (enc a).length)) enc encNat L :=
    ComputableInSpaceWithOutput.budget_twoPow hexp_nat (.of_le hexp_le_L)
  have hL_nat : ComputableInSpaceWithOutput L enc encNat L := by
    have _ := htwo_exp
    space [L]
  have hL_unary : ComputableInSpaceWithOutput L enc encUnary L :=
    ComputableInSpaceWithOutput.budget_comp
      (ComputableInSpaceWithOutput.of_inO ComputableInOWithOutput.natToUnary) hL_nat (.refl L)
  have hm_outer : ComputableInSpaceWithOutput (fun a : α => 2 ^ L a) enc encNat L :=
    ComputableInSpaceWithOutput.budget_twoPow hL_nat (.refl L)
  have hm_inner : ComputableInSpaceWithOutput (fun p : ℕ × α => 2 ^ L p.2) (encProd encNat enc)
      encNat fun p => (encNat p.1).length + L p.2 :=
    hm_outer.comp_logSpace_context (ComputableInLogSpace.snd encNat enc)
      (.of_le fun _ => Nat.le_add_left _ _) hlog_le_L
  let S_pair (p : ℕ × α) : ℕ := 2 * (encNat p.1).length + L p.2 + 2
  let B_ctx (q : ℕ × (ℕ × α)) : ℕ := (encNat q.1).length + ((encNat q.2.1).length + L q.2.2)
  have hlog_pair (p : ℕ × α) : Nat.log2 (encProd encNat enc p).length ≤ S_pair p :=
    (log2_length_encProd_le encNat enc p).trans
      (by have := hlog_le_L p.2; dsimp only [S_pair]; omega)
  have hS_pair_le : (fun q : ℕ × (ℕ × α) => (encNat q.1).length + S_pair q.2) ≼ B_ctx :=
    .of_le_linear 2 2 fun q => by dsimp only [S_pair, B_ctx]; omega
  have hL_ctx : ComputableInSpaceWithOutput (fun q : ℕ × (ℕ × α) => L q.2.2)
      (encProd encNat (encProd encNat enc)) encUnary B_ctx :=
    (hL_unary.comp_logSpace_context (S := S_pair)
      ((ComputableInLogSpace.snd encNat enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encNat enc)))
      (.of_le fun q => by dsimp only [S_pair]; omega) hlog_pair).weaken hS_pair_le
  have ha_ctx : ComputableInSpaceWithOutput (fun q : ℕ × (ℕ × α) => q.2.2)
      (encProd encNat (encProd encNat enc)) enc B_ctx :=
    ((ComputableInSpaceWithOutput.budget_id (enc := enc) (.refl _)).comp_logSpace_context
      (S := S_pair)
      ((ComputableInLogSpace.snd encNat enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encNat enc)))
      (.of_le fun q => by have := hlen_le_L q.2.2; dsimp only [S_pair]; omega)
      hlog_pair).weaken hS_pair_le
  have hy_ctx : ComputableInSpaceWithOutput (fun q : ℕ × (ℕ × α) => q.2.1)
      (encProd encNat (encProd encNat enc)) encNat B_ctx :=
    ((ComputableInSpaceWithOutput.budget_id (enc := encNat) (.refl _)).comp_logSpace_context
      (S := S_pair)
      ((ComputableInLogSpace.fst encNat enc).comp'
        (ComputableInLogSpace.snd encNat (encProd encNat enc)))
      (.of_le fun q => by dsimp only [S_pair]; omega) hlog_pair).weaken hS_pair_le
  have hr_ctx : ComputableInSpaceWithOutput (fun q : ℕ × (ℕ × α) => q.1)
      (encProd encNat (encProd encNat enc)) encNat B_ctx :=
    ((ComputableInLogSpace.fst encNat (encProd encNat enc)).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)).weaken (.of_le_linear 2 2 fun q => by
        have h := hlog_pair q.2
        dsimp only [S_pair, B_ctx] at h ⊢
        omega)
  have hpad_ctx {z : ℕ × (ℕ × α) → ℕ}
      (hz : ComputableInSpaceWithOutput z (encProd encNat (encProd encNat enc)) encNat B_ctx) :
      ComputableInSpaceWithOutput (fun q => padBits (L q.2.2) (z q))
        (encProd encNat (encProd encNat enc)) encBits B_ctx := by
    have hbits : ComputableInSpaceWithOutput (fun q => (z q).bits)
        (encProd encNat (encProd encNat enc)) encBits B_ctx :=
      hz.of_enc_eq fun _ => rfl
    have hrep : ComputableInSpaceWithOutput (fun q => List.replicate (L q.2.2) false)
        (encProd encNat (encProd encNat enc)) encBits B_ctx :=
      ComputableInSpaceWithOutput.budget_bitsReplicate false hL_ctx
    have happ := ComputableInSpaceWithOutput.budget_bitsAppend hbits hrep
    exact ComputableInSpaceWithOutput.budget_comp_linear
      (ComputableInSpaceWithOutput.of_inO ComputableInDegree.bitsTake.inO_one)
      (ComputableInSpaceWithOutput.budget_prod happ hL_ctx)
  have hp_inner : ComputableInSpaceWithOutput
      (fun q : ℕ × (ℕ × α) => V (q.2.2, (padBits (L q.2.2) q.2.1, padBits (L q.2.2) q.1)))
      (encProd encNat (encProd encNat enc)) encBool B_ctx :=
    ComputableInSpaceWithOutput.budget_comp_linear (ComputableInSpaceWithOutput.of_inO hV)
      (ComputableInSpaceWithOutput.budget_prod ha_ctx
        (ComputableInSpaceWithOutput.budget_prod (hpad_ctx hy_ctx) (hpad_ctx hr_ctx)))
  have hp_outer : ComputableInSpaceWithOutput
      (fun p : ℕ × α => decide (2 ^ L p.2 < 2 * (List.range (2 ^ L p.2)).countP
        fun r => V (p.2, (padBits (L p.2) p.1, padBits (L p.2) r))))
      (encProd encNat enc) encBool fun p => (encNat p.1).length + L p.2 :=
    (hm_inner.majorityWith hp_inner).weaken (.of_le_linear 3 2 fun p => by
      have h := hlog_pair p
      dsimp only [S_pair] at h
      omega)
  have hf := hm_outer.anyWith hp_outer
  have hdec : A = {a | (List.range (2 ^ L a)).any (fun y =>
      decide (2 ^ L a < 2 * (List.range (2 ^ L a)).countP
        fun r => V (a, (padBits (L a) y, padBits (L a) r)))) = true} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    rw [any_range_padBits (L a) (fun u =>
      decide (2 ^ L a < 2 * (List.range (2 ^ L a)).countP
        fun r => V (a, (u, padBits (L a) r))))]
    have hcount (y : Fin (L a) → Bool) :
        (List.range (2 ^ L a)).countP (fun r => V (a, (List.ofFn y, padBits (L a) r))) =
          (univ.filter fun r : Fin (L a) → Bool =>
            V (a, (List.ofFn y, List.ofFn r)) = true).card :=
      countP_range_padBits (L a) fun v => V (a, (List.ofFn y, v))
    simp only [decide_eq_true_eq, hcount]
    constructor
    · intro ha
      obtain ⟨y, hy⟩ := (hMA a (L a) (hL_ge a)).1 ha
      have hpos : 0 < 2 ^ L a := Nat.two_pow_pos _
      exact ⟨y, by omega⟩
    · rintro ⟨y, hy⟩
      by_contra ha
      have hrej := (hMA a (L a) (hL_ge a)).2 ha y
      have hpart : (univ.filter fun r : Fin (L a) → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = true).card +
          (univ.filter fun r : Fin (L a) → Bool =>
          V (a, (List.ofFn y, List.ofFn r)) = false).card = 2 ^ L a := by
        have hdisj : Disjoint
            (univ.filter fun r : Fin (L a) → Bool => V (a, (List.ofFn y, List.ofFn r)) = true)
            (univ.filter fun r : Fin (L a) → Bool =>
              V (a, (List.ofFn y, List.ofFn r)) = false) := by
          rw [Finset.disjoint_filter]
          intro _ _ h1 h2
          rw [h1] at h2
          exact Bool.noConfusion h2
        have hunion :
            (univ.filter fun r : Fin (L a) → Bool => V (a, (List.ofFn y, List.ofFn r)) = true) ∪
            (univ.filter fun r : Fin (L a) → Bool => V (a, (List.ofFn y, List.ofFn r)) = false) =
            univ := by
          ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases V (a, (List.ofFn y, List.ofFn r)) <;> simp only [or_true, true_or]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      omega
  rw [hdec]
  refine DSPACE_two_pow_subset_EXPSPACE (h := fun n => n ^ k + n) (by fun_prop)
    (DSPACE_mono_of_le_mul_add (C := 2 * (c + 1) + 2 * c) (fun n => by
      have h1 : 1 ≤ 2 ^ (n ^ k + n) := Nat.one_le_two_pow
      nlinarith)
      (setOf_mem_DSPACE_of_computableInSpace hf
        (s := fun n => 2 * ((c + 1) * 2 ^ (n ^ k + n) + c)) fun a => by
          have := hlog_le_L a
          dsimp only [L] at this ⊢
          omega))

/-- **`MAEXP ⊄ MA`**: exponential Merlin–Arthur is not contained in polynomial Merlin–Arthur on
bit strings. If `MAEXP ⊆ MA`, then `PSPACE ⊆ MAEXP ⊆ MA`, so exponential padding
(`Cslib.Complexity.EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA`) yields
`EXPSPACE ⊆ MAEXP ⊆ MA ⊆ Σ₂ᵖ ⊆ PSPACE`, contradicting `Cslib.Complexity.PSPACE_ssubset_EXPSPACE`
[BuhrmanFortnowThierauf1998]. -/
theorem MAEXP_not_subset_MA : ¬ (MAEXP encBits ⊆ MA encBits) := by
  intro hsub
  have hMA_PSPACE : MA encBits ⊆ PSPACE encBits :=
    MA_subset_SigmaP_two.trans (SigmaP_subset_PSPACE 2)
  have hPSPACE_MA : PSPACE encBits ⊆ MA encBits := PSPACE_subset_MAEXP.trans hsub
  exact PSPACE_ssubset_EXPSPACE.2
    ((EXPSPACE_subset_MAEXP_of_PSPACE_subset_MA hPSPACE_MA).trans (hsub.trans hMA_PSPACE))

/-- **`MA ⊊ MAEXP`**: polynomial Merlin–Arthur is strictly contained in exponential Merlin–Arthur
on bit strings [BuhrmanFortnowThierauf1998]. -/
theorem MA_ssubset_MAEXP : MA encBits ⊂ MAEXP encBits :=
  MA_subset_MAEXP.ssubset_of_ne fun h => MAEXP_not_subset_MA h.symm.subset

end Cslib.Complexity
