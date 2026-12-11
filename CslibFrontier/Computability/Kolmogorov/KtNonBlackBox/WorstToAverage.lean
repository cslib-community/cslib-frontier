/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Distinguisher
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.PaddedKt
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.List.Binary.Bits
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Regime-parametric worst-case to average-case reductions (`GapMINKT`, `GapMKtP`), after Hirahara

This module formalizes regime-parametric `PromiseCoRP` worst-case to average-case reductions for
`GapMINKT` (after [Hirahara, Theorem 1.1][Hirahara2018]) and, using the `GapMKtP` formulation
([Oliveira and Santhanam][OliveiraSanthanam2018]), an original adaptation to Levin's `Kt`. It is a
regime-parametric step rather than the faithful [Hirahara, Theorem 1.1][Hirahara2018] itself (see
`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP` for the three deviations), connecting
`Cslib.Complexity.DistNP`, `Cslib.Complexity.AvgP`, and `Cslib.Complexity.PromiseCoRP`
(`⊆ PromiseBPP`) via `CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Distinguisher` and
`CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.PaddedKt`. Concrete non-vacuous regimes on
`sudanHadamardNWScheme` live in
`CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.SudanHadamardRegime`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.GapMINKTRegime`: parameter regime certifying that a
  `PolyTimeNWScheme` compresses `GapMINKT σ τ` instances.
* `Cslib.Kolmogorov.KtNonBlackBox.GapMKtPRegime`: parameter regime certifying that a
  `PolyTimeNWScheme` compresses `GapMKtP s₁ s₂` instances.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP`,
  `Cslib.Kolmogorov.KtNonBlackBox.gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP`:
  `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` (`⊆ PromiseBPP`) from `PaddedKt.paddedMINKTProblem
  ∈ AvgP` (or `DistNP ⊆ AvgP`) and a `GapMINKTRegime`.
* `Cslib.Kolmogorov.KtNonBlackBox.gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP`:
  `GapMKtP s₁ s₂ hs ∈ PromiseCoRP encBits` from `PaddedKt.paddedMKtPProblem ∈ AvgP` and a
  `GapMKtPRegime`.

## References

* [A. Bogdanov, L. Trevisan, *Average-Case Complexity*][BogdanovTrevisan2006]
* [S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*][Hirahara2018]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural Problems*]
  [OliveiraSanthanam2018]
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime Universal Finset

/-! ### Prefix-take, bounded-search, and 3-seed amplification helpers -/

@[fun_prop]
private theorem computableInPolyTime_unary_size {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a => (f a).size) enc encUnary := by
  have _ := binary_size
  have _ := unary_to_binary
  polytime

private theorem clog_two_succ_le (t : ℕ) : Nat.clog 2 (t + 1) ≤ Nat.clog 2 t + 1 := by
  have hle : t + 1 ≤ 2 ^ (Nat.clog 2 t + 1) := by
    rw [pow_succ']
    have := Nat.le_pow_clog Nat.one_lt_two t
    have := Nat.one_le_two_pow (n := Nat.clog 2 t)
    omega
  exact (Nat.clog_mono_right 2 hle).trans_eq (Nat.clog_pow _ _ Nat.one_lt_two)

private theorem mul_pow_le_two_pow_clog (C D M L : ℕ) :
    C * (2 ^ M) ^ D * L ^ D ≤ 2 ^ (Nat.clog 2 C + D * M + D * Nat.clog 2 L) := by
  rw [pow_add, pow_add, mul_comm D M, mul_comm D (Nat.clog 2 L), pow_mul, pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two C))
    (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two L) D)

private theorem exists_timeBoundedAt_take_le :
    ∃ (C_take D_take c_take : ℕ), 1 ≤ C_take ∧ 1 ≤ D_take ∧
      ∀ {y : List Bool} {n t_y B : ℕ},
        timeBoundedAt t_y y ≤ B →
        let k_ty := Nat.clog 2 (t_y + 1)
        let t_take := C_take * (2 ^ max n.size k_ty) ^ D_take *
          (2 * n.size + 2 * k_ty + B + 4) ^ D_take
        timeBoundedAt t_take (y.take n) ≤ (2 * n.size + 2 * k_ty + B + c_take : ℕ) := by
  let encArg : (ℕ × ℕ × List Bool) ↪ List Bool := encProd encNat (encProd encUnary encBits)
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hf : ComputableInPolyTime
      (fun q : (ℕ × ℕ × List Bool) × ℕ =>
        ((universalTMRunFor q.1.2.2 q.2).getD []).take
          (BitString.boundedBinaryValue q.2 q.1.1.bits.reverse))
      (encProd encArg encUnary) encBits := by
    polytime
  have hν : ComputableInPolyTime (fun a : ℕ × ℕ × List Bool => max a.1.bits.length a.2.1)
      encArg encUnary := by
    polytime
  obtain ⟨C, D, c_sim, hC, hD, hpad⟩ := exists_timeBoundedAt_le_of_computableInO_pad hf hν
  refine ⟨C, D, c_sim + 2, hC, hD, fun {y n t_y B} htb => ?_⟩
  dsimp only
  obtain ⟨p, hplen, hp⟩ := timeBoundedAt_le_natCast_iff.mp htb
  let k_ty := Nat.clog 2 (t_y + 1)
  have ht_le : t_y ≤ 2 ^ max n.bits.length k_ty :=
    (le_trans (Nat.le_succ t_y) (Nat.le_pow_clog Nat.one_lt_two _)).trans
      (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hrun_eq : universalTMRunFor p (2 ^ max n.bits.length k_ty) = some y :=
    universalTMRunFor_mono p ht_le (by simpa [universalTM_runFor] using hp)
  let a : ℕ × ℕ × List Bool := (n, k_ty, p)
  have ha_len : (encArg a).length ≤ 2 * n.size + 2 * k_ty + B + 2 := by
    enc_len [encArg, a, encNat_apply, Nat.size_eq_bits_len]
  have hT_le : C * (2 ^ max a.1.bits.length a.2.1) ^ D * ((encArg a).length + 1) ^ D ≤
      C * (2 ^ max n.size k_ty) ^ D * (2 * n.size + 2 * k_ty + B + 4) ^ D := by
    have hsz : n.bits.length = n.size := Nat.size_eq_bits_len n
    dsimp only [a] at ha_len ⊢
    rw [hsz]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) D)
  have h1 := (timeBoundedAt_anti hT_le).trans (hpad a)
  rw [show ((universalTMRunFor a.2.2 (2 ^ max a.1.bits.length a.2.1)).getD []).take
      (BitString.boundedBinaryValue (2 ^ max a.1.bits.length a.2.1) a.1.bits.reverse) = y.take n
    from by
      dsimp only [a]
      rw [hrun_eq, Option.getD_some, BitString.boundedBinaryValue_two_pow_bits_reverse
        (le_max_left _ _)]] at h1
  exact h1.trans (Nat.cast_le.mpr (by omega))

private theorem exists_levinKt_take_le :
    ∃ (D_take c_take : ℕ), 1 ≤ D_take ∧
      ∀ {y : List Bool} {n B : ℕ},
        levinKt y ≤ B →
        levinKt (y.take n) ≤ ((D_take + 3) * B + (D_take + 2) * n.size +
          D_take * Nat.clog 2 (2 * n.size + 2 * B + 3) + c_take : ℕ) := by
  obtain ⟨C, D, c, _, hD, htake⟩ := exists_timeBoundedAt_take_le
  refine ⟨D, c + Nat.clog 2 C + 3 * D + 4, hD, fun {y n B} hlev => ?_⟩
  obtain ⟨p, t_y, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat y
  have hpB : p.length + Nat.clog 2 t_y ≤ B := hopt ▸ levinKtNat_le_iff.mpr hlev
  have htb : timeBoundedAt t_y y ≤ B :=
    timeBoundedAt_le_natCast_iff.mpr ⟨p, le_trans (Nat.le_add_right _ _) hpB, hp_run⟩
  have hkB : Nat.clog 2 (t_y + 1) ≤ B + 1 := (clog_two_succ_le t_y).trans (by omega)
  let k_ty := Nat.clog 2 (t_y + 1)
  let t_take := C * (2 ^ max n.size k_ty) ^ D * (2 * n.size + 2 * k_ty + B + 4) ^ D
  have hclog_take : Nat.clog 2 t_take ≤
      Nat.clog 2 C + D * max n.size k_ty + D * Nat.clog 2 (2 * n.size + 2 * k_ty + B + 4) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (mul_pow_le_two_pow_clog C D _ _)
  have hclog_arg : Nat.clog 2 (2 * n.size + 2 * k_ty + B + 4) ≤
      Nat.clog 2 (2 * n.size + 2 * B + 3) + 2 := by
    have h1 : 2 * n.size + 2 * k_ty + B + 4 ≤ 2 ^ (Nat.clog 2 (2 * n.size + 2 * B + 3) + 2) := by
      rw [pow_add]
      have := Nat.le_pow_clog Nat.one_lt_two (2 * n.size + 2 * B + 3)
      omega
    exact (Nat.clog_mono_right 2 h1).trans_eq (Nat.clog_pow _ _ Nat.one_lt_two)
  have hmax : max n.size k_ty ≤ n.size + B + 1 := max_le (by omega) (by omega)
  have hle_enn := (levinKt_le_timeBoundedAt_add t_take (y.take n)).trans
    (add_le_add (htake (y := y) (n := n) (t_y := t_y) (B := B) htb) le_rfl)
  rw [← Nat.cast_add] at hle_enn
  exact hle_enn.trans (Nat.cast_le.mpr (by nlinarith))

/-- Deterministic bounded search for `MINKT` up to `2 ^ (i.size + 1) ≤ i.time`. -/
private def boundedSearchMINKT (i : MINKT.Instance) : Bool :=
  (List.range i.time).any fun j =>
    decide ((Cslib.Complexity.Ladner.word j).length ≤ i.size) &&
      decide (universalTMRunFor (Cslib.Complexity.Ladner.word j) i.time = some i.string)

private theorem computableInPolyTime_boundedSearchMINKT :
    ComputableInPolyTime boundedSearchMINKT MINKT.enc encBool := by
  unfold boundedSearchMINKT
  simp only [← beq_eq_decide]
  fun_prop

private theorem boundedSearchMINKT_eq_true_iff_of_two_pow_le {i : MINKT.Instance}
    (ht : 0 < i.time) (hs : i.size + 1 ≤ Nat.log 2 i.time) :
    boundedSearchMINKT i = true ↔ i ∈ MINKT := by
  have hpow : 2 ^ (i.size + 1) ≤ i.time :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two ht.ne').mp hs
  dsimp only [boundedSearchMINKT]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    MINKT.mem_iff_exists_program]
  refine ⟨fun ⟨j, _, hlen, hrun⟩ =>
      ⟨Cslib.Complexity.Ladner.word j, hlen, by simpa [universalTM_runFor] using hrun⟩,
    fun ⟨p, hplen, hp⟩ => ⟨Cslib.Complexity.Ladner.index p, ?_, ?_, ?_⟩⟩
  · have hidx := Cslib.Complexity.Ladner.index_add_two_le p
    have hp1 : 2 ^ (p.length + 1) ≤ 2 ^ (i.size + 1) :=
      Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hplen 1)
    omega
  · simpa [Cslib.Complexity.Ladner.word_index] using hplen
  · simpa [Cslib.Complexity.Ladner.word_index, universalTM_runFor] using hp

private theorem finite_listBool_lt (N₀ : ℕ) : {x : List Bool | x.length < N₀}.Finite := by
  have hsub : {x : List Bool | x.length < N₀} ⊆
      ↑((Finset.range N₀).biUnion fun k =>
        (Finset.univ : Finset (Fin k → Bool)).image List.ofFn) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨x.length, hx, BitString.ofList x.length x, BitString.ofFn_ofList rfl⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

private theorem computableInPolyTime_of_finite_exceptions {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {b : β} (hf : {a : α | f a ≠ b}.Finite) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_exists_finite_ne ⟨b, hf⟩
  exact ⟨fun _ => c, fun _ => 0, by fun_prop, by fun_prop, hc⟩

private noncomputable def decSmallMINKT (N₀ : ℕ) (i : MINKT.Instance) : Bool :=
  if i.string.length < N₀ ∧ i.size < N₀ + copyOverhead ∧
      i.time < 2 ^ (N₀ + copyOverhead + 1) then
    @decide (i ∈ MINKT) (Classical.propDecidable _)
  else true

private theorem decSmallMINKT_polyTime (N₀ : ℕ) :
    ComputableInPolyTime (decSmallMINKT N₀) MINKT.enc encBool := by
  apply computableInPolyTime_of_finite_exceptions (b := true)
  have hbox : ({x : List Bool | x.length < N₀} ×ˢ
      (Set.Iio (N₀ + copyOverhead) ×ˢ Set.Iio (2 ^ (N₀ + copyOverhead + 1)))).Finite :=
    (finite_listBool_lt N₀).prod ((Set.finite_Iio _).prod (Set.finite_Iio _))
  let toTuple : MINKT.Instance → List Bool × ℕ × ℕ := fun i => (i.string, i.size, i.time)
  have hinj : Function.Injective toTuple := fun i j h => by
    cases i
    cases j
    simp only [toTuple, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  refine (hbox.preimage (fun _ _ _ _ h => hinj h)).subset fun i hi => ?_
  simp only [decSmallMINKT, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hi
  exact hi.1

private theorem decSmallMINKT_eq_decide {N₀ : ℕ} {i : MINKT.Instance}
    (hlen : i.string.length < N₀) (hs : i.size < i.string.length + copyOverhead)
    (hlog : ¬ (i.size + 1 ≤ Nat.log 2 i.time)) :
    decSmallMINKT N₀ i = @decide (i ∈ MINKT) (Classical.propDecidable _) := by
  have hlt_s : i.size < N₀ + copyOverhead := by omega
  have hlt_t : i.time < 2 ^ (N₀ + copyOverhead + 1) := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two i.time
    have hpow : 2 ^ (Nat.log 2 i.time + 1) ≤ 2 ^ (N₀ + copyOverhead + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    omega
  simp only [decSmallMINKT, hlen, hlt_s, hlt_t, and_self, ↓reduceIte]

private noncomputable def decSmallMKtP (N₀ : ℕ) (s₁ : ℕ → ℕ) (x : List Bool) : Bool :=
  if x.length < N₀ then @decide (levinKt x ≤ s₁ x.length) (Classical.propDecidable _)
  else true

private theorem decSmallMKtP_polyTime (N₀ : ℕ) (s₁ : ℕ → ℕ) :
    ComputableInPolyTime (decSmallMKtP N₀ s₁) encBits encBool := by
  apply computableInPolyTime_of_finite_exceptions (b := true)
  refine (finite_listBool_lt N₀).subset fun x hx => ?_
  simp only [decSmallMKtP, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hx
  exact hx.1

private theorem card_filter_threeSeeds_le {ℓ : ℕ} (bad : (Fin ℓ → Bool) → Bool)
    (p_len : ℕ) (hp : 3 * ℓ ≤ p_len)
    (hdetect : (1 / 4 : ℝ) ≤ Finset.dens {z : Fin ℓ → Bool | bad z = true}) :
    2 ^ p_len ≤ 2 * (Finset.univ.filter fun r : Fin p_len → Bool =>
      (!(bad (BitString.ofList ℓ (((List.ofFn r).drop (0 * ℓ)).take ℓ)) ||
        bad (BitString.ofList ℓ (((List.ofFn r).drop (1 * ℓ)).take ℓ)) ||
        bad (BitString.ofList ℓ (((List.ofFn r).drop (2 * ℓ)).take ℓ)))) = false).card := by
  let sl (r : Fin p_len → Bool) (j : ℕ) :=
    BitString.ofList ℓ (((List.ofFn r).drop (j * ℓ)).take ℓ)
  let acc (r : Fin p_len → Bool) : Bool := !(bad (sl r 0) || bad (sl r 1) || bad (sl r 2))
  let g (w : List Bool) : Prop :=
    ∀ j : Fin 3, bad (BitString.ofList ℓ ((w.drop (j.val * ℓ)).take ℓ)) = false
  have hcard_split {m : ℕ} (f : (Fin m → Bool) → Bool) :
      #{u : Fin m → Bool | f u = true} + #{u : Fin m → Bool | f u = false} = 2 ^ m := by
    rw [show (Finset.univ.filter fun u => f u = false) = Finset.univ.filter fun u => ¬ f u = true
        from Finset.ext fun _ => by simp,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hgood_card : #{z : BitString ℓ | bad z = false} * 4 ≤ 3 * 2 ^ ℓ := by
    have hsum : #{z : BitString ℓ | bad z = true} + #{z : BitString ℓ | bad z = false} = 2 ^ ℓ :=
      hcard_split bad
    rw [Finset.dens_eq_card_div_card] at hdetect
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, NNRat.cast_div,
      NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hdetect
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hdetect
    have : 1 * 2 ^ ℓ ≤ #{z : BitString ℓ | bad z = true} * 4 := by exact_mod_cast hdetect
    omega
  have htake_eq :
      #{r | acc r = true} = #{r : Fin p_len → Bool | g ((List.ofFn r).take (3 * ℓ))} := by
    refine congrArg Finset.card (Finset.ext fun r => ?_)
    have hslice (j : ℕ) (hj : (j + 1) * ℓ ≤ 3 * ℓ) :
        (((List.ofFn r).take (3 * ℓ)).drop (j * ℓ)).take ℓ =
          ((List.ofFn r).drop (j * ℓ)).take ℓ := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.le_sub_of_add_le (by linarith))]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, acc, sl, Bool.not_eq_true',
      Bool.or_eq_false_eq_eq_false_and_eq_false, g, Fin.forall_fin_succ, Fin.isValue, Fin.val_zero,
      Fin.val_succ, IsEmpty.forall_iff, and_true, and_assoc,
      hslice 0 (by omega), hslice 1 (by omega), hslice 2 (by omega)]
  have hblock_eq : #{u : BitString (3 * ℓ) | g (List.ofFn u)} =
      #{u : BitString (3 * ℓ) | ∀ j : Fin 3, bad (BitString.block u j) = false} := by
    refine congrArg Finset.card (Finset.ext fun u => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    refine forall_congr' fun j => (congrArg (fun z => bad z = false) (funext fun k => ?_)).to_iff
    have hk : j.val * ℓ + k.val < 3 * ℓ := by nlinarith [j.isLt, k.isLt]
    simp only [BitString.ofList, BitString.block, List.getD_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, List.getElem?_ofFn, k.isLt, hk, ↓reduceIte, ↓reduceDIte, Option.getD_some,
      finProdFinEquiv, Equiv.coe_fn_mk]
    exact congrArg u (Fin.ext (by ring))
  have hcube := Nat.pow_le_pow_left hgood_card 3
  rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_comm ℓ 3] at hcube
  have hmul := Nat.mul_le_mul_left (2 ^ (p_len - 3 * ℓ))
    (by omega : 2 * #{z : BitString ℓ | bad z = false} ^ 3 ≤ 2 ^ (3 * ℓ))
  rw [← pow_add, Nat.sub_add_cancel hp] at hmul
  have hacc : #{r | acc r = true} = 2 ^ (p_len - 3 * ℓ) * #{z : BitString ℓ | bad z = false} ^ 3 :=
    by rw [htake_eq, BitString.card_filter_take hp g, hblock_eq,
      BitString.card_filter_forall_block 3 ℓ (fun z => bad z = false)]
  have htot := hcard_split acc
  change 2 ^ p_len ≤ 2 * #{r | acc r = false}
  linarith only [htot, hmul, hacc]

private abbrev genClogT {α : Type} (C_g D_g : ℕ) (scaleOf lenOf kOf : α → ℕ) (a : α) : ℕ :=
  Nat.clog 2 C_g + D_g * max (scaleOf a).size (kOf a) + D_g * Nat.clog 2 (lenOf a + 1)

private abbrev recBoundBase (S : PolyTimeNWScheme) (r progLen T : ℕ) : ℕ :=
  S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
    2 * r.size + 4 * progLen + 2 * T.size

private abbrev recTime (S : PolyTimeNWScheme) (p_rec : Polynomial ℕ) (r progLen T : ℕ) : ℕ :=
  p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
    2 * r.size + 2 * progLen + T + 2)

private theorem recBoundBase_and_recTime_mono (S : PolyTimeNWScheme) (r : ℕ) (p_rec : Polynomial ℕ)
    {p₁ p₂ T₁ T₂ : ℕ} (hp : p₁ ≤ p₂) (hT : T₁ ≤ T₂) :
    recBoundBase S r p₁ T₁ ≤ recBoundBase S r p₂ T₂ ∧
      recTime S p_rec r p₁ T₁ ≤ recTime S p_rec r p₂ T₂ := by
  have hTs : T₁.size ≤ T₂.size := Nat.size_le_size hT
  refine ⟨?_, p_rec.monotone_eval (by omega)⟩
  dsimp only [recBoundBase]
  omega

private theorem take_ofFn_ofList_self {m : ℕ} {s : List Bool} (hs : s.length ≤ m) :
    (List.ofFn (BitString.ofList m s)).take s.length = s := by
  have hx : List.ofFn (BitString.ofList s.length s) = s := BitString.ofFn_ofList rfl
  simpa only [hx] using BitString.take_ofFn_ofList hs (BitString.ofList s.length s)

private theorem nwSlice_setup (S : PolyTimeNWScheme) {L : DistProblem}
    (hens : L.ens = BoundedHalting.uniformBH) {H : List Bool × ℕ → Option Bool}
    (hH : L.IsErrorlessScheme H) {r θ t : ℕ} (hθ_lt : θ + 2 < S.m r)
    (hdec : (S.C r).ListDecodes (1 / 2 - 1 / (4 * S.m r))) :
    θ < S.m r - 2 ∧
      ((Finset.dens {y : Fin (S.m r) → Bool |
        H (PaddedKt.encode θ (List.ofFn y) t, 256 * (S.m r + 1) ^ 4) = none} : ℝ) ≤ 1 / 4) ∧
      (S.C r).ListDecodes
        (1 / 2 - ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) / S.m r) := by
  have hnone := PaddedKt.dens_none_le_of_isErrorlessScheme hens hH (θ := θ) (m := S.m r) (t := t)
    (c_inv := 4) (k_conf := 256 * (S.m r + 1) ^ 4) (by decide) (by omega) (by omega)
  have hdec' : (S.C r).ListDecodes
      (1 / 2 - ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) / S.m r) := by
    have hnorm : ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) = 1 / 4 := by norm_num
    have hfrac : (1 / 2 - (1 / 4 : ℝ) / S.m r) = 1 / 2 - 1 / (4 * S.m r) := by ring
    rwa [hnorm, hfrac]
  exact ⟨by omega, by simpa only [Nat.cast_ofNat, one_div] using hnone, hdec'⟩

private theorem mem_PromiseCoRP_of_threeSeedNW {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} (S : PolyTimeNWScheme)
    {H : List Bool × ℕ → Option Bool}
    (hH_poly : ComputableInPolyTime H (encProd encBits encUnary) (encOption encBool))
    {str : α → List Bool} (hstr : ComputableInPolyTime str enc encBits)
    {scaleOf evalTheta evalTslice : α → ℕ}
    (hscale : ComputableInPolyTime scaleOf enc encUnary)
    (hθ : ComputableInPolyTime evalTheta enc encUnary)
    (hTslice : ComputableInPolyTime evalTslice enc encUnary)
    {detOpt : α → Option Bool}
    (hdetOpt : ComputableInPolyTime detOpt enc (encOption encBool))
    (hyes : ∀ a ∈ Q.yes, detOpt a = some true ∨ (detOpt a = none ∧
      ∀ z : Fin (S.ℓ (scaleOf a)) → Bool,
        H (PaddedKt.encode (evalTheta a)
          (List.ofFn (generator (S.D (scaleOf a))
            ((S.C (scaleOf a)).encode (BitString.ofList (S.msgLen (scaleOf a)) (str a))) z))
          (evalTslice a), 256 * (S.m (scaleOf a) + 1) ^ 4) ≠ some false))
    (hno : ∀ a ∈ Q.no, detOpt a = some false ∨ (detOpt a = none ∧
      (1 / 4 : ℝ) ≤ Finset.dens {z : Fin (S.ℓ (scaleOf a)) → Bool |
        H (PaddedKt.encode (evalTheta a)
          (List.ofFn (generator (S.D (scaleOf a))
            ((S.C (scaleOf a)).encode (BitString.ofList (S.msgLen (scaleOf a)) (str a))) z))
          (evalTslice a), 256 * (S.m (scaleOf a) + 1) ^ 4) = some false})) :
    Q ∈ PromiseCoRP enc := by
  have hℓ_s := S.polyTime_ℓ.comp hscale
  have hm_s := S.polyTime_m.comp hscale
  obtain ⟨p, hp⟩ := (show ComputableInPolyTime (fun a => 3 * S.ℓ (scaleOf a)) enc encUnary by
    polytime).polyBounded_length.exists_polynomial
  let yBitsOf (j : ℕ) (ac : α × List Bool) : List Bool :=
    List.ofFn (generator (S.D (scaleOf ac.1))
      ((S.C (scaleOf ac.1)).encode (BitString.ofList (S.msgLen (scaleOf ac.1)) (str ac.1)))
      (BitString.ofList (S.ℓ (scaleOf ac.1))
        ((ac.2.drop (j * S.ℓ (scaleOf ac.1))).take (S.ℓ (scaleOf ac.1)))))
  let checkSeed (ac : α × List Bool) (j : ℕ) : Bool :=
    decide (H (PaddedKt.encode (evalTheta ac.1) (yBitsOf j ac) (evalTslice ac.1),
      256 * (S.m (scaleOf ac.1) + 1) ^ 4) = some false)
  let V (ac : α × List Bool) : Bool :=
    if decide (detOpt ac.1 = some true) then true
    else if decide (detOpt ac.1 = some false) then false
    else !(checkSeed ac 0 || checkSeed ac 1 || checkSeed ac 2)
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) encBool := by
    have hdec (b : Bool) : ComputableInPolyTime (fun o : Option Bool => decide (o = some b))
        (encOption encBool) encBool := of_finite _
    have hcheck (j : ℕ) : ComputableInPolyTime (fun ac => checkSeed ac j)
        (encProd enc encBits) encBool := by
      have _ := S.polyTime_generator
      have _ := BoundedHalting.lenWord_polyTime
      have henc := (BoundedHalting.encode_polyTime (enc := encProd enc encBits)
        (c := fun ac => BoundedHalting.lenWord (evalTheta ac.1)) (z := yBitsOf j)
        (t := fun ac => evalTslice ac.1) (by polytime) (by polytime [yBitsOf]) (by polytime)
        ).of_enc_eq (g := fun ac => PaddedKt.encode (evalTheta ac.1) (yBitsOf j ac)
          (evalTslice ac.1)) fun _ => congrArg encBits (PaddedKt.encode_eq _ _ _)
      exact (hdec false).comp' (hH_poly.comp' (henc.prod (by polytime)))
    have hdet1 := hdetOpt.comp' (fst enc encBits)
    exact ite' ((hdec true).comp' hdet1) (const true) (ite' ((hdec false).comp' hdet1) (const false)
      (bool_not.comp' (bool_or.comp' ((bool_or.comp' ((hcheck 0).prod (hcheck 1))).prod
        (hcheck 2)))))
  refine mem_PromiseCoRP_iff.mpr ⟨p, V, hV_poly, fun a ha r_bits => ?_, fun a ha => ?_⟩
  · rcases hyes a ha with hd | ⟨hd, hnw⟩
    · simp only [V, hd, decide_true, ↓reduceIte]
    · simp only [V, hd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, checkSeed,
        yBitsOf, Bool.not_eq_true', Bool.or_eq_false_eq_eq_false_and_eq_false,
        decide_eq_false_iff_not]
      exact ⟨⟨hnw _, hnw _⟩, hnw _⟩
  · rcases hno a ha with hd | ⟨hd, hnw⟩
    · rw [Finset.filter_eq_self.mpr fun _ _ => by simp [V, hd], Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      omega
    · let bad (z : Fin (S.ℓ (scaleOf a)) → Bool) := decide (H (PaddedKt.encode (evalTheta a)
        (List.ofFn (generator (S.D (scaleOf a))
          ((S.C (scaleOf a)).encode (BitString.ofList (S.msgLen (scaleOf a)) (str a))) z))
        (evalTslice a), 256 * (S.m (scaleOf a) + 1) ^ 4) = some false)
      refine (card_filter_threeSeeds_le bad (p.eval (enc a).length) (by simpa using hp a)
        (by simpa [bad] using hnw)).trans (Nat.mul_le_mul_left 2
        (Finset.card_le_card fun r_bits hr => by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, V, hd, reduceCtorEq,
            decide_false, Bool.false_eq_true, ↓reduceIte, checkSeed, yBitsOf, bad] using hr))

/-! ### Parameter Regimes and `GapMINKT` / `GapMKtP ∈ PromiseCoRP ⊆ PromiseBPP` -/

/-- Parameter regime certifying that a uniform polynomial-time NW scheme `S : PolyTimeNWScheme`
compresses `GapMINKT σ τ` instances:
* `scale n s` selects a scale `r` in polynomial time (in unary) with `n ≤ S.msgLen r` and
  `(S.C r).ListDecodes (1 / 2 - 1 / (4 * S.m r))`;
* `τ n t ≥ n + 1` everywhere (so `s ≥ n + copyOverhead` contains no NO-instances);
* for every fixed `universalTM` simulation and NW reconstruction overhead, for all sufficiently
  large `n` and non-trivial instances (`0 < t`, `s < n + copyOverhead`, `¬ (s + 1 ≤ Nat.log 2 t)`),
  the YES-threshold `θ` stays below `S.m r - 2` while `σ n s` dominates `B_uncond + take_overhead`
  and `τ n t` dominates the reconstruction-and-take clock `t_take`. -/
structure GapMINKTRegime (S : PolyTimeNWScheme) (σ τ : ℕ → ℕ → ℕ) where
  /-- Polynomial-time scale selector from `(n, s)`. -/
  scale : ℕ → ℕ → ℕ
  /-- `scale` is computable in polynomial time in unary. -/
  polyTime_scale :
    ComputableInPolyTime (fun p : ℕ × ℕ => scale p.1 p.2) (encProd encUnary encUnary) encUnary
  /-- List-decoding radius `1 / 2 - 1 / (4 * S.m r)` at `r = scale n s`. -/
  listDecodes : ∀ n s, (S.C (scale n s)).ListDecodes (1 / 2 - 1 / (4 * S.m (scale n s)))
  /-- Target strings of length `n` pad into `S.msgLen (scale n s)` bits. -/
  msgLen_ge : ∀ n s, n ≤ S.msgLen (scale n s)
  /-- `τ n t ≥ n + 1` so `K^{τ(n,t)}(x) ≤ n + copyOverhead` unconditionally. -/
  tau_ge : ∀ n t, n + 1 ≤ τ n t
  /-- Eventual compressing, NO-gap, and clock-domination inequalities for any fixed simulator and
  reconstruction overheads: `p_rec, c_rec` come from
  `S.nonBlackBox_uncond_gapMINKT_of_zeroErrorHeuristic`; `C_gen, D_gen, c_gen` from
  `S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list`; `C_prog, C_time, D_time` from
  `exists_padded_distinguisher_of_polyTime`; and `C_take, D_take, c_take` from
  `exists_timeBoundedAt_take_le`. -/
  regime_eventually :
    ∀ (p_rec : Polynomial ℕ)
      (c_rec C_gen D_gen c_gen C_prog C_time D_time C_take D_take c_take : ℕ),
      ∃ N₀ : ℕ, ∀ n t s : ℕ, N₀ ≤ n → 0 < t → s < n + copyOverhead → ¬ (s + 1 ≤ Nat.log 2 t) →
        let r := scale n s
        let k_t := Nat.clog 2 (t + 1)
        let len := 2 * r.size + 2 * s + 2 * k_t + S.ℓ r + 3
        let padExp := max (Nat.clog 2 (S.m r + 1))
          (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1))
        let θ := 2 * r.size + 2 * s + 2 * k_t + S.ℓ r + c_gen
        let progLen := C_prog * (θ.size + padExp.size + 1) ^ 2
        let T_step := C_time * (2 ^ padExp) ^ D_time * (S.m r + θ.size + padExp.size + 1) ^ D_time
        let B_uncond := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 4 * progLen + 2 * T_step.size + c_rec
        let t_min := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * progLen + T_step + 2)
        let k_tmin := Nat.clog 2 (t_min + 1)
        let t_take := C_take * (2 ^ max n.size k_tmin) ^ D_take *
          (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
        θ + 2 < S.m r ∧
        B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ σ n s ∧
        t_take ≤ τ n t

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMINKT`, after
[Hirahara, Theorem 1.1][Hirahara2018]. A step, not the cited theorem.

This theorem assumes `PaddedKt.paddedMINKTProblem ∈ AvgP` and a fixed `GapMINKTRegime S σ τ`,
deviating from [Hirahara, Theorem 1.1][Hirahara2018] in three ways:
* The conclusion is `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` (`⊆ PromiseBPP MINKT.enc`),
  whereas [Hirahara, Theorem 1.1][Hirahara2018] proves `pr-ZPP`.
* The gap parameters `(σ, τ)` are fixed before quantifying over arbitrary polynomial-time
  errorless heuristics in `AvgP`, so every `GapMINKTRegime S σ τ` forces superpolynomial `τ` and
  eventually `σ n s ≥ D * s` for every simulator exponent `D`, whereas
  [Hirahara, Theorem 1.1][Hirahara2018] allows polynomial `τ` and an additive `s + Õ(√s)` gap.
* In particular, `sudanHadamardGapMINKTRegime` (in `SudanHadamardRegime`) witnesses a concrete
  non-vacuous regime (`sudanHadamardSigma`, `sudanHadamardTau`) on `sudanHadamardNWScheme` with
  superpolynomial `τ` and superlinear `σ`. -/
theorem gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP {S : PolyTimeNWScheme}
    {σ τ : ℕ → ℕ → ℕ} {hσ : ∀ n s, s ≤ σ n s} {hτ : ∀ n t, t ≤ τ n t}
    (hAvg : PaddedKt.paddedMINKTProblem ∈ AvgP) (hReg : GapMINKTRegime S σ τ) :
    GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc := by
  obtain ⟨H, hH⟩ := hAvg
  obtain ⟨p_rec, c_rec, _, _, _, _, _, _, hgap⟩ :=
    S.nonBlackBox_uncond_gapMINKT_of_zeroErrorHeuristic
  obtain ⟨C_g, D_g, c_g, _, _, hgen_list⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list
  obtain ⟨C_take, D_take, c_take, _, _, htake⟩ := exists_timeBoundedAt_take_le
  let padBound (m : ℕ) : ℕ := (m + 1) + (C_g + D_g * (S.scaleBound.eval m + m) + D_g * (m + 4))
  have hpadBound_poly : ComputableInPolyTime padBound encUnary encUnary := by
    have _ := unary_eval S.scaleBound
    polytime [padBound]
  obtain ⟨C_prog, C_time, D_time, _, _, _, hdist⟩ :=
    exists_padded_distinguisher_of_polyTime hH.polyTime hpadBound_poly
  obtain ⟨N₀, hN₀⟩ := hReg.regime_eventually p_rec c_rec C_g D_g c_g
    C_prog C_time D_time C_take D_take c_take
  let scaleInst (i : MINKT.Instance) : ℕ := hReg.scale i.string.length i.size
  let evalKt (i : MINKT.Instance) : ℕ := Nat.clog 2 (i.time + 1)
  let evalLen (i : MINKT.Instance) : ℕ :=
    2 * (scaleInst i).size + 2 * i.size + 2 * evalKt i + S.ℓ (scaleInst i) + 3
  let evalPadExp (i : MINKT.Instance) : ℕ :=
    max (Nat.clog 2 (S.m (scaleInst i) + 1)) (genClogT C_g D_g scaleInst evalLen evalKt i)
  let evalTheta (i : MINKT.Instance) : ℕ :=
    2 * (scaleInst i).size + 2 * i.size + 2 * evalKt i + S.ℓ (scaleInst i) + c_g
  let evalUb (i : MINKT.Instance) : ℕ :=
    max (2 * (S.m (scaleInst i) + 1))
      ((2 * (C_g + 1)) * (max (2 * scaleInst i + 1) (2 * (i.time + 1))) ^ D_g *
        (2 * (evalLen i + 1)) ^ D_g)
  let evalTslice (i : MINKT.Instance) : ℕ := min (evalUb i) (2 ^ evalPadExp i)
  have hpadExp_le_ub (i : MINKT.Instance) : 2 ^ evalPadExp i ≤ evalUb i := by
    dsimp only [evalPadExp, evalUb, genClogT]
    rcases max_cases (Nat.clog 2 (S.m (scaleInst i) + 1)) (Nat.clog 2 C_g +
        D_g * max (scaleInst i).size (evalKt i) + D_g * Nat.clog 2 (evalLen i + 1)) with
      ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm ▸ (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans (le_max_left _ _)
    · rw [h, pow_add, pow_add, mul_comm D_g, mul_comm D_g, pow_mul, pow_mul]
      have h2 : 2 ^ max (scaleInst i).size (evalKt i) ≤
          max (2 * scaleInst i + 1) (2 * (i.time + 1)) := by
        rcases max_cases (scaleInst i).size (evalKt i) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact hm.symm ▸ (Nat.two_pow_size_le _).trans (le_max_left _ _)
        · exact hm.symm ▸ (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans (le_max_right _ _)
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.two_pow_clog_two_le C_g)
          (Nat.pow_le_pow_left h2 D_g))
        (Nat.pow_le_pow_left (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)) D_g)).trans
        (le_max_right _ _)
  have hpair : ComputableInPolyTime (fun i : MINKT.Instance => (i.string.length, i.size))
      MINKT.enc (encProd encUnary encUnary) := by polytime
  have hscale_poly : ComputableInPolyTime scaleInst MINKT.enc encUnary :=
    hReg.polyTime_scale.comp' hpair
  have _ := S.polyTime_ℓ.comp' hscale_poly
  have _ := S.polyTime_m.comp' hscale_poly
  have hpadExp_poly : ComputableInPolyTime evalPadExp MINKT.enc encUnary := by
    polytime [evalPadExp, genClogT, evalLen, evalKt]
  have hθ_poly : ComputableInPolyTime evalTheta MINKT.enc encUnary := by
    polytime [evalTheta, evalKt]
  have hTslice_poly : ComputableInPolyTime evalTslice MINKT.enc encUnary :=
    binary_min_unary' (by polytime [evalUb, evalLen, evalKt]) (binary_two_pow.comp hpadExp_poly)
  let detOpt (i : MINKT.Instance) : Option Bool :=
    if decide (i.time = 0) then some false
    else if decide (i.size < Nat.log 2 i.time) then some (boundedSearchMINKT i)
    else if decide (i.string.length + copyOverhead ≤ i.size) then some true
    else if decide (i.string.length < N₀) then some (decSmallMINKT N₀ i)
    else none
  have hdetOpt_poly : ComputableInPolyTime detOpt MINKT.enc (encOption encBool) := by
    have _ := computableInPolyTime_boundedSearchMINKT
    have _ := decSmallMINKT_polyTime N₀
    polytime [detOpt]
  refine mem_PromiseCoRP_of_threeSeedNW S hH.polyTime MINKT.Instance.computableInPolyTime_string
    hscale_poly hθ_poly hTslice_poly hdetOpt_poly ?_ ?_
  · intro i hi
    by_cases ht0 : i.time = 0
    · obtain ⟨_, _, hp⟩ := MINKT.mem_iff_exists_universalTMRunFor.mp hi
      rw [ht0, universalTMRunFor_zero] at hp
      cases hp
    · by_cases hb2 : i.size < Nat.log 2 i.time
      · exact Or.inl (by simp [detOpt, ht0, hb2,
          (boundedSearchMINKT_eq_true_iff_of_two_pow_le (Nat.pos_of_ne_zero ht0) hb2).mpr hi])
      · by_cases hb3 : i.string.length + copyOverhead ≤ i.size
        · exact Or.inl (by simp [detOpt, ht0, hb2, hb3])
        · by_cases hb4 : i.string.length < N₀
          · exact Or.inl (by simp [detOpt, ht0, hb2, hb3, hb4,
              decSmallMINKT_eq_decide hb4 (lt_of_not_ge hb3) hb2,
              @decide_eq_true (i ∈ MINKT) (Classical.propDecidable _) hi])
          · refine Or.inr ⟨by simp [detOpt, ht0, hb2, hb3, hb4], fun z => ?_⟩
            obtain ⟨hθ_lt, _, _⟩ := hN₀ i.string.length i.time i.size (le_of_not_gt hb4)
              (Nat.pos_of_ne_zero ht0) (lt_of_not_ge hb3) hb2
            change evalTheta i + 2 < S.m (scaleInst i) at hθ_lt
            have hT_out_le : C_g * (2 ^ max (scaleInst i).size (evalKt i)) ^ D_g *
                (evalLen i + 1) ^ D_g ≤ evalTslice i := by
              rw [show evalTslice i = 2 ^ evalPadExp i from min_eq_right (hpadExp_le_ub i)]
              exact (mul_pow_le_two_pow_clog C_g D_g _ _).trans
                (Nat.pow_le_pow_right two_pos (le_max_right _ _))
            exact (PaddedKt.slice_isErrorless_minkt (θ := evalTheta i) (m := S.m (scaleInst i))
              (t := evalTslice i) (k_conf := 256 * (S.m (scaleInst i) + 1) ^ 4) hH (by omega)).2 _
              ((timeBoundedAt_anti hT_out_le).trans (hgen_list z hi))
  · intro i hi
    have hno : (σ i.string.length i.size : ℕ∞) <
        timeBoundedAt (τ i.string.length i.time) i.string := by
      simpa [GapMINKT.no_eq, GapMINKT.mem_noSet_iff] using hi
    have hnot_mem : i ∉ MINKT :=
      Set.disjoint_left.mp (GapMINKT.disjoint_yesSet_noSet hσ hτ).symm hi
    have hnot_hb3 : ¬ (i.string.length + copyOverhead ≤ i.size) := fun hle =>
      not_lt_of_ge ((timeBoundedAt_le_length_add (hReg.tau_ge i.string.length i.time)).trans
        (Nat.cast_le.mpr (hle.trans (hσ _ _)))) hno
    by_cases ht0 : i.time = 0
    · exact Or.inl (by simp [detOpt, ht0])
    · by_cases hb2 : i.size < Nat.log 2 i.time
      · exact Or.inl (by simp [detOpt, ht0, hb2, Bool.eq_false_iff.mpr
          (mt (boundedSearchMINKT_eq_true_iff_of_two_pow_le (Nat.pos_of_ne_zero ht0) hb2).mp
            hnot_mem)])
      · by_cases hb4 : i.string.length < N₀
        · exact Or.inl (by simp [detOpt, ht0, hb2, hnot_hb3, hb4,
            decSmallMINKT_eq_decide hb4 (lt_of_not_ge hnot_hb3) hb2,
            @decide_eq_false (i ∈ MINKT) (Classical.propDecidable _) hnot_mem])
        · refine Or.inr ⟨by simp [detOpt, ht0, hb2, hnot_hb3, hb4], ?_⟩
          obtain ⟨hθ_lt, hσ_le, hτ_le⟩ := hN₀ i.string.length i.time i.size (le_of_not_gt hb4)
            (Nat.pos_of_ne_zero ht0) (lt_of_not_ge hnot_hb3) hb2
          let r := scaleInst i
          let m_val := S.m r
          let θ := evalTheta i
          let padExp := evalPadExp i
          let progLen_ub := C_prog * (θ.size + padExp.size + 1) ^ 2
          let T_ub := C_time * (2 ^ padExp) ^ D_time * (m_val + θ.size + padExp.size + 1) ^ D_time
          change θ + 2 < m_val at hθ_lt
          change recBoundBase S r progLen_ub T_ub + c_rec + 2 * i.string.length.size +
            2 * Nat.clog 2 (recTime S p_rec r progLen_ub T_ub + 1) + c_take ≤
              σ i.string.length i.size at hσ_le
          have hpad_le_bound : padExp ≤ padBound m_val := by
            have hkt_le : evalKt i ≤ m_val := by
              dsimp only [θ, evalTheta] at hθ_lt
              omega
            have h6 : Nat.clog 2 (evalLen i + 1) ≤ m_val + 4 :=
              (Nat.clog_le_self 2 _).trans (by
                dsimp only [evalLen, θ, evalTheta] at hθ_lt ⊢
                omega)
            have h2nd : genClogT C_g D_g scaleInst evalLen evalKt i ≤
                C_g + D_g * (S.scaleBound.eval m_val + m_val) + D_g * (m_val + 4) := by
              have h2 := Nat.clog_le_self 2 C_g
              have hmax : max r.size (evalKt i) ≤ S.scaleBound.eval m_val + m_val :=
                max_le (((Nat.size_le_self r).trans (S.le_scaleBound r)).trans
                    (Nat.le_add_right _ _))
                  (hkt_le.trans (Nat.le_add_left _ _))
              dsimp only [genClogT]
              gcongr
            exact max_le ((Nat.clog_le_self 2 _).trans (Nat.le_add_right _ _))
              (h2nd.trans (Nat.le_add_left _ _))
          obtain ⟨prog, T, hprog_len, hT_le, hprog_run⟩ :=
            hdist (θ := θ) (padExp := padExp) (m := m_val) hpad_le_bound
          obtain ⟨hθ_gap, hnone', hdec⟩ :=
            nwSlice_setup S rfl hH (t := 2 ^ padExp) hθ_lt (hReg.listDecodes i.string.length i.size)
          have hsnd := PaddedKt.slice_isErrorless_minkt (θ := θ) (m := S.m r) (t := 2 ^ padExp)
            (k_conf := 256 * (S.m r + 1) ^ 4) hH (by omega)
          have ht' : S.m r + 1 ≤ 2 ^ padExp := (Nat.le_pow_clog Nat.one_lt_two _).trans
            (Nat.pow_le_pow_right two_pos (le_max_left _ _))
          obtain ⟨hB_base, ht_min_le⟩ := recBoundBase_and_recTime_mono S r p_rec
            (p₂ := progLen_ub) (T₂ := T_ub) hprog_len hT_le
          let x' : BitString (S.msgLen r) := BitString.ofList (S.msgLen r) i.string
          have hB_lt : (recBoundBase S r prog.length T + c_rec : ℕ∞) <
              timeBoundedAt (recTime S p_rec r progLen_ub T_ub) (List.ofFn x') := by
            by_contra hle
            have htk := htake (y := List.ofFn x') (n := i.string.length)
              (t_y := recTime S p_rec r progLen_ub T_ub)
              (B := recBoundBase S r progLen_ub T_ub + c_rec)
              ((not_lt.mp hle).trans (Nat.cast_le.mpr (Nat.add_le_add_right hB_base c_rec)))
            rw [take_ofFn_ofList_self (hReg.msgLen_ge i.string.length i.size)] at htk
            exact not_lt_of_ge ((timeBoundedAt_anti hτ_le).trans
              (htk.trans (Nat.cast_le.mpr (by omega)))) hno
          refine ((hgap (r := r) (T := T) (t_rec := recTime S p_rec r progLen_ub T_ub)
            (t' := 2 ^ padExp) (θ := θ) (k := 2) (t_in := i.time) (s_in := i.size) (prog := prog)
            (δ := 1 / 4) (α := 1 / 4) (x := x')
            hprog_run ht' hθ_gap hsnd.1 hsnd.2 hnone' hdec).2 hB_lt ht_min_le).trans_eq
            (congrArg (fun s : Finset _ => (Finset.dens s : ℝ)) (Finset.ext fun z => ?_))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalTslice,
            min_eq_right (hpadExp_le_ub i)]
          exact Iff.rfl

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMINKT`, after
[Hirahara, Theorem 1.1][Hirahara2018]. A step, not the cited theorem.

This theorem applies `gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP` to
`PaddedKt.paddedMINKTProblem_mem_DistNP`, deviating from [Hirahara, Theorem 1.1][Hirahara2018] in
three ways:
* The conclusion is `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` (`⊆ PromiseBPP MINKT.enc`),
  whereas [Hirahara, Theorem 1.1][Hirahara2018] proves `pr-ZPP`.
* The gap parameters `(σ, τ)` are fixed before quantifying over arbitrary polynomial-time
  errorless heuristics from `DistNP ⊆ AvgP`, so every `GapMINKTRegime S σ τ` forces
  superpolynomial `τ` and eventually `σ n s ≥ D * s` for every simulator exponent `D`, whereas
  [Hirahara, Theorem 1.1][Hirahara2018] allows polynomial `τ` and an additive `s + Õ(√s)` gap.
* In particular, `sudanHadamardGapMINKTRegime` (in `SudanHadamardRegime`) witnesses a concrete
  non-vacuous regime (`sudanHadamardSigma`, `sudanHadamardTau`) on `sudanHadamardNWScheme` with
  superpolynomial `τ` and superlinear `σ`. -/
theorem gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP {S : PolyTimeNWScheme}
    {σ τ : ℕ → ℕ → ℕ} {hσ : ∀ n s, s ≤ σ n s} {hτ : ∀ n t, t ≤ τ n t}
    (hDist : DistNP ⊆ AvgP) (hReg : GapMINKTRegime S σ τ) :
    GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc :=
  gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP
    (hDist PaddedKt.paddedMINKTProblem_mem_DistNP) hReg

/-- Parameter regime certifying that a uniform polynomial-time NW scheme `S : PolyTimeNWScheme`
compresses `GapMKtP s₁ s₂` instances (`poly(n)`-time heuristic slice `t = 1`). -/
structure GapMKtPRegime (S : PolyTimeNWScheme) (s₁ s₂ : ℕ → ℕ) where
  /-- Polynomial-time scale selector from `n`. -/
  scale : ℕ → ℕ
  /-- `scale` is computable in polynomial time in unary. -/
  polyTime_scale : ComputableInPolyTime scale encUnary encUnary
  /-- `s₁` is computable in polynomial time in unary. -/
  polyTime_s₁ : ComputableInPolyTime s₁ encUnary encUnary
  /-- List-decoding radius `1 / 2 - 1 / (4 * S.m r)` at `r = scale n`. -/
  listDecodes : ∀ n, (S.C (scale n)).ListDecodes (1 / 2 - 1 / (4 * S.m (scale n)))
  /-- Target strings of length `n` pad into `S.msgLen (scale n)` bits. -/
  msgLen_ge : ∀ n, n ≤ S.msgLen (scale n)
  /-- Eventual compressing and `GapMKtP` NO-threshold domination for any fixed simulator and
  reconstruction overheads: `p_rec, c_rec` come from `S.nonBlackBox_gapMKtP_of_zeroErrorHeuristic`;
  `C_gen, D_gen, c_gen` from `S.exists_levinKt_generator_le_of_mem_MINKT_list`; `C_prog, C_time,
  D_time` from `exists_padded_distinguisher_of_polyTime`; and `D_take, c_take` from
  `exists_levinKt_take_le`. -/
  regime_eventually :
    ∀ (p_rec : Polynomial ℕ)
      (c_rec C_gen D_gen c_gen C_prog C_time D_time D_take c_take : ℕ),
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → s₁ n < n + copyOverhead + Nat.clog 2 (n + 1) →
        let r := scale n
        let len := 2 * r.size + 2 * (s₁ n + 1) + S.ℓ r + 3
        let clogT_ub := Nat.clog 2 C_gen + D_gen * max r.size (s₁ n + 1) +
          D_gen * Nat.clog 2 (len + 1)
        let θ := 2 * r.size + 2 * (s₁ n + 1) + S.ℓ r + clogT_ub + c_gen
        let progLen := C_prog * (θ.size + 1) ^ 2
        let T_step := C_time * (S.m r + θ.size + 1) ^ D_time
        let t_min := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * progLen + T_step + 2)
        let B_kt := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 4 * progLen + 2 * T_step.size + Nat.clog 2 t_min + c_rec
        θ + 2 < S.m r ∧
        (D_take + 3) * B_kt + (D_take + 2) * n.size +
          D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤ s₂ n

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMKtP`, an original
adaptation to Levin's `Kt` after Hirahara.

Here `GapMKtP` follows [Oliveira and Santhanam][OliveiraSanthanam2018], and this theorem assumes
`PaddedKt.paddedMKtPProblem ∈ AvgP` together with a compressing `GapMKtPRegime S s₁ s₂`. Note
that `DistNP ⊆ AvgP` does **not** supply `PaddedKt.paddedMKtPProblem ∈ AvgP`, because only
`PaddedKt.paddedMKtP ∈ E` is proved (not `DistNP`). `sudanHadamardGapMKtPRegime` (in
`SudanHadamardRegime`) witnesses a concrete non-vacuous regime (`sudanHadamardS₁`,
`sudanHadamardS₂`) on `sudanHadamardNWScheme`. -/
theorem gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP {S : PolyTimeNWScheme}
    {s₁ s₂ : ℕ → ℕ} {hs : ∀ n, s₁ n ≤ s₂ n}
    (hAvg : PaddedKt.paddedMKtPProblem ∈ AvgP) (hReg : GapMKtPRegime S s₁ s₂) :
    GapMKtP s₁ s₂ hs ∈ PromiseCoRP encBits := by
  obtain ⟨H, hH⟩ := hAvg
  obtain ⟨p_rec, c_rec, _, _, _, _, _, _, hgap⟩ := S.nonBlackBox_gapMKtP_of_zeroErrorHeuristic
  obtain ⟨C_g, D_g, c_g, _, _, hgen_list⟩ := S.exists_levinKt_generator_le_of_mem_MINKT_list
  obtain ⟨D_take, c_take, _, htake⟩ := exists_levinKt_take_le
  obtain ⟨C_prog, C_time, D_time, _, _, _, hdist⟩ :=
    exists_padded_distinguisher_of_polyTime hH.polyTime (padBound := fun _ : ℕ => 0) (const 0)
  obtain ⟨N₀, hN₀⟩ := hReg.regime_eventually p_rec c_rec C_g D_g c_g
    C_prog C_time D_time D_take c_take
  let scaleStr (x : List Bool) : ℕ := hReg.scale x.length
  let evalLen (x : List Bool) : ℕ :=
    2 * (scaleStr x).size + 2 * (s₁ x.length + 1) + S.ℓ (scaleStr x) + 3
  let evalTheta (x : List Bool) : ℕ :=
    2 * (scaleStr x).size + 2 * (s₁ x.length + 1) + S.ℓ (scaleStr x) +
      genClogT C_g D_g scaleStr evalLen (fun y => s₁ y.length + 1) x + c_g
  have hscale_poly : ComputableInPolyTime scaleStr encBits encUnary :=
    hReg.polyTime_scale.comp' length_bits
  have _ : ComputableInPolyTime (fun y : List Bool => s₁ y.length) encBits encUnary :=
    hReg.polyTime_s₁.comp' length_bits
  have _ := S.polyTime_ℓ.comp' hscale_poly
  have hθ_poly : ComputableInPolyTime evalTheta encBits encUnary := by
    polytime [evalTheta, genClogT, evalLen]
  let detOpt (x : List Bool) : Option Bool :=
    if decide (x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length) then some true
    else if decide (x.length < N₀) then some (decSmallMKtP N₀ s₁ x)
    else none
  have hdetOpt_poly : ComputableInPolyTime detOpt encBits (encOption encBool) := by
    have _ := decSmallMKtP_polyTime N₀ s₁
    polytime [detOpt]
  refine mem_PromiseCoRP_of_threeSeedNW S hH.polyTime (id' (encIn := encBits)) hscale_poly
    hθ_poly (const 1) hdetOpt_poly ?_ ?_
  · intro x hx
    have hyes : levinKt x ≤ s₁ x.length := by simpa [GapMKtP.yes_eq] using hx
    by_cases hb1 : x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length
    · exact Or.inl (by simp [detOpt, hb1])
    · by_cases hb2 : x.length < N₀
      · exact Or.inl (by simp [detOpt, hb1, hb2, decSmallMKtP,
          @decide_eq_true (levinKt x ≤ s₁ x.length) (Classical.propDecidable _) hyes])
      · refine Or.inr ⟨by simp [detOpt, hb1, hb2], fun z => ?_⟩
        obtain ⟨hθ_lt, _⟩ := hN₀ x.length (le_of_not_gt hb2) (lt_of_not_ge hb1)
        change evalTheta x + 2 < S.m (scaleStr x) at hθ_lt
        obtain ⟨p_x, t_x, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat x
        have hs_in : p_x.length + Nat.clog 2 t_x ≤ s₁ x.length := hopt ▸ levinKtNat_le_iff.mpr hyes
        have ht_clog : Nat.clog 2 (t_x + 1) ≤ Nat.clog 2 t_x + 1 := clog_two_succ_le t_x
        have hT_out_le :
            Nat.clog 2 (C_g * (2 ^ max (scaleStr x).size (Nat.clog 2 (t_x + 1))) ^ D_g *
              (2 * (scaleStr x).size + 2 * p_x.length + 2 * Nat.clog 2 (t_x + 1) +
                S.ℓ (scaleStr x) + 3 + 1) ^ D_g) ≤
              genClogT C_g D_g scaleStr evalLen (fun y => s₁ y.length + 1) x := by
          refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ((?_: _ ≤ _).trans
            (mul_pow_le_two_pow_clog C_g D_g _ _))
          gcongr
          · dsimp only
            omega
          · dsimp only [evalLen]
            omega
        exact (PaddedKt.slice_isErrorless_mktp (θ := evalTheta x) (m := S.m (scaleStr x)) (t := 1)
          (k_conf := 256 * (S.m (scaleStr x) + 1) ^ 4) hH (by omega)).2 _
          ((hgen_list (r := scaleStr x) (t_in := t_x) (s_in := p_x.length) (x := x) z
            (MINKT.mk_mem_iff.mpr (timeBoundedAt_le_natCast_iff.mpr ⟨p_x, le_rfl, hp_run⟩))).trans
            (Nat.cast_le.mpr (by
              dsimp only [evalTheta]
              omega)))
  · intro x hx
    have hno : (s₂ x.length : ℕ∞) < levinKt x := by
      simpa [GapMKtP.no_eq, GapMKtP.mem_noSet_iff] using hx
    have hnot_mem : levinKt x > s₁ x.length := (Nat.cast_le.mpr (hs x.length)).trans_lt hno
    have hnot_hb1 : ¬ (x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length) :=
      fun hle => not_lt_of_ge ((levinKt_le_length_add x).trans (Nat.cast_le.mpr hle)) hnot_mem
    by_cases hb2 : x.length < N₀
    · exact Or.inl (by simp [detOpt, hnot_hb1, hb2, decSmallMKtP,
        @decide_eq_false (levinKt x ≤ s₁ x.length) (Classical.propDecidable _)
          (not_le.mpr hnot_mem)])
    · refine Or.inr ⟨by simp [detOpt, hnot_hb1, hb2], ?_⟩
      obtain ⟨hθ_lt, hs₂_le⟩ := hN₀ x.length (le_of_not_gt hb2) (lt_of_not_ge hnot_hb1)
      let r := scaleStr x
      let θ := evalTheta x
      change θ + 2 < S.m r at hθ_lt
      obtain ⟨prog, T, hprog_len, hT_le, hprog_run⟩ :=
        hdist (θ := θ) (padExp := 0) (m := S.m r) (Nat.zero_le _)
      obtain ⟨hθ_gap, hnone', hdec⟩ :=
        nwSlice_setup S rfl hH (t := 1) hθ_lt (hReg.listDecodes x.length)
      have hsnd := PaddedKt.slice_isErrorless_mktp (θ := θ) (m := S.m r) (t := 1)
        (k_conf := 256 * (S.m r + 1) ^ 4) hH (by omega)
      obtain ⟨hB_base, ht_min_le⟩ := recBoundBase_and_recTime_mono S r p_rec
        (p₂ := C_prog * (θ.size + 1) ^ 2) (T₂ := C_time * (S.m r + θ.size + 1) ^ D_time)
        (by simpa only [Nat.size_zero, Nat.add_zero] using hprog_len)
        (by simpa only [pow_zero, one_pow, mul_one, Nat.size_zero, Nat.add_zero] using hT_le)
      have hB_lt : (recBoundBase S r prog.length T +
          Nat.clog 2 (recTime S p_rec r prog.length T) + c_rec : ℕ∞) <
          levinKt (List.ofFn (BitString.ofList (S.msgLen r) x)) := by
        by_contra hle
        have htk := htake (y := List.ofFn (BitString.ofList (S.msgLen r) x)) (n := x.length)
          ((not_lt.mp hle).trans (Nat.cast_le.mpr
            (Nat.add_le_add_right (Nat.add_le_add hB_base (Nat.clog_mono_right 2 ht_min_le))
              c_rec)))
        rw [take_ofFn_ofList_self (hReg.msgLen_ge x.length)] at htk
        exact not_lt_of_ge (htk.trans (Nat.cast_le.mpr hs₂_le)) hno
      exact (hgap (r := r) (T := T) (θ := θ) (k := 2) (s₁ := s₁ x.length) (prog := prog)
        (δ := 1 / 4) (α := 1 / 4) (x := BitString.ofList (S.msgLen r) x)
        (by simpa only [pow_zero] using hprog_run) hθ_gap hsnd.1 hsnd.2 hnone' hdec).2 hB_lt

end Cslib.Kolmogorov.KtNonBlackBox
