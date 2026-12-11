/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Reconstruction
public import CslibFrontier.Computability.Kolmogorov.MINKT
public import CslibFrontier.Computability.Kolmogorov.MKtP
public import CslibFrontier.Computability.Kolmogorov.MINKTStar
import CslibFrontier.Computability.Kolmogorov.AverageCase
import CslibFrontier.Foundations.Data.BitString.List.Binary.Bits
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Non-black-box reductions from distinguishers and errorless heuristics (`MINKT`, `MKtP`, `MINcKT`)

Building on `PolyTimeNWScheme` and the self-referential reconstruction bounds in
`CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Reconstruction`, this module formalizes:

1. **Generator compressibility for `MINKT` and `MKtP` YES-instances:**
   For any `S : PolyTimeNWScheme`, if `x` has a `timeBoundedAt t` witness of length `≤ s`,
   every generator output `generator (S.D r) ((S.C r).encode x) z` has `K^{t'}` complexity bounded
   by `2 * r.size + 2 * s + 2 * Nat.clog 2 (t + 1) + S.ℓ r + c_gen` for `t' = poly(t, r, s, S.ℓ r)`,
   and `levinKt` bounded by `2 * r.size + 2 * s + O(log t + log r) + S.ℓ r + O(log len)`
   (`exists_timeBoundedAt_generator_le_of_mem_MINKT`, `exists_levinKt_generator_le_of_mem_MINKT`).
2. **Errorless average-case heuristics on random `m`-bit strings:**
   Using `card_filter_timeBoundedNat_lt`, any zero-error heuristic `A` for `K^{t'}(y) ≤ θ` on
   `Fin (S.m r) → Bool` answering `none` on at most a `δ` fraction (with `θ < S.m r - k` and
   `S.m r + 1 ≤ t'`) must output `some false` on at least a `1 - δ - 2 ^ (-k)` fraction of uniform
   `m r`-bit strings (`dens_some_false_ge_of_zeroError`).
3. **Non-black-box worst-case-to-errorless-average-case reductions (`GapMINKT` / `GapMKtP`):**
   Combining (1), (2), and `nonBlackBox_condTimeBoundedAt_le_of_distinguisher` /
   `nonBlackBox_timeBoundedAt_le_of_distinguisher`, for any program `prog` evaluating
   `y ↦ !decide (A y = some false)` in `T` steps:
   * on every YES-instance `x ∈ MINKT` (resp. `MKtPAt`), `A (G(x; z))` **never** outputs
     `some false` (`prob = 0` error);
   * on every `GapMINKT` (resp. `GapMKtP`, conditional `GapMINcKT`) NO-instance whose complexity
     exceeds the NW reconstruction threshold, at least an `α` fraction of seeds `z`
     cause `A (G(x; z)) = some false` (`nonBlackBox_gapMINKT_of_zeroErrorHeuristic`,
     `nonBlackBox_gapMKtP_of_zeroErrorHeuristic`);
   * repeating over `rep` independent seeds reduces one-sided NO-instance failure probability to at
     most `(1 - α) ^ rep` while preserving zero error on YES-instances
     (`repeatedSeed_amplification`).
4. **Partial-string `MINKT*` extension:**
   If a partial pattern `pat` of length `S.msgLen r` admits a consistent `x` in `MINKTStar`, that
   witness `x` has compressible NW generator outputs
   (`exists_consistent_generator_compressible_of_mem_MINKTStar`).

## References

* [S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*][Hirahara2018]
* [S. Hirahara, *NP-Hardness of Learning Programs and Partial MCSP*][Hirahara2022]
* [Y. Liu, R. Pass, *On One-way Functions and Kolmogorov Complexity*][LiuPass2020]
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.BitString Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime Finset

namespace PolyTimeNWScheme

variable (S : PolyTimeNWScheme)

/-- **NW generator outputs of an arbitrary `MINKT` YES-instance remain compressible (with binary
`r`):** if `⟨x, t_in, s_in⟩ ∈ MINKT` for an arbitrary binary string `x : List Bool`, then for every
seed `z : Fin (S.ℓ r) → Bool`,
`generator (S.D r) ((S.C r).encode (BitString.ofList (S.msgLen r) x)) z`
is produced in time
`C * (2 ^ max r.size k_t) ^ D * (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 4) ^ D`
where `k_t = Nat.clog 2 (t_in + 1)`, by a `universalTM` program of length at most
`2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen`. -/
theorem exists_timeBoundedAt_generator_le_of_mem_MINKT_list :
    ∃ (C D c_gen : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {r t_in s_in : ℕ} {x : List Bool} (z : Fin (S.ℓ r) → Bool),
        (⟨x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
        timeBoundedAt T_out
            (List.ofFn (generator (S.D r) ((S.C r).encode (BitString.ofList (S.msgLen r) x)) z)) ≤
          (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen : ℕ) := by
  let encArg : (ℕ × List Bool × ℕ × List Bool) ↪ List Bool :=
    encProd encNat (encProd encBits (encProd encUnary encBits))
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hgen := S.polyTime_generator
  have hf : ComputableInPolyTime
      (fun q : (ℕ × List Bool × ℕ × List Bool) × ℕ =>
        let r := BitString.boundedBinaryValue q.2 q.1.1.bits.reverse
        let xBits := (universalTMRunFor q.1.2.1 q.2).getD []
        List.ofFn (generator (S.D r) ((S.C r).encode (BitString.ofList (S.msgLen r) xBits))
          (BitString.ofList (S.ℓ r) q.1.2.2.2)))
      (encProd encArg encUnary) encBits := by
    polytime
  have hν : ComputableInPolyTime
      (fun a : ℕ × List Bool × ℕ × List Bool => max a.1.bits.length a.2.2.1) encArg encUnary := by
    polytime
  obtain ⟨C, D, c_sim, hC, hD, hpad⟩ := exists_timeBoundedAt_le_of_computableInO_pad hf hν
  refine ⟨C, D, c_sim + 3, hC, hD, fun {r t_in s_in x} z hmin => ?_⟩
  dsimp only
  rw [MINKT.mk_mem_iff] at hmin
  obtain ⟨p_x, hpx_le, hp_x⟩ := timeBoundedAt_le_natCast_iff.mp hmin
  let k_t := Nat.clog 2 (t_in + 1)
  have ht_le : t_in ≤ 2 ^ max r.bits.length k_t :=
    (le_trans (Nat.le_succ t_in) (Nat.le_pow_clog Nat.one_lt_two _)).trans
      (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hrun_eq : universalTMRunFor p_x (2 ^ max r.bits.length k_t) = some x :=
    universalTMRunFor_mono p_x ht_le (by simpa [universalTM_runFor] using hp_x)
  let a : ℕ × List Bool × ℕ × List Bool := (r, p_x, k_t, List.ofFn z)
  have ha_len : (encArg a).length ≤ 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3 := by
    enc_len [encArg, a, encNat_apply, Nat.size_eq_bits_len, List.length_ofFn]
  have hT_le :
      C * (2 ^ max a.1.bits.length a.2.2.1) ^ D * ((encArg a).length + 1) ^ D ≤
        C * (2 ^ max r.size k_t) ^ D * (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3 + 1) ^ D := by
    dsimp only [a]
    rw [Nat.size_eq_bits_len]
    gcongr
  have hgen_eq :
      List.ofFn (generator (S.D (BitString.boundedBinaryValue (2 ^ max a.1.bits.length a.2.2.1)
          a.1.bits.reverse))
        ((S.C _).encode (BitString.ofList (S.msgLen _)
          ((universalTMRunFor a.2.1 (2 ^ max a.1.bits.length a.2.2.1)).getD [])))
        (BitString.ofList (S.ℓ _) a.2.2.2)) =
      List.ofFn (generator (S.D r) ((S.C r).encode (BitString.ofList (S.msgLen r) x)) z) := by
    dsimp only [a]
    rw [BitString.boundedBinaryValue_two_pow_bits_reverse (le_max_left _ _), hrun_eq,
      Option.getD_some, BitString.ofList_ofFn]
  have hb := (timeBoundedAt_anti hT_le).trans (hpad a)
  rw [hgen_eq] at hb
  exact hb.trans (Nat.cast_le.mpr (by omega))

/-- **NW generator outputs of a `MINKT` YES-instance remain compressible (with binary `r`):**
specialization of `exists_timeBoundedAt_generator_le_of_mem_MINKT_list` to fixed-length
`x : BitString (S.msgLen r)`. -/
theorem exists_timeBoundedAt_generator_le_of_mem_MINKT :
    ∃ (C D c_gen : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {r t_in s_in : ℕ} {x : BitString (S.msgLen r)} (z : Fin (S.ℓ r) → Bool),
        (⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
        timeBoundedAt T_out (List.ofFn (generator (S.D r) ((S.C r).encode x) z)) ≤
          (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen : ℕ) := by
  obtain ⟨C, D, c_gen, hC, hD, hlist⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list
  exact ⟨C, D, c_gen, hC, hD, fun z hmin => by simpa [BitString.ofList_ofFn] using hlist z hmin⟩

/-- **`levinKt` upper bound on NW generator outputs of an arbitrary `MINKT` YES-instance:** -/
theorem exists_levinKt_generator_le_of_mem_MINKT_list :
    ∃ (C D c_gen : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {r t_in s_in : ℕ} {x : List Bool} (z : Fin (S.ℓ r) → Bool),
        (⟨x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
        levinKt (List.ofFn (generator (S.D r) ((S.C r).encode (BitString.ofList (S.msgLen r) x))
            z)) ≤
          (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + Nat.clog 2 T_out + c_gen : ℕ) := by
  obtain ⟨C, D, c_gen, hC, hD, hmin⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list
  refine ⟨C, D, c_gen, hC, hD, fun {r t_in s_in x} z hx => ?_⟩
  dsimp only
  set k_t := Nat.clog 2 (t_in + 1)
  set len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
  set T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
  refine (levinKt_le_timeBoundedAt_add T_out _).trans ?_
  have hb := hmin z hx
  exact (add_le_add_left hb _).trans_eq (by push_cast; ring)

/-- **`levinKt` upper bound on NW generator outputs of a `MKtPAt` / `MINKT` YES-instance:**
specialization of `exists_levinKt_generator_le_of_mem_MINKT_list` to
`x : BitString (S.msgLen r)`. -/
theorem exists_levinKt_generator_le_of_mem_MINKT :
    ∃ (C D c_gen : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {r t_in s_in : ℕ} {x : BitString (S.msgLen r)} (z : Fin (S.ℓ r) → Bool),
        (⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
        levinKt (List.ofFn (generator (S.D r) ((S.C r).encode x) z)) ≤
          (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + Nat.clog 2 T_out + c_gen : ℕ) := by
  obtain ⟨C, D, c_gen, hC, hD, hlist⟩ := S.exists_levinKt_generator_le_of_mem_MINKT_list
  exact ⟨C, D, c_gen, hC, hD, fun z hx => by simpa [BitString.ofList_ofFn] using hlist z hx⟩

/-- **Partial-string `MINKT*` extension:** if `⟨pat, t_in, s_in⟩ ∈ MINKTStar` for a partial
pattern `pat` of length `S.msgLen r`, then there exists a total string `x : BitString (S.msgLen r)`
consistent with `pat` whose NW generator outputs are all compressible in `MINKT`. -/
theorem exists_consistent_generator_compressible_of_mem_MINKTStar :
    ∃ (C D c_gen : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {r t_in s_in : ℕ} {pat : List (Option Bool)},
        pat.length = S.msgLen r →
        (⟨pat, t_in, s_in⟩ : MINKTStar.Instance) ∈ MINKTStar →
        ∃ x : BitString (S.msgLen r),
          MINKTStar.Consistent pat (List.ofFn x) ∧
          ∀ z : Fin (S.ℓ r) → Bool,
            let k_t := Nat.clog 2 (t_in + 1)
            let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
            let T_out := C * (2 ^ max r.size k_t) ^ D * (len + 1) ^ D
            timeBoundedAt T_out (List.ofFn (generator (S.D r) ((S.C r).encode x) z)) ≤
              (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen : ℕ) := by
  obtain ⟨C, D, c_gen, hC, hD, hmin⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT
  refine ⟨C, D, c_gen, hC, hD, fun {r t_in s_in pat} hlen hpat => ?_⟩
  obtain ⟨y, hcons, hy⟩ := hpat
  have hylen : y.length = S.msgLen r := hcons.length_eq.symm.trans hlen
  refine ⟨BitString.ofList (S.msgLen r) y, ?_, fun z => hmin z ?_⟩
  · rwa [BitString.ofFn_ofList hylen]
  · simpa [BitString.ofFn_ofList hylen, MINKT] using hy

end PolyTimeNWScheme

/-! ### Errorless average-case heuristics on random strings -/

/-- **Errorless heuristic rejection density on uniform `m`-bit strings:**
Suppose `A : (Fin m → Bool) → Option Bool` is a zero-error heuristic for
`{y | timeBoundedAt t' (List.ofFn y) ≤ θ}`:
1. Whenever `A y = some true`, we have `timeBoundedAt t' (List.ofFn y) ≤ θ`.
2. `A` answers `none` on at most a `δ` fraction of `m`-bit strings
   (`Finset.dens {y | A y = none} ≤ δ`).
If `m + 1 ≤ t'` and `θ < m - k`, then `A` outputs `some false` on at least a
`1 - δ - (2 : ℝ) ^ (-(k : ℝ))` fraction of `m`-bit strings. -/
theorem dens_some_false_ge_of_zeroError {m t' θ k : ℕ} {δ : ℝ}
    (A : (Fin m → Bool) → Option Bool)
    (ht' : m + 1 ≤ t')
    (hθ : θ < m - k)
    (hcorrect : ∀ y : Fin m → Bool, A y = some true → timeBoundedAt t' (List.ofFn y) ≤ θ)
    (hnone : (Finset.dens {y : Fin m → Bool | A y = none} : ℝ) ≤ δ) :
    1 - δ - (2 : ℝ) ^ (-(k : ℝ)) ≤
      Finset.dens {y : Fin m → Bool | A y = some false} := by
  have hkn : k ≤ m := by omega
  have htrue_dens :
      (Finset.dens {y : Fin m → Bool | A y = some true} : ℝ) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    have hsub : (Finset.univ.filter fun y : Fin m → Bool => A y = some true).card ≤
        (Finset.univ.filter fun y : Fin m → Bool =>
          timeBoundedNat (fun _ => t') (List.ofFn y) < m - k).card := by
      refine Finset.card_le_card fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hnat := (timeBoundedNat_le_iff (t := fun _ => t')
        (timeBounded_ne_top (by simpa using ht'))).mpr (hcorrect y hy)
      omega
    have hlt := (card_filter_timeBoundedNat_lt (t := fun _ => t') (n := m) ht' (m - k)).le
    rw [Finset.dens_eq_card_div_card]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, NNRat.cast_div,
      NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    calc ((Finset.univ.filter fun y : Fin m → Bool => A y = some true).card : ℝ) / (2 : ℝ) ^ m
        ≤ ((2 ^ (m - k) : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          gcongr
          exact_mod_cast hsub.trans hlt
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_sub two_pos, Nat.cast_sub hkn]
          ring_nf
  have hcov :
      (Finset.univ : Finset (Fin m → Bool)) ⊆
        ({y | A y = some false} : Finset _) ∪ ({y | A y = some true} : Finset _) ∪
          ({y | A y = none} : Finset _) := fun y _ => by
    cases hy : A y with
    | none => simp [hy]
    | some b => cases b <;> simp [hy]
  have hdens_sum :
      (1 : ℝ) ≤
        Finset.dens {y : Fin m → Bool | A y = some false} +
          Finset.dens {y : Fin m → Bool | A y = some true} +
          Finset.dens {y : Fin m → Bool | A y = none} := by
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card,
      Finset.dens_eq_card_div_card]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.card_univ,
      NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat] at hcard ⊢
    rw [← add_div, ← add_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hcard
  linarith

/-! ### Non-black-box worst-case-to-errorless-average-case reductions (`GapMINKT`, `GapMKtP`) -/

private theorem dens_add_dens_not_bool {α : Type} [Fintype α] [Nonempty α] (p : α → Bool) :
    (Finset.dens {a : α | p a = true} : ℝ) + Finset.dens {a : α | (!p a) = true} = 1 := by
  have hnot : (Finset.univ.filter fun a : α => (!p a) = true) =
      Finset.univ.filter fun a : α => ¬ p a = true := by
    ext a
    cases p a <;> simp
  rw [hnot]
  exact_mod_cast (Finset.dens_filter_add_dens_filter_not_eq_dens
    (s := (Finset.univ : Finset α)) (fun a => p a = true)).trans Finset.dens_univ

private theorem advantage_not_test_ge_of_zeroError {ℓ m t' θ k : ℕ} {δ α : ℝ}
    (G : Generator (Fin ℓ → Bool) (Fin m → Bool))
    (A : (Fin m → Bool) → Option Bool)
    (ht' : m + 1 ≤ t') (hθ : θ < m - k)
    (hA_true : ∀ y : Fin m → Bool, A y = some true → timeBoundedAt t' (List.ofFn y) ≤ θ)
    (hnone : (Finset.dens {y : Fin m → Bool | A y = none} : ℝ) ≤ δ)
    (hlt : (Finset.dens {z : Fin ℓ → Bool | A (G z) = some false} : ℝ) < α) :
    (1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α ≤
      (G.realExperiment (fun y => PMF.pure (!(decide (A y = some false)))) true).toReal -
        (Generator.idealExperiment (fun y => PMF.pure (!(decide (A y = some false))))
          true).toReal := by
  set test : (Fin m → Bool) → Bool := fun y => decide (A y = some false)
  have hdens_U : 1 - δ - (2 : ℝ) ^ (-(k : ℝ)) ≤
      Finset.dens {y : Fin m → Bool | test y = true} := by
    simpa [test] using dens_some_false_ge_of_zeroError A ht' hθ hA_true hnone
  have hreal_lt : (Finset.dens {z : Fin ℓ → Bool | test (G z) = true} : ℝ) < α := by
    simpa [test] using hlt
  have hsplit_real := dens_add_dens_not_bool (fun z : Fin ℓ → Bool => test (G z))
  have hsplit_ideal := dens_add_dens_not_bool test
  rw [Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure]
  linarith

namespace PolyTimeNWScheme

variable (S : PolyTimeNWScheme)

private theorem gapMINKT_of_rec_bound
    {r t_rec t' θ k t_in s_in C_gen D_gen c_gen B t_min : ℕ} {δ α : ℝ} {K : ℕ∞}
    {A : (Fin (S.m r) → Bool) → Option Bool} {x : BitString (S.msgLen r)}
    (ht' : S.m r + 1 ≤ t') (hθ : θ < S.m r - k)
    (hA_true : ∀ y : Fin (S.m r) → Bool, A y = some true → timeBoundedAt t' (List.ofFn y) ≤ θ)
    (hA_no : ∀ y : Fin (S.m r) → Bool, timeBoundedAt t' (List.ofFn y) ≤ θ → A y ≠ some false)
    (hnone : (Finset.dens {y : Fin (S.m r) → Bool | A y = none} : ℝ) ≤ δ)
    (hgen : ∀ z : Fin (S.ℓ r) → Bool,
      (⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
      let k_t := Nat.clog 2 (t_in + 1)
      let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
      let T_out := C_gen * (2 ^ max r.size k_t) ^ D_gen * (len + 1) ^ D_gen
      timeBoundedAt T_out (List.ofFn (generator (S.D r) ((S.C r).encode x) z)) ≤
        (2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen : ℕ))
    (hrec : (1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α ≤
        ((generator (S.D r) ((S.C r).encode x)).realExperiment
          (fun y => PMF.pure (!decide (A y = some false))) true).toReal -
        (Generator.idealExperiment
          (fun y => PMF.pure (!decide (A y = some false))) true).toReal →
      t_min ≤ t_rec → K ≤ (B : ℕ∞)) :
    let k_t := Nat.clog 2 (t_in + 1)
    let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
    let T_out := C_gen * (2 ^ max r.size k_t) ^ D_gen * (len + 1) ^ D_gen
    ((⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
      T_out ≤ t' →
      2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen ≤ θ →
      ∀ z : Fin (S.ℓ r) → Bool, A (generator (S.D r) ((S.C r).encode x) z) ≠ some false) ∧
    ((B : ℕ∞) < K → t_min ≤ t_rec →
      α ≤ Finset.dens {z : Fin (S.ℓ r) → Bool |
        A (generator (S.D r) ((S.C r).encode x) z) = some false}) :=
  ⟨fun hmin hT_out hlen_θ z =>
      hA_no _ ((timeBoundedAt_anti hT_out).trans ((hgen z hmin).trans (Nat.cast_le.mpr hlen_θ))),
    fun hno ht_rec => by_contra fun hlt => not_lt_of_ge (hrec (advantage_not_test_ge_of_zeroError
      (generator (S.D r) ((S.C r).encode x)) A ht' hθ hA_true hnone (not_le.mp hlt)) ht_rec) hno⟩

/-- **Non-black-box `GapMINKT` reduction from any zero-error average-case heuristic `A`:**
Suppose a program `prog` of length `|prog|` computes `y ↦ !decide (A y = some false)` in `T` steps
under `universalTM` on `Fin (S.m r) → Bool`, and `A` is a zero-error heuristic for
`K^{t'}(y) ≤ θ` answering `none` on at most a `δ` fraction of `m r`-bit strings (with
`S.m r + 1 ≤ t'` and `θ < S.m r - k`).
Let `ε = (1 - δ - 2 ^ (-k)) - α` and assume `(S.C r).ListDecodes (1 / 2 - ε / S.m r)`.
Then for EVERY `x : BitString (S.msgLen r)`:
* **YES-instance soundness (zero error):** if `⟨List.ofFn x, t_in, s_in⟩ ∈ MINKT` and
  `2 * r.size + 2 * s_in + 2 * Nat.clog 2 (t_in + 1) + S.ℓ r + c_gen ≤ θ` with `T_out ≤ t'`, then
  `A (G(x; z))` **never** returns `some false` (rejection fraction is `0`);
* **NO-instance completeness (non-black-box):** if
  `S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) + 2 * r.size + 1 + c_rec`
  is strictly less than
  `condTimeBoundedAt t_rec (List.ofFn x) (encProd encBits encNat (prog, T))`,
  then `A (G(x; z))` outputs `some false` on at least an `α` fraction of seeds `z`. -/
theorem nonBlackBox_gapMINKT_of_zeroErrorHeuristic :
    ∃ (p_rec : Polynomial ℕ) (c_rec C_gen D_gen c_gen : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      1 ≤ C_gen ∧ 1 ≤ D_gen ∧
      ∀ {r T t_rec t' θ k t_in s_in : ℕ} {prog : List Bool} {δ α : ℝ}
        {A : (Fin (S.m r) → Bool) → Option Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool,
          [!decide (A y = some false)] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        S.m r + 1 ≤ t' →
        θ < S.m r - k →
        (∀ y : Fin (S.m r) → Bool, A y = some true → timeBoundedAt t' (List.ofFn y) ≤ θ) →
        (∀ y : Fin (S.m r) → Bool, timeBoundedAt t' (List.ofFn y) ≤ θ → A y ≠ some false) →
        (Finset.dens {y : Fin (S.m r) → Bool | A y = none} : ℝ) ≤ δ →
        (S.C r).ListDecodes (1 / 2 - ((1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α) / S.m r) →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C_gen * (2 ^ max r.size k_t) ^ D_gen * (len + 1) ^ D_gen
        let B_cond := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 1 + c_rec
        let t_min := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2)
        -- Part A (YES-instances): zero false-rejections
        (((⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
          T_out ≤ t' →
          2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen ≤ θ →
          ∀ z : Fin (S.ℓ r) → Bool, A (generator (S.D r) ((S.C r).encode x) z) ≠ some false) ∧
        -- Part B (NO-instances in conditional `MINcKT`): `≥ α` fraction of seeds detect NO
         ((B_cond : ℕ∞) <
            condTimeBoundedAt t_rec (List.ofFn x) (encProd encBits encNat (prog, T)) →
          t_min ≤ t_rec →
          α ≤ Finset.dens {z : Fin (S.ℓ r) → Bool |
            A (generator (S.D r) ((S.C r).encode x) z) = some false})) := by
  obtain ⟨p_rec, c_rec, hp_ge, hcond⟩ := S.nonBlackBox_condTimeBoundedAt_le_of_distinguisher
  obtain ⟨C_gen, D_gen, c_gen, hC, hD, hgen⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT
  refine ⟨p_rec, c_rec, C_gen, D_gen, c_gen, hp_ge, hC, hD,
    fun {r T t_rec t' θ k t_in s_in prog δ α A x} hprog_neg ht' hθ hA_true hA_no hnone hC_dec =>
      S.gapMINKT_of_rec_bound ht' hθ hA_true hA_no hnone (fun z => hgen z) (fun hadv ht_rec =>
        hcond (r := r) (prog := prog) (T := T) (t := t_rec)
          (ε := (1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α)
          (test := fun y => !decide (A y = some false)) (x := x) hprog_neg hC_dec hadv ht_rec)⟩

/-- **Unconditioned non-black-box `GapMINKT` reduction** (using `universalTM` / `timeBoundedAt`
instead of `condUniversalTM`, charging `4 * |prog| + 2 * T.size` without doubling `m * 2 ^ a` in
the NO-instance complexity gap and binary `2 * r.size` on the YES side). -/
theorem nonBlackBox_uncond_gapMINKT_of_zeroErrorHeuristic :
    ∃ (p_rec : Polynomial ℕ) (c_rec C_gen D_gen c_gen : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      1 ≤ C_gen ∧ 1 ≤ D_gen ∧
      ∀ {r T t_rec t' θ k t_in s_in : ℕ} {prog : List Bool} {δ α : ℝ}
        {A : (Fin (S.m r) → Bool) → Option Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool,
          [!decide (A y = some false)] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        S.m r + 1 ≤ t' →
        θ < S.m r - k →
        (∀ y : Fin (S.m r) → Bool, A y = some true → timeBoundedAt t' (List.ofFn y) ≤ θ) →
        (∀ y : Fin (S.m r) → Bool, timeBoundedAt t' (List.ofFn y) ≤ θ → A y ≠ some false) →
        (Finset.dens {y : Fin (S.m r) → Bool | A y = none} : ℝ) ≤ δ →
        (S.C r).ListDecodes (1 / 2 - ((1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α) / S.m r) →
        let k_t := Nat.clog 2 (t_in + 1)
        let len := 2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + 3
        let T_out := C_gen * (2 ^ max r.size k_t) ^ D_gen * (len + 1) ^ D_gen
        let B_uncond := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 4 * prog.length + 2 * T.size + c_rec
        let t_min := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2)
        (((⟨List.ofFn x, t_in, s_in⟩ : MINKT.Instance) ∈ MINKT →
          T_out ≤ t' →
          2 * r.size + 2 * s_in + 2 * k_t + S.ℓ r + c_gen ≤ θ →
          ∀ z : Fin (S.ℓ r) → Bool, A (generator (S.D r) ((S.C r).encode x) z) ≠ some false) ∧
         ((B_uncond : ℕ∞) < timeBoundedAt t_rec (List.ofFn x) →
          t_min ≤ t_rec →
          α ≤ Finset.dens {z : Fin (S.ℓ r) → Bool |
            A (generator (S.D r) ((S.C r).encode x) z) = some false})) := by
  obtain ⟨p_rec, c_rec, hp_ge, huncond⟩ := S.nonBlackBox_timeBoundedAt_le_of_distinguisher
  obtain ⟨C_gen, D_gen, c_gen, hC, hD, hgen⟩ := S.exists_timeBoundedAt_generator_le_of_mem_MINKT
  refine ⟨p_rec, c_rec, C_gen, D_gen, c_gen, hp_ge, hC, hD,
    fun {r T t_rec t' θ k t_in s_in prog δ α A x} hprog_neg ht' hθ hA_true hA_no hnone hC_dec =>
      S.gapMINKT_of_rec_bound ht' hθ hA_true hA_no hnone (fun z => hgen z) (fun hadv ht_rec =>
        huncond (r := r) (prog := prog) (T := T) (t := t_rec)
          (ε := (1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α)
          (test := fun y => !decide (A y = some false)) (x := x) hprog_neg hC_dec hadv ht_rec)⟩

/-- **Errorless `GapMKtP` reduction (with binary `T` and `r`):** if `x` has
`levinKt (List.ofFn x) ≤ s₁`, then `x` has an optimal witness `(p_x, t_x)` with
`p_x.length + Nat.clog 2 t_x ≤ s₁` so `2 * p_x.length + 2 * Nat.clog 2 (t_x + 1) ≤ 2 * (s₁ + 1)`
and `A (G(x; z))` never outputs `some false` when the compressed-generator `levinKt` bound sits
below `θ`; conversely, if `levinKt (List.ofFn x)` exceeds the NW `levinKt` threshold (carrying only
`2 * T.size + Nat.clog 2 t_min = O(log T)` in `T`), at least an `α` fraction of seeds produce
`some false` under a zero-error `MKtP` heuristic. -/
theorem nonBlackBox_gapMKtP_of_zeroErrorHeuristic :
    ∃ (p_rec : Polynomial ℕ) (c_rec C_gen D_gen c_gen : ℕ),
      (∀ s, s + 1 ≤ p_rec.eval s) ∧
      1 ≤ C_gen ∧ 1 ≤ D_gen ∧
      ∀ {r T θ k s₁ : ℕ} {prog : List Bool} {δ α : ℝ}
        {A : (Fin (S.m r) → Bool) → Option Bool} {x : BitString (S.msgLen r)},
        (∀ y : Fin (S.m r) → Bool,
          [!decide (A y = some false)] ∈ universalTMRunFor (delimit prog ++ List.ofFn y) T) →
        θ < S.m r - k →
        (∀ y : Fin (S.m r) → Bool, A y = some true → levinKt (List.ofFn y) ≤ θ) →
        (∀ y : Fin (S.m r) → Bool, levinKt (List.ofFn y) ≤ θ → A y ≠ some false) →
        (Finset.dens {y : Fin (S.m r) → Bool | A y = none} : ℝ) ≤ δ →
        (S.C r).ListDecodes (1 / 2 - ((1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α) / S.m r) →
        let len := 2 * r.size + 2 * (s₁ + 1) + S.ℓ r + 3
        let T_out := C_gen * (2 ^ max r.size (s₁ + 1)) ^ D_gen * (len + 1) ^ D_gen
        let t_min := p_rec.eval (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 2 * prog.length + T + 2)
        let B_kt := S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r) +
          2 * r.size + 4 * prog.length + 2 * T.size + Nat.clog 2 t_min + c_rec
        ((levinKt (List.ofFn x) ≤ s₁ →
          2 * r.size + 2 * (s₁ + 1) + S.ℓ r + Nat.clog 2 T_out + c_gen ≤ θ →
          ∀ z : Fin (S.ℓ r) → Bool, A (generator (S.D r) ((S.C r).encode x) z) ≠ some false) ∧
         ((B_kt : ℕ∞) < levinKt (List.ofFn x) →
          α ≤ Finset.dens {z : Fin (S.ℓ r) → Bool |
            A (generator (S.D r) ((S.C r).encode x) z) = some false})) := by
  obtain ⟨p_rec, c_rec, hp_ge, hkt⟩ := S.nonBlackBox_levinKt_le_of_distinguisher
  obtain ⟨C_gen, D_gen, c_gen, hC, hD, hgen⟩ := S.exists_levinKt_generator_le_of_mem_MINKT
  refine ⟨p_rec, c_rec, C_gen, D_gen, c_gen, hp_ge, hC, hD, ?_⟩
  intro r T θ k s₁ prog δ α A x hprog_neg hθ hA_true hA_no hnone hC_dec
  dsimp only
  constructor
  · intro hyes hbound z
    obtain ⟨p_x, t_x, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat (List.ofFn x)
    have hs_in : p_x.length + Nat.clog 2 t_x ≤ s₁ := hopt ▸ levinKtNat_le_iff.mpr hyes
    have hclog_succ : Nat.clog 2 (t_x + 1) ≤ Nat.clog 2 t_x + 1 := by
      refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
      rw [pow_succ']
      have := Nat.le_pow_clog Nat.one_lt_two t_x
      have := Nat.one_le_two_pow (n := Nat.clog 2 t_x)
      omega
    have hmin_in : (⟨List.ofFn x, t_x, p_x.length⟩ : MINKT.Instance) ∈ MINKT :=
      timeBoundedAt_le_natCast_iff.mpr ⟨p_x, le_rfl, hp_run⟩
    have hT_mono :
        C_gen * (2 ^ max r.size (Nat.clog 2 (t_x + 1))) ^ D_gen *
            (2 * r.size + 2 * p_x.length + 2 * Nat.clog 2 (t_x + 1) + S.ℓ r + 3 + 1) ^ D_gen ≤
          C_gen * (2 ^ max r.size (s₁ + 1)) ^ D_gen *
            (2 * r.size + 2 * (s₁ + 1) + S.ℓ r + 3 + 1) ^ D_gen := by
      have hmax : max r.size (Nat.clog 2 (t_x + 1)) ≤ max r.size (s₁ + 1) :=
        max_le_max_left r.size (by omega)
      have hlen : 2 * r.size + 2 * p_x.length + 2 * Nat.clog 2 (t_x + 1) + S.ℓ r + 3 + 1 ≤
          2 * r.size + 2 * (s₁ + 1) + S.ℓ r + 3 + 1 := by omega
      gcongr
    have hcl := Nat.clog_mono_right 2 hT_mono
    exact hA_no _ ((hgen z hmin_in).trans (Nat.cast_le.mpr (by omega)))
  · intro hno
    by_contra hlt
    push Not at hlt
    have hA_true_tb : ∀ y : Fin (S.m r) → Bool, A y = some true →
        timeBoundedAt (max (S.m r + 1) (2 ^ θ)) (List.ofFn y) ≤ θ := by
      intro y hy
      obtain ⟨p, hplen, hp⟩ := levinKt_le_natCast_iff_exists_runFor_two_pow.mp (hA_true y hy)
      refine timeBoundedAt_le_natCast_iff.mpr ⟨p, hplen, universalTMRunFor_mono p ?_
        (by simpa [universalTM_runFor] using hp)⟩
      exact (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le _ _)).trans (le_max_right _ _)
    have hadv := advantage_not_test_ge_of_zeroError
      (generator (S.D r) ((S.C r).encode x)) A (le_max_left _ _) hθ hA_true_tb hnone hlt
    have hbound := hkt (r := r) (prog := prog) (T := T)
      (ε := (1 - δ - (2 : ℝ) ^ (-(k : ℝ))) - α)
      (test := fun y => !decide (A y = some false)) (x := x) hprog_neg hC_dec hadv
    exact not_lt_of_ge hbound hno

end PolyTimeNWScheme

/-- **Repeated-seed `coRP` error amplification:**
When a single random seed `z` satisfies a predicate `P` (e.g. detecting a NO-instance
`A (G(x; z)) = some false`) with density at least `α`, the fraction of `rep`-tuples of independent
seeds (`Fin rep → Fin ℓ → Bool`) for which no seed satisfies `P` is at most `(1 - α) ^ rep`.
(Zero false rejection on YES-instances where `∀ z, ¬ P z` is immediate separately.) -/
theorem repeatedSeed_amplification {ℓ : ℕ} (P : (Fin ℓ → Bool) → Prop) [DecidablePred P]
    {α : ℝ} (hdetect : α ≤ Finset.dens {z : Fin ℓ → Bool | P z}) (rep : ℕ) :
    (Finset.dens {zs : Fin rep → (Fin ℓ → Bool) | ∀ i, ¬ P (zs i)} : ℝ) ≤ (1 - α) ^ rep := by
  have hcomp_dens :
      (Finset.dens {z : Fin ℓ → Bool | ¬ P z} : ℝ) ≤ 1 - α := by
    have hsplit : (Finset.dens {z : Fin ℓ → Bool | P z} : ℝ) +
        Finset.dens {z : Fin ℓ → Bool | ¬ P z} = 1 := by
      norm_cast
      simpa using Finset.dens_filter_add_dens_filter_not_eq_dens
        (s := (Finset.univ : Finset (Fin ℓ → Bool))) P
    linarith
  have hpi :
      ({zs : Fin rep → (Fin ℓ → Bool) | ∀ i, ¬ P (zs i)} : Finset _).card =
        ({z : Fin ℓ → Bool | ¬ P z} : Finset _).card ^ rep := by
    have heq :
        ({zs : Fin rep → (Fin ℓ → Bool) | ∀ i, ¬ P (zs i)} : Finset _) =
          Fintype.piFinset fun _ : Fin rep => {z : Fin ℓ → Bool | ¬ P z} := by
      ext zs
      simp
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
  have hdens_eq :
      (Finset.dens {zs : Fin rep → (Fin ℓ → Bool) | ∀ i, ¬ P (zs i)} : ℝ) =
        (Finset.dens {z : Fin ℓ → Bool | ¬ P z} : ℝ) ^ rep := by
    rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, hpi]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_fin, NNRat.cast_div,
      NNRat.cast_natCast, NNRat.cast_pow, Nat.cast_pow]
    rw [div_pow, ← pow_mul]
  rw [hdens_eq]
  exact pow_le_pow_left₀ (by positivity) hcomp_dens rep

end Cslib.Kolmogorov.KtNonBlackBox
