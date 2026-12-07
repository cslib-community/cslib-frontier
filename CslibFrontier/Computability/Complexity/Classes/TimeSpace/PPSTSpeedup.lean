/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Window
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.BlockNetwork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The PPST (1983) `Σ₄TIME` speedup for deterministic multitape Turing machines

Formalizes the `Σ₄TIME` deterministic speedup theorem of
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983]:
every deterministic multitape Turing machine running in time `t(n)` can be simulated in
four-quantifier alternating time `O(n + t(n) / (Nat.logStar (t n) + 1))`:

* `Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar`:
  `DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1))`.
* `Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id`:
  `DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id`.

## Architecture

1. **Honest-time `Σ₄TIME` clocking (`mem_SigmaFourTIME_of_honest_time_le`):** splits the four
   alternating blocks of length `L` via `Cslib.Complexity.lenDivConst_inO`, unframes the two
   existential blocks `u₁, u₃`, and instantiates `Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le`
   at `k = 4`, so dishonest witnesses exceeding the linear clock are truncated while preserving
   soundness.
2. **Shifted input-window simulation (`localIntervalStepData_shift_iff`):** restricts a `b`-step
   HPV interval replay (`Turing.MultiTapePTM.LocalIntervalStepData`) to the `3 * b`-bit slice
   `(x.drop base).take (3 * b)` of the input tape around `b * J none`, allowing
   `computableInPolyTime_localIntervalStepData` to run in time
   `poly(b + log q)` independent of `|x|`.
3. **`∃₁ ∀₂ ∃₃ ∀₄` segregator verifier (`ppstVerifier`):**
   - `∃₁` (`u₁`): guesses `(b, σ, J_idx, J_views)` with `b = (Nat.size T + 1) ^ D_b`,
     `q = ⌈T / b⌉`, and a segregator `J` of `scheduleMultiPushdownGraph σ` (`#J = O(q / log* q)`).
   - `∀₂` (`w₂`): picks an index `idx_J` selecting an epoch `v = J_idx[idx_J]`.
   - `∃₃` (`u₃`): guesses `(A_idx, A_views)` for the `J`-avoiding ancestor cone
     `ancestorsAvoiding (scheduleMultiPushdownGraph σ) J v` (`#A = O(q / log* q)`).
   - `∀₄` (`w₄`): picks an index `idx_A` selecting an epoch `u = A_idx[idx_A] ≤ v`, scans `σ` in
     `O(|σ| + q · polylog q)` time via `ComputableInO.streamFold_pair_final` to compute
     `scheduleBlock σ u`,
     `σ u`, and all `3 * k` providers `prevSlot σ u h d`, fetches the `O_k(1)` provider views in
     linear time via `dropUnary` + `headD'`, extracts the `3 * b`-bit input slice in linear time,
     and verifies the single `b`-step interval via `computableInPolyTime_localIntervalStepData`.

## References

* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On Determinism Versus Non-Determinism
  and Related Problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
* [J. Hopcroft, W. Paul, L. Valiant, *On Time Versus Space*][HopcroftPaulValiant1977]
-/

public section

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeNTM.ChoiceTable
open Finset Cslib.Complexity Cslib.Complexity.HPV Cslib.Turing

/-! ### Part 1: Honest-time `Σ₄TIME` clocking -/

/-- The four alternating blocks `(u₁, w₂, u₃, w₄)` passed to a `Σ₄TIME` verifier. -/
private structure SigmaFourWitness where
  /-- First existential witness block (`∃₁`). -/
  u₁ : List Bool
  /-- First universal challenge block (`∀₂`). -/
  w₂ : List Bool
  /-- Second existential witness block (`∃₃`). -/
  u₃ : List Bool
  /-- Second universal challenge block (`∀₄`). -/
  w₄ : List Bool

/-- Standard framed encoding of a four-block `Σ₄TIME` witness. -/
private enc_structure encSigmaFourWitness : SigmaFourWitness where
  u₁ : encBits,
  w₂ : encBits,
  u₃ : encBits,
  w₄ : encBits

private lemma length_encSigmaFourWitness (w : SigmaFourWitness) :
    (encSigmaFourWitness w).length =
      2 * w.u₁.length + 1 + (2 * w.w₂.length + 1 + (2 * w.u₃.length + 1 + w.w₄.length)) := by
  simp only [encSigmaFourWitness_apply, length_encProd, encBits_apply]

private theorem ofBits_append_replicate_false (n m : ℕ) :
    ofBits (encNat n ++ List.replicate m false) = n := by
  have hrep : (List.replicate m false).foldr Nat.bit 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  rw [ofBits, List.foldr_append, hrep]
  exact Nat.foldr_bit_bits n

private lemma framePad_spec (u : List Bool) {L : ℕ} (h : (delimit u).length ≤ L) :
    let b := delimit u ++ List.replicate (L - (delimit u).length) false
    b.length = L ∧ undelimit b = u :=
  ⟨by rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' h],
   undelimit_delimit_append u _⟩

/-- Membership in `SigmaKTIME 4 enc t` from a deterministic verifier `V` whose runtime is bounded
only on *honest* existential witnesses `(u₁, u₃)`. The existential blocks are framed inside their
length-`L` slots while the universal blocks are raw length-`L` words; instantiates
`Cslib.Complexity.mem_SigmaKTIME_of_honest_time_le` at `k = 4`. -/
private theorem mem_SigmaFourTIME_of_honest_time_le {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {t : ℕ → ℕ}
    {V : α × SigmaFourWitness → Bool} {T S : α × SigmaFourWitness → ℕ} {K : ℕ}
    (hV : ComputableInO V (encProd enc encSigmaFourWitness) encBool T S)
    (hcomplete : ∀ a ∈ A, ∃ u₁ : List Bool,
      u₁.length ≤ K * t (enc a).length + K ∧
      ∀ w₂ : List Bool, ∃ u₃ : List Bool,
        u₃.length ≤ K * t (enc a).length + K ∧
        (∀ w₄ : List Bool, V (a, ⟨u₁, w₂, u₃, w₄⟩) = true) ∧
        ∀ w₄ : List Bool,
          T (a, ⟨u₁, w₂, u₃, w₄⟩) ≤
            K * ((enc a).length + t (enc a).length + w₂.length + w₄.length + 1))
    (hsound : ∀ a L (u₁ : List Bool),
      K * t (enc a).length + K + 1 ≤ L → u₁.length ≤ L →
      (∀ w₂ : List Bool, w₂.length = L →
        ∃ u₃ : List Bool, u₃.length ≤ L ∧
          ∀ w₄ : List Bool, w₄.length = L → V (a, ⟨u₁, w₂, u₃, w₄⟩) = true) →
      a ∈ A) :
    A ∈ SigmaKTIME 4 enc t := by
  let eRaw := encProd enc encBits
  have hw := ComputableInO.snd enc encBits
  have hL := (lenDivConst_inO (by decide : 0 < 4)).comp_linear hw
  have htake {f : α × List Bool → List Bool}
      (hf : ComputableInO f eRaw encBits (fun x => (eRaw x).length) (fun x => (eRaw x).length)) :=
    ComputableInDegree.bitsTake.inO_one.comp_linear
      ((hf.prod hL).mono (T' := fun x => (eRaw x).length) (S' := fun x => (eRaw x).length) 2
        (fun _ => by dsimp only [eRaw]; omega) (fun _ => by dsimp only [eRaw]; omega))
  have hdrop {f : α × List Bool → List Bool}
      (hf : ComputableInO f eRaw encBits (fun x => (eRaw x).length) (fun x => (eRaw x).length)) :=
    ComputableInDegree.bitsDrop.inO_one.comp_linear
      ((hf.prod hL).mono (T' := fun x => (eRaw x).length) (S' := fun x => (eRaw x).length) 2
        (fun _ => by dsimp only [eRaw]; omega) (fun _ => by dsimp only [eRaw]; omega))
  have hunf : ComputableInO undelimit encBits encBits List.length List.length :=
    ComputableInO.of_linear (.of_undelimit fun _ => rfl)
  have hr₁ := hdrop hw
  have hr₂ := hdrop hr₁
  let unpack (w : List Bool) : SigmaFourWitness :=
    let L := w.length / 4
    let r₁ := w.drop L
    let r₂ := r₁.drop L
    ⟨undelimit (w.take L), r₁.take L, undelimit (r₂.take L), r₂.drop L⟩
  have hwit : ComputableInO (fun x : α × List Bool => unpack x.2) eRaw encSigmaFourWitness
      (fun x => (eRaw x).length) (fun x => (eRaw x).length) :=
    (((hunf.comp_linear (htake hw)).prod
        ((htake hr₁).prod ((hunf.comp_linear (htake hr₂)).prod (hdrop hr₂)))).mono
      (T' := fun x => (eRaw x).length) (S' := fun x => (eRaw x).length) 4
      (fun _ => by dsimp only [eRaw]; omega) (fun _ => by dsimp only [eRaw]; omega)).of_enc_eq
      (g := fun x => unpack x.2) (encC := encSigmaFourWitness) fun _ => rfl
  have hparse : ComputableInO (fun x : α × List Bool => (x.1, unpack x.2)) eRaw
      (encProd enc encSigmaFourWitness) (fun x => (eRaw x).length) (fun x => (eRaw x).length) :=
    ((ComputableInO.fst enc encBits).prod hwit).mono 2
      (fun _ => by dsimp only [eRaw]; omega) (fun _ => by dsimp only [eRaw]; omega)
  have hunpack_blocks (b₁ b₂ b₃ b₄ : List Bool) (L : ℕ)
      (h₁ : b₁.length = L) (h₂ : b₂.length = L) (h₃ : b₃.length = L) (h₄ : b₄.length = L) :
      unpack (b₁ ++ (b₂ ++ (b₃ ++ b₄))) = ⟨undelimit b₁, b₂, undelimit b₃, b₄⟩ := by
    have hlen : (b₁ ++ (b₂ ++ (b₃ ++ b₄))).length / 4 = L := by
      simp only [List.length_append, h₁, h₂, h₃, h₄]
      omega
    simp only [unpack, hlen, List.take_left' h₁, List.drop_left' h₁,
      List.take_left' h₂, List.drop_left' h₂, List.take_left' h₃, List.drop_left' h₃]
  refine mem_SigmaKTIME_of_honest_time_le (k := 4) (by decide) (c := 2 * K + 3) (K := K + 1)
    (hV.comp hparse) (fun a haA L hL => ?_) (fun a L hL hAlt => ?_)
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil]
    obtain ⟨u₁, hu₁_len, hu₁_ok⟩ := hcomplete a haA
    obtain ⟨hb₁_len, hb₁_unf⟩ := framePad_spec u₁ (L := L) (by rw [length_delimit]; nlinarith)
    refine ⟨_, hb₁_len, fun b₂ hb₂_len => ?_⟩
    obtain ⟨u₃, hu₃_len, hu₃_ok, hu₃_time⟩ := hu₁_ok b₂
    obtain ⟨hb₃_len, hb₃_unf⟩ := framePad_spec u₃ (L := L) (by rw [length_delimit]; nlinarith)
    refine ⟨_, hb₃_len, fun b₄ hb₄_len => ?_⟩
    set b₁ := delimit u₁ ++ List.replicate (L - (delimit u₁).length) false
    set b₃ := delimit u₃ ++ List.replicate (L - (delimit u₃).length) false
    set w := b₁ ++ (b₂ ++ (b₃ ++ b₄))
    have hunp : unpack w = ⟨u₁, b₂, u₃, b₄⟩ := by
      rw [hunpack_blocks b₁ b₂ b₃ b₄ L hb₁_len hb₂_len hb₃_len hb₄_len, hb₁_unf, hb₃_unf]
    simp only [Function.comp_apply, hunp]
    refine ⟨hu₃_ok b₄, ?_⟩
    have heRaw_len : (encProd enc encBits (a, w)).length = 2 * (enc a).length + 1 + 4 * L := by
      simp only [w, length_encProd, encBits_apply, List.length_append, hb₁_len, hb₂_len, hb₃_len,
        hb₄_len]
      ring
    have ht_le : t (enc a).length ≤ L :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * K + 3)).trans hL)
    have hT_le : T (a, ⟨u₁, b₂, u₃, b₄⟩) ≤ K * ((encProd enc encBits (a, w)).length + 1) :=
      (hu₃_time b₄).trans (Nat.mul_le_mul_left K (by omega))
    have hgoal : (K + 1) * (encProd enc encBits (a, w)).length + (K + 1) =
        K * ((encProd enc encBits (a, w)).length + 1) +
          ((encProd enc encBits (a, w)).length + 1) := by
      ring
    dsimp only [eRaw]
    omega
  · simp only [show List.replicate 4 L = [L, L, L, L] from rfl,
      alternation_true_cons, alternation_false_cons, alternation_nil, List.append_nil] at hAlt
    obtain ⟨b₁, hb₁_len, hall₂⟩ := hAlt
    have hKt_le : K * t (enc a).length + K + 1 ≤ L := by
      have hexp : (2 * K + 3) * t (enc a).length =
          2 * (K * t (enc a).length) + 3 * t (enc a).length := by ring
      omega
    refine hsound a L (undelimit b₁) hKt_le
      ((length_undelimit_le b₁).trans_eq hb₁_len) fun b₂ hb₂_len => ?_
    obtain ⟨b₃, hb₃_len, hall₄⟩ := hall₂ b₂ hb₂_len
    refine ⟨undelimit b₃, (length_undelimit_le b₃).trans_eq hb₃_len, fun b₄ hb₄_len => ?_⟩
    simpa only [Function.comp_apply,
      hunpack_blocks b₁ b₂ b₃ b₄ L hb₁_len hb₂_len hb₃_len hb₄_len] using hall₄ b₄ hb₄_len

/-! ### Part 2: Shifted `3 * b`-bit input window -/

private theorem inputAt_drop_take {x : List Bool} {base m p : ℕ}
    (h1 : 0 < base → 1 ≤ p)
    (h2 : base + m < x.length → p ≤ m) :
    inputAt ((x.drop base).take m) p = inputAt x (p + base) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hb0 : base = 0 := by by_contra h; have := h1 (Nat.pos_of_ne_zero h); omega
    subst hb0
    rfl
  · simp only [inputAt, Nat.ne_of_gt hp, ↓reduceIte, show p + base ≠ 0 by omega,
      show p + base - 1 = base + (p - 1) by omega]
    by_cases hlt : p - 1 < m
    · rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
    · have hge : x.length ≤ base + m := by
        by_contra hc; push Not at hc; have := h2 hc; omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem moveInputPosNat_shift {x : List Bool} {base m p : ℕ} (dir : SignType)
    (hbase_le : base ≤ x.length)
    (hp_le : p ≤ ((x.drop base).take m).length + 1)
    (h1 : 0 < base → 1 ≤ p)
    (h2 : base + m < x.length → p ≤ m) :
    moveInputPosNat ((x.drop base).take m).length p dir + base =
      moveInputPosNat x.length (p + base) dir := by
  have hlen : ((x.drop base).take m).length = min m (x.length - base) := by
    simp only [List.length_take, List.length_drop]
  have hp_le' : p ≤ min m (x.length - base) + 1 := hlen ▸ hp_le
  cases dir
  · -- `SignType.zero`
    simp only [moveInputPosNat, hlen, show ((SignType.zero : SignType) : ℤ) = 0 from rfl]
    omega
  · -- `SignType.neg`
    simp only [moveInputPosNat, hlen, show ((SignType.neg : SignType) : ℤ) = -1 from rfl]
    rcases Nat.eq_zero_or_pos base with rfl | hbpos
    · omega
    · have := h1 hbpos; omega
  · -- `SignType.pos`
    simp only [moveInputPosNat, hlen, show ((SignType.pos : SignType) : ℤ) = 1 from rfl]
    by_cases hbm : base + m < x.length
    · have hp_m := h2 hbm
      rw [Nat.min_eq_left (by omega)] at hp_le' ⊢
      omega
    · rw [Nat.min_eq_right (by omega)] at hp_le' ⊢
      omega

private lemma moveInputPosNat_bounds (n p : ℕ) (hp : p ≤ n + 1) (d : SignType) :
    moveInputPosNat n p d ≤ n + 1 ∧ p - 1 ≤ moveInputPosNat n p d ∧
      moveInputPosNat n p d ≤ p + 1 := by
  cases d <;> simp only [moveInputPosNat,
    show ((SignType.zero : SignType) : ℤ) = 0 from rfl,
    show ((SignType.neg : SignType) : ℤ) = -1 from rfl,
    show ((SignType.pos : SignType) : ℤ) = 1 from rfl] <;> omega

private theorem localRun_shift {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) (x : List Bool) (base m : ℕ)
    (hbase_le : base ≤ x.length) (coins : List Bool)
    (lW lO : LocalCfg k State)
    (hst : lW.state = lO.state) (hpos : lW.inputPos + base = lO.inputPos)
    (hwt : lW.workTapes = lO.workTapes) (hwp : lW.workTapePos = lO.workTapePos)
    (htr : lW.track = lO.track)
    (hple : lW.inputPos ≤ ((x.drop base).take m).length + 1)
    (hleft : 0 < base → coins.length ≤ lW.inputPos)
    (hright : base + m < x.length → lW.inputPos + coins.length ≤ m + 1) :
    let rW := machine.localRun ((x.drop base).take m) coins lW
    let rO := machine.localRun x coins lO
    rW.state = rO.state ∧ rW.inputPos + base = rO.inputPos ∧
      rW.workTapes = rO.workTapes ∧ rW.workTapePos = rO.workTapePos ∧ rW.track = rO.track := by
  induction coins generalizing lW lO with
  | nil => exact ⟨hst, hpos, hwt, hwp, htr⟩
  | cons bit rest ih =>
    have h1 : 0 < base → 1 ≤ lW.inputPos := fun hb =>
      Nat.succ_le_of_lt ((Nat.succ_pos rest.length).trans_le (hleft hb))
    have h2 : base + m < x.length → lW.inputPos ≤ m := fun hbm => by
      have := hright hbm
      simp only [List.length_cons] at this
      omega
    have hsym : inputAt ((x.drop base).take m) lW.inputPos = inputAt x lO.inputPos :=
      hpos ▸ inputAt_drop_take h1 h2
    have hact : machine.coinAction lW.state (inputAt ((x.drop base).take m) lW.inputPos)
          (fun h => (lW.workTapes h).head) bit =
        machine.coinAction lO.state (inputAt x lO.inputPos)
          (fun h => (lO.workTapes h).head) bit := by
      rw [hst, hsym, hwt]
    set a := machine.coinAction lW.state (inputAt ((x.drop base).take m) lW.inputPos)
      (fun h => (lW.workTapes h).head) bit
    have hbd := moveInputPosNat_bounds ((x.drop base).take m).length lW.inputPos hple a.inputTape
    have hstep_pos : (machine.localCoinStep ((x.drop base).take m) lW bit).inputPos =
        moveInputPosNat ((x.drop base).take m).length lW.inputPos a.inputTape := rfl
    refine ih _ _ (by simp only [localCoinStep, hst, hsym, hwt]) ?_
      (by funext h; simp only [localCoinStep, hst, hsym, hwt])
      (by funext h; simp only [localCoinStep, hst, hsym, hwt, hwp])
      (by simp only [localCoinStep, hst, hsym, hwt, htr])
      (hstep_pos ▸ hbd.1) (fun hb => ?_) (fun hbm => ?_)
    · simp only [localCoinStep, ← hact]
      rw [← hpos]
      exact moveInputPosNat_shift a.inputTape hbase_le hple h1 h2
    · have hl := hleft hb
      simp only [List.length_cons] at hl
      rw [hstep_pos]
      omega
    · have hr := hright hbm
      simp only [List.length_cons] at hr
      rw [hstep_pos]
      omega

private lemma shift_base_spec {b xlen off : ℕ} {J₀ : ℤ}
    (hb : 0 < b) (hoff : off < b) (hlo : -1 ≤ (b : ℤ) * J₀ + off)
    (hhi : (b : ℤ) * J₀ + off ≤ xlen) :
    let base : ℕ := ((b : ℤ) * (J₀ - 1)).toNat
    let J' : ℤ := min J₀ 1
    (b : ℤ) * J' + (base : ℤ) = (b : ℤ) * J₀ ∧ base ≤ xlen ∧
      -1 ≤ (b : ℤ) * J' + off ∧ (b : ℤ) * J' + off ≤ min (3 * b) (xlen - base) ∧
      (0 < base → J' = 1) := by
  intro base J'
  rcases le_or_gt J₀ 1 with hJ | hJ
  · have hnp : (b : ℤ) * (J₀ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hb0 : base = 0 := Int.toNat_of_nonpos hnp
    have hJ' : J' = J₀ := min_eq_left hJ
    have hmul : (b : ℤ) * J₀ ≤ b := by nlinarith
    refine ⟨by rw [hJ', hb0]; simp, by omega, hJ' ▸ hlo, ?_, fun h => by omega⟩
    rw [hJ', hb0]
    omega
  · have hnn : 0 ≤ (b : ℤ) * (J₀ - 1) := mul_nonneg (by omega) (by omega)
    have hb_eq : (base : ℤ) = (b : ℤ) * (J₀ - 1) := Int.toNat_of_nonneg hnn
    have hJ' : J' = 1 := min_eq_right (by omega)
    have hmul : (b : ℤ) * (J₀ - 1) ≤ (b : ℤ) * J₀ + off := by nlinarith
    have hsub : (b : ℤ) * (J₀ - 1) = (b : ℤ) * J₀ - b := by ring
    refine ⟨by rw [hJ', hb_eq]; ring, by omega, by rw [hJ']; omega, ?_, fun _ => hJ'⟩
    rw [hJ']
    omega

/-- **Shifted input-window equivalence:** restricting a `≤ b`-step `LocalIntervalStepData` to the
`3 * b`-bit input window `(x.drop base).take (3 * b)` (with `base = (b * (J none - 1)).toNat` and
`J_shift = Function.update J none (min (J none) 1)`) is equivalent to the full-input interval
condition whenever the entering input head lies on `x` (or its boundary markers). -/
private theorem localIntervalStepData_shift_iff {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State) {b : ℕ} (hb : 0 < b) (x : List Bool)
    (J : Option (Fin k) → ℤ) (δ : Option (Fin k) → SignType)
    (cIn : ControlData k State) (wIn : Fin k → List (Option Bool))
    (cOut : ControlData k State) (wOut : Fin k → List (Option Bool))
    {coins : List Bool} (hcoins : coins.length ≤ b)
    (hoff : cIn.2.1 none < b)
    (hin_lo : -1 ≤ (b : ℤ) * J none + cIn.2.1 none)
    (hin_hi : (b : ℤ) * J none + cIn.2.1 none ≤ x.length) :
    let base : ℕ := ((b : ℤ) * (J none - 1)).toNat
    let x_win : List Bool := (x.drop base).take (3 * b)
    let J_shift : Option (Fin k) → ℤ := Function.update J none (min (J none) 1)
    machine.LocalIntervalStepData b x_win J_shift δ cIn wIn cOut wOut coins ↔
      machine.LocalIntervalStepData b x J δ cIn wIn cOut wOut coins := by
  intro base x_win J_shift
  obtain ⟨hbase_add', hbase_le, hcoordW_lo', hcoordW_hi', hpos_J'⟩ :=
    shift_base_spec hb hoff hin_lo hin_hi
  have hJs_none : J_shift none = min (J none) 1 := Function.update_self none _ J
  have hbase_add : (b : ℤ) * J_shift none + (base : ℤ) = (b : ℤ) * J none := hJs_none ▸ hbase_add'
  have hwin_len : x_win.length = min (3 * b) (x.length - base) := by
    simp only [x_win, List.length_take, List.length_drop]
  have hcoordW_lo : -1 ≤ (b : ℤ) * J_shift none + cIn.2.1 none := hJs_none ▸ hcoordW_lo'
  have hcoordW_hi : (b : ℤ) * J_shift none + cIn.2.1 none ≤ x_win.length :=
    hwin_len.symm ▸ hJs_none ▸ hcoordW_hi'
  have hcoordW_le : (b : ℤ) * J_shift none + cIn.2.1 none ≤ 2 * b - 1 := by
    have : J_shift none ≤ 1 := hJs_none ▸ min_le_right _ _
    nlinarith
  set lW := localStartData b x_win J_shift cIn wIn
  set lO := localStartData b x J cIn wIn
  have hlW_pos : lW.inputPos = ((b : ℤ) * J_shift none + cIn.2.1 none + 1).toNat := by
    simp only [lW, localStartData, inputPosOfCoord]
    rw [dite_eq_left (by omega)]
  have hlO_pos : lO.inputPos = ((b : ℤ) * J none + cIn.2.1 none + 1).toNat := by
    simp only [lO, localStartData, inputPosOfCoord]
    rw [dite_eq_left (by omega)]
  have hpos_eq : lW.inputPos + base = lO.inputPos := by
    rw [hlW_pos, hlO_pos]
    omega
  have hwp : lW.workTapePos = lO.workTapePos := funext fun h => by
    simp only [lW, lO, localStartData, J_shift, Function.update_of_ne (Option.some_ne_none h)]
  obtain ⟨hst, hpos, hwt', hwp', htr⟩ :=
    localRun_shift machine x base (3 * b) hbase_le coins lW lO rfl hpos_eq rfl hwp rfl
      (by dsimp only [x_win] at hcoordW_hi; rw [hlW_pos]; omega)
      (fun hbpos => by rw [hlW_pos, hJs_none, hpos_J' hbpos]; omega)
      (fun _ => by rw [hlW_pos]; omega)
  set rW := machine.localRun x_win coins lW
  set rO := machine.localRun x coins lO
  have hcoord_eq (head : Option (Fin k)) :
      (rW.headCoord head = (b : ℤ) * (J_shift head + δ head) + cOut.2.1 head) ↔
        (rO.headCoord head = (b : ℤ) * (J head + δ head) + cOut.2.1 head) := by
    cases head with
    | none =>
      simp only [LocalCfg.headCoord]
      have : (rO.inputPos : ℤ) = (rW.inputPos : ℤ) + (base : ℤ) := by exact_mod_cast hpos.symm
      rw [this]
      constructor <;> intro h <;> linarith [hbase_add]
    | some h =>
      simp only [LocalCfg.headCoord, hwp', J_shift,
        Function.update_of_ne (Option.some_ne_none h)]
  have hwin_eq (h : Fin k) :
      rW.windowCellsAt b (J_shift (some h)) h = rO.windowCellsAt b (J (some h)) h := by
    simp only [LocalCfg.windowCellsAt, hwt', hwp', J_shift,
      Function.update_of_ne (Option.some_ne_none h)]
  simp only [LocalIntervalStepData]
  change (rW.state = cOut.1 ∧ rW.track = cOut.2.2 ∧
      (∀ head, cOut.2.1 head < b ∧
        rW.headCoord head = (b : ℤ) * (J_shift head + δ head) + cOut.2.1 head) ∧
      ∀ h, rW.windowCellsAt b (J_shift (some h)) h = wOut h) ↔
    (rO.state = cOut.1 ∧ rO.track = cOut.2.2 ∧
      (∀ head, cOut.2.1 head < b ∧
        rO.headCoord head = (b : ℤ) * (J head + δ head) + cOut.2.1 head) ∧
      ∀ h, rO.windowCellsAt b (J (some h)) h = wOut h)
  rw [hst, htr]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall_congr' fun head => and_congr_right fun _ => hcoord_eq head)
      (forall_congr' fun h => by rw [hwin_eq h])

/-! ### Part 3: Decoders, structured epoch views, and streaming scans -/

private instance : Nonempty OutputSummary := ⟨.empty⟩

private noncomputable def decoderFinite (α : Type) [Finite α] [Nonempty α] :
    Decoder (encFinite α) :=
  letI : Fintype α := Fintype.ofFinite α
  { decode := fun w =>
      (Fintype.equivFin α).symm ⟨w.length % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩
    decode_enc := fun a => by
      change (Fintype.equivFin α).symm
        ⟨(encUnary ((Fintype.equivFin α a).val)).length % Fintype.card α, _⟩ = a
      simp only [encUnary_apply, List.length_replicate,
        Nat.mod_eq_of_lt (Fintype.equivFin α a).isLt, Fin.eta, Equiv.symm_apply_apply]
    computable := by
      have hmod : ComputableInPolyTime
          (fun w : List Bool => (⟨w.length % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩ :
            Fin (Fintype.card α))) encBits (encFinite (Fin (Fintype.card α))) :=
        (ComputableInPolyTime.unary_finMod Fintype.card_pos
          (encFinite (Fin (Fintype.card α)))).comp ComputableInPolyTime.length_bits
      exact ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin (Fintype.card α)))
        (encOut := encFinite α) (Fintype.equivFin α).symm).comp hmod).exists_degree }

private noncomputable def decoderPi {Index Value : Type} [Fintype Index] {enc : Value ↪ List Bool}
    (D : Decoder enc) : Decoder (encPi (Index := Index) enc) where
  decode w i := D.decode ((frames w).getD (Fintype.equivFin Index i).val [])
  decode_enc f := by
    funext i
    rw [encPi_apply, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_ofFn]
    simp only [(Fintype.equivFin Index i).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
      Option.map_some, Option.getD_some, D.decode_enc]
  computable := by
    refine (ComputableInPolyTime.pi fun i => D.computableInPolyTime.comp
      ((ComputableInPolyTime.listGetD (encA := encBits) []).comp
        (computableInPolyTime_frames.prod
          (ComputableInPolyTime.const (Fintype.equivFin Index i).val)))).exists_degree

/-- Leaving view of a single HPV epoch: its control record and its `k` 3-block work-tape
windows (each a list of `3 * b` optional Boolean cells). -/
private structure EpochView (k : ℕ) (State : Type) where
  ctrl : ControlData k State
  win : Fin k → List (Option Bool)

section
variable {k : ℕ} {State : Type} [Finite State]

noncomputable section

private enc_structure encEpochView : EpochView k State where
  ctrl : (encControlData (k := k) (State := State)),
  win : (encPi (Index := Fin k) (encList (encOption encBool)))

end
end

private noncomputable def decoderEpochView (k : ℕ) (State : Type) [Finite State] :
    Decoder (encEpochView (k := k) (State := State)) :=
  let DctrlProd : Decoder
      (encProd (encFinite (Option State)) (encProd (encPi encUnary) (encFinite OutputSummary))) :=
    Decoder.pair (decoderFinite (Option State))
      (Decoder.pair (decoderPi Decoder.unary) (decoderFinite OutputSummary))
  let Dctrl : Decoder (encControlData (k := k) (State := State)) :=
    { decode := DctrlProd.decode
      decode_enc := fun c => by rw [encControlData_apply]; exact DctrlProd.decode_enc c
      computable :=
        let ⟨d, e, h⟩ := DctrlProd.computable
        ⟨d, e, h.of_enc_eq fun w => encControlData_apply (DctrlProd.decode w)⟩ }
  let Dwin : Decoder (encPi (Index := Fin k) (encList (encOption encBool))) :=
    decoderPi (Decoder.list (Decoder.option Decoder.bool))
  Decoder.map (Decoder.pair Dctrl Dwin) (fun p => ⟨p.1, p.2⟩) (fun v => (v.ctrl, v.win))
    (fun _ => rfl) (fun _ => rfl)

private lemma length_encEpochView_le {k : ℕ} {State : Type} [Finite State]
    (b : ℕ) (v : EpochView k State)
    (hoff : ∀ head, v.ctrl.2.1 head ≤ b)
    (hwin : ∀ h, (v.win h).length ≤ 3 * b) :
    (encEpochView v).length ≤
      (4 * Nat.card (Option State) + 40 * (k + 1) + 20) * (b + 1) := by
  have hst : (encFinite (Option State) v.ctrl.1).length < Nat.card (Option State) :=
    length_encFinite_lt _
  have htr : (encFinite OutputSummary v.ctrl.2.2).length < Nat.card OutputSummary :=
    length_encFinite_lt _
  have hcard_tr : Nat.card OutputSummary = 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have hoff_len : (encPi encUnary v.ctrl.2.1).length ≤ (k + 1) * (2 * b + 1) := by
    have h := length_encPi_le encUnary v.ctrl.2.1 (bound := b) fun head => by
      simpa only [encUnary_apply, List.length_replicate] using hoff head
    simpa only [Fintype.card_option, Fintype.card_fin] using h
  have hctrl_len : (encControlData v.ctrl).length ≤
      2 * Nat.card (Option State) + 2 * ((k + 1) * (2 * b + 1)) + 8 := by
    simp only [encControlData_apply, length_encProd]
    omega
  have hwin_entry (h : Fin k) : (encList (encOption encBool) (v.win h)).length ≤ 15 * b := by
    have hle := length_encList_le (encOption encBool) (v.win h) (b := 2) fun o _ => by
      cases o <;> simp
    have := hwin h
    omega
  have hwin_len : (encPi (encList (encOption encBool)) v.win).length ≤ k * (30 * b + 1) := by
    have h := length_encPi_le (encList (encOption encBool)) v.win (bound := 15 * b) hwin_entry
    simpa only [Fintype.card_fin, show 2 * (15 * b) + 1 = 30 * b + 1 by ring] using h
  simp only [encEpochView_apply, encEpochViewFields, length_encProd]
  nlinarith

/-- Extract block slot `d : Fin 3` (`b` cells) from a `3 * b`-cell window list. -/
private def extractSlot (b : ℕ) (cells : List (Option Bool)) (d : Fin 3) : List (Option Bool) :=
  (cells.drop (d.val * b)).take b

private lemma getElem_map_range_zmod {b : ℕ} (f : ZMod b → Option Bool) {r : ℕ} (hr : r < b) :
    ((List.range b).map fun i : ℕ => f (i : ZMod b))[r]'(by simp [hr]) = f (r : ZMod b) := by
  simp

private lemma extractSlot_windowCells {b : ℕ} (hb : 0 < b) (w : Fin 3 → ZMod b → Option Bool)
    (d : Fin 3) :
    extractSlot b (windowCells b w) d =
      (List.range b).map fun r : ℕ => w d (r : ZMod b) := by
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have hlenR : ((List.range b).map fun r : ℕ => w d (r : ZMod b)).length = b := by simp
  refine List.ext_getElem ?_ fun r h₁ h₂ => ?_
  · unfold extractSlot windowCells
    rw [hlenR, List.length_take, List.length_drop, List.length_map, List.length_range]
    have hd : d.val ≤ 2 := Nat.lt_succ_iff.mp d.isLt
    have hmul : d.val * b + b ≤ 3 * b := by nlinarith
    exact Nat.min_eq_left (by omega)
  · have hr_lt : r < b := hlenR ▸ h₂
    have hdiv : (d.val * b + r) / b = d.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr_lt, zero_add]
    have hcast : ((d.val * b + r : ℕ) : ZMod b) = (r : ZMod b) := by
      push_cast; simp
    have hlt3 : (d.val * b + r) / b < 3 := hdiv.symm ▸ d.isLt
    have hfin : (⟨(d.val * b + r) / b, hlt3⟩ : Fin 3) = d := Fin.ext hdiv
    rw [getElem_map_range_zmod (w d) hr_lt]
    simp only [extractSlot, windowCells, List.getElem_take, List.getElem_drop,
      List.getElem_map, List.getElem_range]
    rw [dite_eq_left hlt3, hcast, hfin]

private lemma windowCells_eq_append_slots {b : ℕ} (hb : 0 < b)
    (w : Fin 3 → ZMod b → Option Bool) :
    windowCells b w =
      (List.range b).map (fun r : ℕ => w 0 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 1 (r : ZMod b)) ++
      (List.range b).map (fun r : ℕ => w 2 (r : ZMod b)) := by
  rw [← extractSlot_windowCells hb w 0, ← extractSlot_windowCells hb w 1,
    ← extractSlot_windowCells hb w 2]
  set l := windowCells b w
  have hl : l.length = 3 * b := by simp [l, windowCells]
  simp only [extractSlot, Fin.val_zero, zero_mul, List.drop_zero, Fin.val_one, one_mul,
    Fin.val_two]
  have h2 : (l.drop (2 * b)).take b = l.drop (2 * b) := List.take_of_length_le (by simp [hl]; omega)
  rw [h2, List.append_assoc, show (2 * b) = b + b by omega, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

private lemma replicate_none_eq_map_range (b : ℕ) :
    List.replicate b (none : Option Bool) = (List.range b).map (fun _ => none) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => by simp

/-! #### Index-table lookup (`findPosByVal`) via `ComputableInO.streamFold_pair_final` -/

private structure FindIdxState where
  cur : ℕ
  target : ℕ
  found : Option ℕ

private enc_structure encFindIdxState : FindIdxState where
  cur : encNat,
  target : encNat,
  found : (encOption encNat)

private def findIdxStep (p : FindIdxState × List Bool) : FindIdxState :=
  ⟨p.1.cur + 1, p.1.target,
    match p.1.found with
    | some pos => some pos
    | none => if ofBits p.2 = p.1.target then some p.1.cur else none⟩

private def findPosByVal (target : ℕ) (xs : List (List Bool)) : Option ℕ :=
  (xs.foldl (fun s a => findIdxStep (s, a)) ⟨0, target, none⟩).found

private lemma findIdx_foldl_inv (xs : List (List Bool)) (st : FindIdxState) :
    let res := xs.foldl (fun s a => findIdxStep (s, a)) st
    res.cur = st.cur + xs.length ∧ res.target = st.target ∧
      (∀ p, res.found = some p → (st.found = some p ∨ p < st.cur + xs.length)) ∧
      (st.found = none →
        (∀ p, res.found = some p ↔
          ∃ (j : ℕ) (hj : j < xs.length), p = st.cur + j ∧ ofBits xs[j] = st.target ∧
            ∀ (j' : ℕ) (hj' : j' < j), ofBits xs[j'] ≠ st.target)) := by
  induction xs generalizing st with
  | nil =>
    refine ⟨by simp, rfl, fun p hp => Or.inl hp, fun hnone p => ?_⟩
    simp [hnone]
  | cons w xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hcur, htgt, hbound, hspec⟩ := ih (findIdxStep (st, w))
    have hstep_cur : (findIdxStep (st, w)).cur = st.cur + 1 := rfl
    refine ⟨by omega, htgt, fun p hp => ?_, fun hnone p => ?_⟩
    · rcases hbound p hp with hst' | hlt
      · cases hf : st.found with
        | some q =>
          have hsf : (findIdxStep (st, w)).found = some q := by simp [findIdxStep, hf]
          rw [hsf] at hst'
          exact Or.inl hst'
        | none =>
          have hsf : (findIdxStep (st, w)).found =
              if ofBits w = st.target then some st.cur else none := by simp [findIdxStep, hf]
          rw [hsf] at hst'
          split_ifs at hst' with heq
          · injection hst' with hpeq
            exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · by_cases hw : ofBits w = st.target
      · have hst' : (findIdxStep (st, w)).found = some st.cur := by
          simp [findIdxStep, hnone, hw]
        have hkeep : ∀ (ys : List (List Bool)) (s : FindIdxState) (q : ℕ),
            s.found = some q → (ys.foldl (fun s a => findIdxStep (s, a)) s).found = some q := by
          intro ys
          induction ys with
          | nil => exact fun _ _ h => h
          | cons _ ys ihy =>
            exact fun s q h => ihy (findIdxStep (s, _)) q (by simp [findIdxStep, h])
        rw [hkeep xs (findIdxStep (st, w)) st.cur hst']
        constructor
        · intro heq
          injection heq with hpeq
          exact ⟨0, Nat.succ_pos _, by omega, hw, fun _ hj' => absurd hj' (Nat.not_lt_zero _)⟩
        · rintro ⟨j, _, rfl, hj, hmin⟩
          cases j with
          | zero => rfl
          | succ j => exact absurd hw (hmin 0 (Nat.succ_pos j))
      · have hst' : (findIdxStep (st, w)).found = none := by
          simp [findIdxStep, hnone, hw]
        rw [hspec hst' p]
        dsimp only [findIdxStep]
        constructor
        · rintro ⟨j, hj, rfl, heq, hmin⟩
          refine ⟨j + 1, Nat.succ_lt_succ hj, by omega, heq, fun j' hj' => ?_⟩
          cases j' with
          | zero => exact hw
          | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj')
        · rintro ⟨j, hj, rfl, heq, hmin⟩
          cases j with
          | zero => exact absurd heq hw
          | succ j =>
            exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega, heq,
              fun j' hj' => hmin (j' + 1) (Nat.succ_lt_succ hj')⟩

private lemma findPosByVal_eq_some_iff {target : ℕ} {xs : List (List Bool)} {p : ℕ} :
    findPosByVal target xs = some p ↔
      ∃ hp : p < xs.length, ofBits xs[p] = target ∧
        ∀ j (hj : j < p), ofBits xs[j] ≠ target := by
  have h := (findIdx_foldl_inv xs ⟨0, target, none⟩).2.2.2 rfl p
  rw [findPosByVal, h]
  constructor
  · rintro ⟨j, hj, rfl, heq, hmin⟩
    simp only [zero_add] at heq ⊢
    exact ⟨hj, heq, hmin⟩
  · rintro ⟨hp, heq, hmin⟩
    exact ⟨p, hp, (zero_add p).symm, heq, hmin⟩

private lemma findPosByVal_eq_some_of_mem {target : ℕ} {xs : List (List Bool)}
    (h : ∃ j : Fin xs.length, ofBits xs[j.val] = target) :
    ∃ p, findPosByVal target xs = some p := by
  classical
  have hex : ∃ j, ∃ hj : j < xs.length, ofBits xs[j] = target :=
    let ⟨j, hj⟩ := h; ⟨j.val, j.isLt, hj⟩
  let p := Nat.find hex
  obtain ⟨hp, heq⟩ := Nat.find_spec hex
  refine ⟨p, findPosByVal_eq_some_iff.mpr ⟨hp, heq, fun j hj hjeq => ?_⟩⟩
  exact Nat.find_min hex hj ⟨hj.trans hp, hjeq⟩

/-- Shared scaling arithmetic for `ComputableInO.streamFold_pair_final` bounds: converts an
upper bound `L + 1 ≤ M * B` into the linear-plus-polynomial bounds `N + k * (L + 1) ^ d` and
`N + (L + 1) ^ d`. -/
private lemma streamFold_scale_bounds {N k L M B d C : ℕ} (hM : 1 ≤ M) (hC : M ^ d + 1 ≤ C)
    (hL : L + 1 ≤ M * B) :
    N + k * (L + 1) ^ d ≤ C * (N + k * B ^ d + 1) ∧
    N + (L + 1) ^ d ≤ C * (N + B ^ d + 1) := by
  have hpow : (L + 1) ^ d ≤ M ^ d * B ^ d := (Nat.pow_le_pow_left hL d).trans_eq (mul_pow M B d)
  have hMd1 : 1 ≤ M ^ d := Nat.one_le_pow _ _ hM
  have hkpow : k * (L + 1) ^ d ≤ M ^ d * (k * B ^ d) := by
    calc k * (L + 1) ^ d ≤ k * (M ^ d * B ^ d) := Nat.mul_le_mul_left k hpow
      _ = M ^ d * (k * B ^ d) := by ring
  refine ⟨?_, ?_⟩
  · have h1 : N + k * (L + 1) ^ d ≤ M ^ d * N + M ^ d * (k * B ^ d) := by nlinarith
    have h2 : M ^ d * (N + k * B ^ d + 1) ≤ C * (N + k * B ^ d + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  · have h1 : N + (L + 1) ^ d ≤ M ^ d * N + M ^ d * B ^ d := by nlinarith
    have h2 : M ^ d * (N + B ^ d + 1) ≤ C * (N + B ^ d + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith

private lemma findPosByVal_inO :
    ∃ d : ℕ, ComputableInO (fun p : ℕ × List (List Bool) => findPosByVal p.1 p.2)
      (encProd encNat (encList encBits)) (encOption encNat)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + maxWordLen p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime findIdxStep
      (encProd encFindIdxState encBits) encFindIdxState := by
    have hcur : ComputableInPolyTime (fun p : FindIdxState × List Bool => p.1.cur)
        (encProd encFindIdxState encBits) encNat := by fun_prop
    have htgt : ComputableInPolyTime (fun p : FindIdxState × List Bool => p.1.target)
        (encProd encFindIdxState encBits) encNat := by fun_prop
    have hfnd : ComputableInPolyTime (fun p : FindIdxState × List Bool => p.1.found)
        (encProd encFindIdxState encBits) (encOption encNat) := by fun_prop
    have hcur1 : ComputableInPolyTime (fun p : FindIdxState × List Bool => p.1.cur + 1)
        (encProd encFindIdxState encBits) encNat := by polytime
    have hnone_branch : ComputableInPolyTime
        (fun p : FindIdxState × List Bool =>
          if ofBits p.2 = p.1.target then some p.1.cur else none)
        (encProd encFindIdxState encBits) (encOption encNat) :=
      ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.bitsToNat.comp (by polytime)) htgt)
        ((ComputableInPolyTime.optionSome encNat).comp hcur) (ComputableInPolyTime.const none)
    have hfnd' : ComputableInPolyTime
        (fun p : FindIdxState × List Bool =>
          match p.1.found with
          | some pos => some pos
          | none => if ofBits p.2 = p.1.target then some p.1.cur else none)
        (encProd encFindIdxState encBits) (encOption encNat) :=
      (hfnd.optionElimWithInput (body := fun _ pos => some pos) hnone_branch
        ((ComputableInPolyTime.optionSome encNat).comp (by polytime))).of_enc_eq fun p => by
          cases p.1.found <;> rfl
    exact encFindIdxState_mk_polyTime hcur1 htgt hfnd'
  let lMax (q : FindIdxState × List (List Bool)) : ℕ :=
    8 * (q.1.cur.size + q.2.length.size + q.1.target.size +
      (q.1.found.getD 0).size + maxWordLen q.2 + 4)
  have hS : ∀ (q : FindIdxState × List (List Bool)) j, j ≤ q.2.length →
      (encFindIdxState (streamState q.1 findIdxStep q.2 j)).length ≤ lMax q := by
    intro q j hj
    obtain ⟨hcur, htgt, hbound, -⟩ := findIdx_foldl_inv (q.2.take j) q.1
    have hlen_tk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
    set s := streamState q.1 findIdxStep q.2 j
    change s.cur = q.1.cur + (q.2.take j).length at hcur
    change s.target = q.1.target at htgt
    change ∀ p, s.found = some p →
      (q.1.found = some p ∨ p < q.1.cur + (q.2.take j).length) at hbound
    have hcur_le : (encNat s.cur).length ≤ q.1.cur.size + q.2.length.size + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, hcur, hlen_tk]
      exact (Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
        (Nat.size_add_le _ _)
    have htgt_le : (encNat s.target).length = q.1.target.size := by
      rw [htgt, encNat_apply, Nat.size_eq_bits_len]
    have hfnd_le : (encOption encNat s.found).length ≤
        q.1.cur.size + q.2.length.size + (q.1.found.getD 0).size + 2 := by
      cases hf : s.found with
      | none => simp
      | some pos =>
        simp only [encOption_some, List.length_cons, encNat_apply, Nat.size_eq_bits_len]
        rcases hbound pos hf with hq | hlt
        · rw [hq, Option.getD_some]
          omega
        · rw [hlen_tk] at hlt
          have := (Nat.size_le_size (by omega : pos ≤ q.1.cur + q.2.length)).trans
            (Nat.size_add_le _ _)
          omega
    simp only [encFindIdxState_apply, length_encProd, lMax]
    omega
  have hA : ∀ (q : FindIdxState × List (List Bool)) j (hj : j < q.2.length),
      (encBits q.2[j]).length ≤ lMax q := fun q j hj => by
    have := length_le_maxWordLen (List.getElem_mem hj)
    simp only [encBits_apply, lMax]
    omega
  obtain ⟨d, hfold⟩ := ComputableInO.streamFold_pair_final (finish := id) hstep
    (ComputableInPolyTime.of_eq fun _ => rfl) hS hA
  let mkInit (p : ℕ × List (List Bool)) : FindIdxState × List (List Bool) :=
    (⟨0, p.1, none⟩, p.2)
  have hinit : ComputableInO mkInit (encProd encNat (encList encBits))
      (encProd encFindIdxState (encList encBits))
      (fun p => (encProd encNat (encList encBits) p).length)
      (fun p => (encProd encNat (encList encBits) p).length) :=
    ((encFindIdxState_mk_inO (ComputableInO.const 0) (ComputableInO.fst encNat (encList encBits))
        (ComputableInO.const (encMid := encOption encNat) none)).prod
      (ComputableInO.snd encNat (encList encBits))).mono 8
      (fun _ => by omega) (fun _ => by omega)
  refine ⟨d, (encFindIdxState_found_inO.comp_linear (hfold.comp hinit)).mono
    (33 ^ d + 16) (fun p => ?_) (fun p => ?_)⟩
  · have hl : lMax (mkInit p) + 1 ≤ 33 * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) := by
      simp only [lMax, mkInit, Option.getD_none, Nat.size_zero]
      omega
    exact (streamFold_scale_bounds (by decide) (by omega) hl).1
  · have hl : lMax (mkInit p) + 1 ≤ 33 * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) := by
      simp only [lMax, mkInit, Option.getD_none, Nat.size_zero]
      omega
    exact (streamFold_scale_bounds (k := 1) (by decide) (by omega) hl).2

/-! #### Schedule scans (`scanPosAt` and `scanPrevAt`) via `ComputableInO.streamFold_pair_final` -/

private abbrev MoveVec (k : ℕ) := Option (Fin k) → SignType

private def MoveVec.zero (k : ℕ) : MoveVec k := fun _ => 0

private instance (k : ℕ) : Nonempty (MoveVec k) := ⟨MoveVec.zero k⟩

private noncomputable def decodeMoveVec (k : ℕ) : List Bool → MoveVec k :=
  (decoderFinite (MoveVec k)).decode

private lemma decodeMoveVec_enc (k : ℕ) (m : MoveVec k) :
    decodeMoveVec k (encFinite (MoveVec k) m) = m :=
  (decoderFinite (MoveVec k)).decode_enc m

private structure ScanPosState (k : ℕ) where
  cur : ℕ
  target : ℕ
  pos : Option (Fin k) → ℤ
  savedPos : Option (Fin k) → ℤ
  savedMove : MoveVec k

noncomputable section

private enc_structure encScanPosState (k : ℕ) : ScanPosState k where
  cur : encNat,
  target : encNat,
  pos : (encPi (Index := Option (Fin k)) encIntBin),
  savedPos : (encPi (Index := Option (Fin k)) encIntBin),
  savedMove : (encFinite (MoveVec k))

end

private noncomputable def scanPosStep (k : ℕ) (p : ScanPosState k × List Bool) : ScanPosState k :=
  let m := decodeMoveVec k p.2
  ⟨p.1.cur + 1, p.1.target,
    fun head => p.1.pos head + (m head : ℤ),
    if p.1.cur = p.1.target then p.1.pos else p.1.savedPos,
    if p.1.cur = p.1.target then m else p.1.savedMove⟩

private noncomputable def scanPosAt (k : ℕ) (target : ℕ) (σ_frames : List (List Bool)) :
    ScanPosState k :=
  σ_frames.foldl (fun s a => scanPosStep k (s, a))
    ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩

private noncomputable def scheduleOfFrames (k : ℕ) (σ_frames : List (List Bool)) :
    Schedule k σ_frames.length :=
  fun i => decodeMoveVec k σ_frames[i.val]

private lemma scanPos_foldl_inv (k : ℕ) (σ_frames : List (List Bool)) (target : ℕ)
    (j : ℕ) (hj : j ≤ σ_frames.length) :
    let st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩
    st.cur = j ∧ st.target = target ∧
      st.pos = scheduleBlock (scheduleOfFrames k σ_frames) j ∧
      (∀ head, (st.pos head).natAbs ≤ j) ∧
      (∀ head, (st.savedPos head).natAbs ≤ j) ∧
      (∀ ht : target < j, st.savedPos = scheduleBlock (scheduleOfFrames k σ_frames) target ∧
        st.savedMove = scheduleOfFrames k σ_frames ⟨target, by omega⟩) := by
  induction j with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun _ => by simp, fun _ => by simp,
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hpos_abs, hsp_abs, hsaved⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, MoveVec.zero k⟩
    dsimp only [scanPosStep]
    refine ⟨by omega, htgt, ?_, ?_, ?_, ?_⟩
    · funext head
      rw [hpos, scheduleBlock_succ _ hj' head, scheduleOfFrames]
    · intro head
      have hm : ((decodeMoveVec k σ_frames[j] head : SignType) : ℤ).natAbs ≤ 1 := by
        cases decodeMoveVec k σ_frames[j] head <;> decide
      have h1 := Int.natAbs_add_le (st.pos head) (decodeMoveVec k σ_frames[j] head : ℤ)
      have h2 := hpos_abs head
      omega
    · intro head
      split_ifs
      · exact (hpos_abs head).trans (Nat.le_succ j)
      · exact (hsp_abs head).trans (Nat.le_succ j)
    · intro hlt
      by_cases heq : j = target
      · subst heq
        rw [hcur, htgt, ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨hpos, rfl⟩
      · rw [hcur, htgt, ite_eq_right heq, ite_eq_right heq]
        exact hsaved (by omega)

private lemma scanPos_foldl_abs_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPosState k) :
    let r := ys.foldl (fun s a => scanPosStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧
      (∀ head, (r.pos head).natAbs ≤ (s.pos head).natAbs + ys.length) ∧
      (∀ head, (r.savedPos head).natAbs ≤
        max (s.savedPos head).natAbs ((s.pos head).natAbs + ys.length)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, fun _ => by simp, fun _ => by simp⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (scanPosStep k (s, w))
    have hscur : (scanPosStep k (s, w)).cur = s.cur + 1 := rfl
    have hspos (head : Option (Fin k)) :
        (scanPosStep k (s, w)).pos head = s.pos head + (decodeMoveVec k w head : ℤ) := rfl
    have hm (head : Option (Fin k)) : ((decodeMoveVec k w head : SignType) : ℤ).natAbs ≤ 1 := by
      cases decodeMoveVec k w head <;> decide
    refine ⟨by omega, h2, fun head => ?_, fun head => ?_⟩
    · have h3' := h3 head
      rw [hspos head] at h3'
      have hadd := Int.natAbs_add_le (s.pos head) (decodeMoveVec k w head : ℤ)
      have := hm head
      omega
    · have h4' := h4 head
      rw [hspos head] at h4'
      have hsp : (scanPosStep k (s, w)).savedPos head =
          if s.cur = s.target then s.pos head else s.savedPos head := by
        dsimp only [scanPosStep]
        split_ifs <;> rfl
      rw [hsp] at h4'
      have hadd := Int.natAbs_add_le (s.pos head) (decodeMoveVec k w head : ℤ)
      have := hm head
      split_ifs at h4' <;> omega

private lemma scanPos_streamState_len_le (k : ℕ) (q : ScanPosState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPosState k (streamState q.1 (scanPosStep k) q.2 j)).length ≤
      (16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) *
        (q.2.length.size + q.1.target.size + maxWordLen q.2 +
          (encScanPosState k q.1).length + 4) := by
  obtain ⟨hcur, htgt, hpos_abs, hsp_abs⟩ := scanPos_foldl_abs_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  set s := streamState q.1 (scanPosStep k) q.2 j
  change s.cur = q.1.cur + (q.2.take j).length at hcur
  change s.target = q.1.target at htgt
  change ∀ head, (s.pos head).natAbs ≤ (q.1.pos head).natAbs + (q.2.take j).length at hpos_abs
  change ∀ head, (s.savedPos head).natAbs ≤
    max (q.1.savedPos head).natAbs ((q.1.pos head).natAbs + (q.2.take j).length) at hsp_abs
  have hinit_cur : q.1.cur.size ≤ (encScanPosState k q.1).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using encScanPosState_cur_length_le k q.1
  have hinit_pos (head : Option (Fin k)) :
      (q.1.pos head).natAbs.size ≤ (encScanPosState k q.1).length := by
    have hle := length_le_encPi encIntBin q.1.pos head
    rw [length_encIntBin] at hle
    have := encScanPosState_pos_length_le k q.1
    omega
  have hinit_sp (head : Option (Fin k)) :
      (q.1.savedPos head).natAbs.size ≤ (encScanPosState k q.1).length := by
    have hle := length_le_encPi encIntBin q.1.savedPos head
    rw [length_encIntBin] at hle
    have := encScanPosState_savedPos_length_le k q.1
    omega
  have hs_cur : (encNat s.cur).length ≤ (encScanPosState k q.1).length + q.2.length.size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, hcur, htk]
    exact ((Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
      (Nat.size_add_le _ _)).trans (by omega)
  have hs_tgt : (encNat s.target).length = q.1.target.size := by
    rw [htgt, encNat_apply, Nat.size_eq_bits_len]
  have hs_pos : (encPi encIntBin s.pos).length ≤
      (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) := by
    have h := length_encPi_le encIntBin s.pos
      (bound := (encScanPosState k q.1).length + q.2.length.size + 2) fun head => by
        rw [length_encIntBin]
        have ha : (s.pos head).natAbs ≤ (q.1.pos head).natAbs + q.2.length :=
          (hpos_abs head).trans (by omega)
        have := (Nat.size_le_size ha).trans (Nat.size_add_le _ _)
        have := hinit_pos head
        omega
    simpa only [Fintype.card_option, Fintype.card_fin] using h
  have hs_sp : (encPi encIntBin s.savedPos).length ≤
      (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) := by
    have h := length_encPi_le encIntBin s.savedPos
      (bound := (encScanPosState k q.1).length + q.2.length.size + 2) fun head => by
        rw [length_encIntBin]
        have ha : (s.savedPos head).natAbs ≤
            max (q.1.savedPos head).natAbs ((q.1.pos head).natAbs + q.2.length) :=
          (hsp_abs head).trans (max_le_max le_rfl (by omega))
        have h1 := Nat.size_le_size ha
        have h2 := Nat.size_add_le (q.1.pos head).natAbs q.2.length
        have h3 := hinit_pos head
        have h4 := hinit_sp head
        rcases le_total (q.1.savedPos head).natAbs ((q.1.pos head).natAbs + q.2.length) with h | h
        · rw [max_eq_right h] at h1
          omega
        · rw [max_eq_left h] at h1
          omega
    simpa only [Fintype.card_option, Fintype.card_fin] using h
  have hs_sm : (encFinite (MoveVec k) s.savedMove).length < Nat.card (MoveVec k) :=
    length_encFinite_lt _
  set A := q.2.length.size + q.1.target.size + maxWordLen q.2 + (encScanPosState k q.1).length + 4
  have hmul_k : (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) ≤
      3 * ((k + 1) * A) := by
    have h1 : 2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1 ≤ 3 * A := by
      dsimp only [A]
      omega
    calc _ ≤ (k + 1) * (3 * A) := Nat.mul_le_mul_left (k + 1) h1
      _ = 3 * ((k + 1) * A) := by ring
  have hcard : Nat.card (MoveVec k) ≤ 2 * Nat.card (MoveVec k) * A :=
    (by omega : Nat.card (MoveVec k) ≤ 2 * Nat.card (MoveVec k)).trans
      (Nat.le_mul_of_pos_right _ (by dsimp only [A]; omega))
  simp only [encScanPosState_apply, encScanPosStateFields, length_encProd]
  have hA_exp : (16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) * A =
      16 * ((k + 1) * A) + 2 * Nat.card (MoveVec k) * A + 16 * A := by ring
  rw [hA_exp]
  omega

private lemma encBits_getElem_le_streamMax {S : Type} (eS : S ↪ List Bool) (tgt : S → ℕ)
    {C : ℕ} (hC : 1 ≤ C) (q : S × List (List Bool)) {j : ℕ} (hj : j < q.2.length) :
    (encBits q.2[j]).length ≤
      C * (q.2.length.size + tgt q.1 + maxWordLen q.2 + (eS q.1).length + 4) := by
  have h1 := length_le_maxWordLen (List.getElem_mem hj)
  simp only [encBits_apply]
  nlinarith

private lemma scanPosAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInO (fun p : ℕ × List (List Bool) => scanPosAt k p.1 p.2)
      (encProd encNat (encList encBits)) (encScanPosState k)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + maxWordLen p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime (scanPosStep k)
      (encProd (encScanPosState k) encBits) (encScanPosState k) := by
    have hfst := ComputableInPolyTime.fst (encScanPosState k) encBits
    have hcur := encScanPosState_cur_polyTime k hfst
    have htgt := encScanPosState_target_polyTime k hfst
    have hpos := encScanPosState_pos_polyTime k hfst
    have hsp := encScanPosState_savedPos_polyTime k hfst
    have hsm := encScanPosState_savedMove_polyTime k hfst
    have hm : ComputableInPolyTime (fun p : ScanPosState k × List Bool => decodeMoveVec k p.2)
        (encProd (encScanPosState k) encBits) (encFinite (MoveVec k)) :=
      (decoderFinite (MoveVec k)).computableInPolyTime.comp (by polytime)
    have hpos' : ComputableInPolyTime
        (fun p : ScanPosState k × List Bool =>
          fun head => p.1.pos head + (decodeMoveVec k p.2 head : ℤ))
        (encProd (encScanPosState k) encBits) (encPi encIntBin) :=
      ComputableInPolyTime.pi fun head =>
        ComputableInPolyTime.intBin_add'
          ((ComputableInPolyTime.pi_apply encIntBin head).comp hpos)
          ((ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
            (encOut := encIntBin) fun m : MoveVec k => (m head : ℤ)).comp hm)
    have heq := ComputableInPolyTime.decide_eq' hcur htgt
    exact encScanPosState_mk_polyTime k (by polytime) htgt hpos'
      (ComputableInPolyTime.ite_decide heq hpos hsp) (ComputableInPolyTime.ite_decide heq hm hsm)
  let Ck := 16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16
  let lMax (q : ScanPosState k × List (List Bool)) : ℕ :=
    Ck * (q.2.length.size + q.1.target.size + maxWordLen q.2 + (encScanPosState k q.1).length + 4)
  obtain ⟨d, hfold⟩ := ComputableInO.streamFold_pair_final (finish := id) hstep
    (ComputableInPolyTime.of_eq fun _ => rfl) (fun q j hj => scanPos_streamState_len_le k q hj)
    (fun q _ hj => encBits_getElem_le_streamMax (encScanPosState k) (·.target.size) (C := Ck)
      (by dsimp only [Ck]; omega) q hj)
  let mkInit (p : ℕ × List (List Bool)) : ScanPosState k × List (List Bool) :=
    (⟨0, p.1, fun _ => 0, fun _ => 0, MoveVec.zero k⟩, p.2)
  have hinit : ComputableInO mkInit (encProd encNat (encList encBits))
      (encProd (encScanPosState k) (encList encBits))
      (fun p => (encProd encNat (encList encBits) p).length)
      (fun p => (encProd encNat (encList encBits) p).length) :=
    ((encScanPosState_mk_inO k (ComputableInO.const 0)
        (ComputableInO.fst encNat (encList encBits))
        (ComputableInO.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInO.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInO.const (encMid := encFinite (MoveVec k)) (MoveVec.zero k))).prod
      (ComputableInO.snd encNat (encList encBits))).mono 16
      (fun _ => by omega) (fun _ => by omega)
  let cInitLen : ℕ := 2 * (encPi encIntBin (fun _ : Option (Fin k) => (0 : ℤ))).length +
    2 * (encPi encIntBin (fun _ : Option (Fin k) => (0 : ℤ))).length +
    (encFinite (MoveVec k) (MoveVec.zero k)).length + 16
  let M : ℕ := Ck * (cInitLen + 16) + 16
  have hl_bound (p : ℕ × List (List Bool)) :
      lMax (mkInit p) + 1 ≤ M * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) := by
    have hst_len : (encScanPosState k (mkInit p).1).length ≤ 4 * p.1.size + cInitLen := by
      simp only [mkInit, cInitLen, encScanPosState_apply, encScanPosStateFields, length_encProd,
        encNat_apply, Nat.zero_bits, List.length_nil, Nat.size_eq_bits_len]
      omega
    have harg : p.2.length.size + p.1.size + maxWordLen p.2 +
        (encScanPosState k (mkInit p).1).length + 4 ≤
        (cInitLen + 8) * (p.2.length.size + p.1.size + maxWordLen p.2 + 1) := by nlinarith
    have hmul := Nat.mul_le_mul_left Ck harg
    dsimp only [lMax, mkInit, M] at hmul ⊢
    nlinarith
  refine ⟨d, (hfold.comp hinit).mono (M ^ d + 32) (fun p => ?_) (fun p => ?_)⟩
  · exact (streamFold_scale_bounds (by dsimp only [M]; omega) (by omega) (hl_bound p)).1
  · exact (streamFold_scale_bounds (k := 1) (by dsimp only [M]; omega) (by omega) (hl_bound p)).2

/-! #### Work-tape provider scan (`scanPrevAt`) via `ComputableInO.streamFold_pair_final` -/

private structure ScanPrevState (k : ℕ) where
  cur : ℕ
  target : ℕ
  targetPos : Fin k → ℤ
  pos : Fin k → ℤ
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)

private noncomputable def encPrevEntry : Option (ℕ × Fin 3) ↪ List Bool :=
  encOption (encProd encNat (encFinite (Fin 3)))

noncomputable section

private enc_structure encScanPrevState (k : ℕ) : ScanPrevState k where
  cur : encNat,
  target : encNat,
  targetPos : (encPi (Index := Fin k) encIntBin),
  pos : (encPi (Index := Fin k) encIntBin),
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry)

end

private def portOfDiff (z : ℤ) : Fin 3 :=
  if z = -1 then 0 else if z = 0 then 1 else 2

private lemma portOfDiff_eq_portOf {k q : ℕ} (σ : Schedule k q) (i u : Fin q) (h : Fin k)
    (d : Fin 3) (hin : InWindow σ h (portBlock σ u h d) i) :
    portOfDiff (portBlock σ u h d - scheduleBlock σ i (some h)) =
      portOf σ i h (portBlock σ u h d) := by
  simp only [InWindow, abs_le] at hin
  simp only [portOfDiff, portOf]
  split_ifs with h1 h2
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only; omega
  · apply Fin.ext; dsimp only; omega

private noncomputable def scanPrevStep (k : ℕ) (p : ScanPrevState k × List Bool) :
    ScanPrevState k :=
  let m := decodeMoveVec k p.2
  ⟨p.1.cur + 1, p.1.target, p.1.targetPos,
    fun h => p.1.pos h + (m (some h) : ℤ),
    fun hd =>
      let blk := p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1
      let diff := blk - p.1.pos hd.1
      if p.1.cur < p.1.target ∧ -1 ≤ diff ∧ diff ≤ 1 then
        some (p.1.cur, portOfDiff diff)
      else p.1.prev hd⟩

private noncomputable def scanPrevAt (k : ℕ) (target : ℕ) (targetPos : Fin k → ℤ)
    (σ_frames : List (List Bool)) : Fin k × Fin 3 → Option (ℕ × Fin 3) :=
  (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
    ⟨0, target, targetPos, fun _ => 0, fun _ => none⟩).prev

private lemma scanPrev_foldl_spec (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (j : ℕ) (hj : j ≤ σ_frames.length) :
    let σ := scheduleOfFrames k σ_frames
    let st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    st.cur = j ∧ st.target = u.val ∧
      st.pos = (fun h => scheduleBlock σ j (some h)) ∧
      ∀ h d,
        (st.prev (h, d) = none ↔
          ∀ i : Fin σ_frames.length, i.val < min j u.val → ¬ InWindow σ h (portBlock σ u h d) i) ∧
        (∀ i' d', st.prev (h, d) = some (i', d') ↔
          ∃ hi' : i' < σ_frames.length, i' < min j u.val ∧
            portBlock σ ⟨i', hi'⟩ h d' = portBlock σ u h d ∧
            ∀ m : Fin σ_frames.length, i' < m.val → m.val < min j u.val →
              ¬ InWindow σ h (portBlock σ u h d) m) := by
  intro σ
  induction j with
  | zero =>
    refine ⟨rfl, rfl, rfl, fun h d => ⟨?_, fun i' d' => ?_⟩⟩
    · simp
    · simp
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hprev⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    have htpos : st.targetPos = fun h => scheduleBlock σ u.val (some h) := by
      have hkeepP : ∀ (ys : List (List Bool)) (s : ScanPrevState k),
          (ys.foldl (fun s a => scanPrevStep k (s, a)) s).targetPos = s.targetPos := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons _ _ ihy => intro s; exact ihy _
      exact hkeepP (σ_frames.take j) _
    dsimp only [scanPrevStep]
    refine ⟨by omega, htgt, ?_, fun h d => ?_⟩
    · funext h
      rw [hpos, scheduleBlock_succ _ hj' (some h)]
      rfl
    · have hblk : st.targetPos h + (d.val : ℤ) - 1 = portBlock σ u h d := by
        rw [htpos]; rfl
      have hdiff : st.targetPos h + (d.val : ℤ) - 1 - st.pos h =
          portBlock σ u h d - scheduleBlock σ j (some h) := by
        rw [hblk, hpos]
      have hin_iff : (-1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
          portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1) ↔
          InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩ := by
        simp only [InWindow, abs_le]; omega
      rw [hcur, htgt, hdiff]
      by_cases hju : j < u.val
      · have hmin_succ : min (j + 1) u.val = j + 1 := by omega
        have hmin_j : min j u.val = j := by omega
        by_cases hin : InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩
        · have hcond : j < u.val ∧
              -1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
              portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1 :=
            ⟨hju, hin_iff.mpr hin⟩
          rw [ite_eq_left hcond]
          refine ⟨?_, fun i' d' => ?_⟩
          · rw [hmin_succ]
            constructor
            · intro h; cases h
            · intro hall; exact absurd hin (hall ⟨j, hj'⟩ (Nat.lt_succ_self j))
          · rw [Option.some.injEq, Prod.mk.injEq, hmin_succ]
            constructor
            · rintro ⟨rfl, rfl⟩
              refine ⟨hj', Nat.lt_succ_self j, ?_, fun m hm1 hm2 => by omega⟩
              rw [portOfDiff_eq_portOf σ ⟨j, hj'⟩ u h d hin, portBlock_portOf hin]
            · rintro ⟨hi', hi'lt, hpb, hbet⟩
              have hi_eq : i' = j := by
                by_contra hne
                exact hbet ⟨j, hj'⟩ (by dsimp only; omega) (Nat.lt_succ_self j) hin
              subst hi_eq
              refine ⟨rfl, ?_⟩
              rw [portOfDiff_eq_portOf σ ⟨i', hj'⟩ u h d hin]
              have hport := congrArg (portOf σ ⟨i', hj'⟩ h) hpb
              have hpo : portOf σ ⟨i', hi'⟩ h (portBlock σ ⟨i', hi'⟩ h d') = d' :=
                Fin.ext (by have := d'.isLt; simp only [portOf, portBlock]; omega)
              rw [hpo] at hport
              exact hport.symm
        · have hcond : ¬ (j < u.val ∧
              -1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
              portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1) :=
            fun hc => hin (hin_iff.mp hc.2)
          rw [ite_eq_right hcond, hmin_succ]
          obtain ⟨hnone, hsome⟩ := hprev h d
          rw [hmin_j] at hnone hsome
          refine ⟨hnone.trans ⟨fun hall i hi => ?_, fun hall i hi => hall i (by omega)⟩,
            fun i' d' => (hsome i' d').trans ⟨fun ⟨hi', hi'lt, hpb, hbet⟩ =>
              ⟨hi', by omega, hpb, fun m hm1 hm2 => ?_⟩, fun ⟨hi', hi'lt, hpb, hbet⟩ => ?_⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hall i hlt
            · exact (Fin.ext heq : i = ⟨j, hj'⟩) ▸ hin
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | heq
            · exact hbet m hm1 hlt
            · exact (Fin.ext heq : m = ⟨j, hj'⟩) ▸ hin
          · have hlt : i' < j := by
              by_contra hge
              have heq : i' = j := by omega
              subst heq
              exact hin (hpb ▸ inWindow_portBlock σ ⟨i', hj'⟩ h d')
            exact ⟨hi', hlt, hpb, fun m hm1 hm2 => hbet m hm1 (by omega)⟩
      · have hcond : ¬ (j < u.val ∧
            -1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
            portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1) := fun hc => hju hc.1
        rw [ite_eq_right hcond, show min (j + 1) u.val = min j u.val by omega]
        exact hprev h d

private lemma scanPrevAt_eq_prevSlot (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (h : Fin k) (d : Fin 3) :
    let σ := scheduleOfFrames k σ_frames
    scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σ_frames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σ
  obtain ⟨-, -, -, hprev⟩ := scanPrev_foldl_spec k σ_frames u σ_frames.length le_rfl
  obtain ⟨hnone, hsome⟩ := hprev h d
  have hmin : min σ_frames.length u.val = u.val := Nat.min_eq_right u.isLt.le
  rw [hmin] at hnone hsome
  have htake : σ_frames.take σ_frames.length = σ_frames := List.take_length
  rw [htake] at hnone hsome
  unfold scanPrevAt
  cases hres : (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h' => scheduleBlock σ u.val (some h'), fun _ => 0, fun _ => none⟩).prev (h,
          d) with
  | none =>
    symm
    rw [Option.map_eq_none_iff, prevSlot_eq_none_iff]
    exact fun i hi => hnone.mp hres i hi
  | some p =>
    obtain ⟨i', d'⟩ := p
    obtain ⟨hi', hi'lt, hpb, hbet⟩ := (hsome i' d').mp hres
    have hp : prevSlot σ u h d = some (⟨i', hi'⟩, d') :=
      prevSlot_eq_some_iff.mpr ⟨Fin.lt_def.mpr hi'lt, hpb, fun m hm1 hm2 => hbet m hm1 hm2⟩
    rw [hp, Option.map_some]

private lemma scanPrev_foldl_len_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPrevState k) :
    let r := ys.foldl (fun s a => scanPrevStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧ r.targetPos = s.targetPos ∧
      (∀ h, (r.pos h).natAbs ≤ (s.pos h).natAbs + ys.length) ∧
      (∀ hd, (encPrevEntry (r.prev hd)).length ≤
        max (encPrevEntry (s.prev hd)).length (2 * (s.cur + ys.length).size + 8)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, rfl, fun _ => by simp, fun _ => le_max_left _ _⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (scanPrevStep k (s, w))
    have hscur : (scanPrevStep k (s, w)).cur = s.cur + 1 := rfl
    have hspos (h : Fin k) :
        (scanPrevStep k (s, w)).pos h = s.pos h + (decodeMoveVec k w (some h) : ℤ) := rfl
    have hm (h : Fin k) : ((decodeMoveVec k w (some h) : SignType) : ℤ).natAbs ≤ 1 := by
      cases decodeMoveVec k w (some h) <;> decide
    refine ⟨by omega, h2, h3, fun h => ?_, fun hd => ?_⟩
    · have h4' := h4 h
      rw [hspos h] at h4'
      have hadd := Int.natAbs_add_le (s.pos h) (decodeMoveVec k w (some h) : ℤ)
      have := hm h
      omega
    · have h5' := h5 hd
      have hsprev : (scanPrevStep k (s, w)).prev hd =
          if s.cur < s.target ∧
              -1 ≤ s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1 ∧
              s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1 ≤ 1 then
            some (s.cur, portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))
          else s.prev hd := rfl
      rw [hscur, hsprev, show s.cur + 1 + ys.length = s.cur + (ys.length + 1) by omega] at h5'
      split_ifs at h5'
      · have hfin : (encFinite (Fin 3)
            (portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))).length < 3 := by
          have := length_encFinite_lt
            (portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))
          have hc : Nat.card (Fin 3) = 3 := by simp
          omega
        have hnew : (encPrevEntry (some (s.cur,
            portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1)))).length ≤
            2 * (s.cur + (ys.length + 1)).size + 8 := by
          simp only [encPrevEntry, encOption_some, List.length_cons, length_encProd,
            encNat_apply, Nat.size_eq_bits_len]
          have := Nat.size_le_size (by omega : s.cur ≤ s.cur + (ys.length + 1))
          omega
        exact h5'.trans (max_le (hnew.trans (le_max_right _ _)) (le_max_right _ _))
      · exact h5'

private lemma scanPrev_streamState_len_le (k : ℕ) (q : ScanPrevState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPrevState k (streamState q.1 (scanPrevStep k) q.2 j)).length ≤
      (64 * (k + 1) + 32) *
        (q.2.length.size + q.1.target.size + maxWordLen q.2 +
          (encScanPrevState k q.1).length + 4) := by
  obtain ⟨hcur, htgt, htp, hpos_abs, hprev_len⟩ := scanPrev_foldl_len_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  set s := streamState q.1 (scanPrevStep k) q.2 j
  change s.cur = q.1.cur + (q.2.take j).length at hcur
  change s.target = q.1.target at htgt
  change s.targetPos = q.1.targetPos at htp
  change ∀ h, (s.pos h).natAbs ≤ (q.1.pos h).natAbs + (q.2.take j).length at hpos_abs
  change ∀ hd, (encPrevEntry (s.prev hd)).length ≤
    max (encPrevEntry (q.1.prev hd)).length
      (2 * (q.1.cur + (q.2.take j).length).size + 8) at hprev_len
  have hinit_cur : q.1.cur.size ≤ (encScanPrevState k q.1).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using encScanPrevState_cur_length_le k q.1
  have hinit_tp : (encPi encIntBin q.1.targetPos).length ≤ (encScanPrevState k q.1).length :=
    encScanPrevState_targetPos_length_le k q.1
  have hinit_pos (h : Fin k) : (q.1.pos h).natAbs.size ≤ (encScanPrevState k q.1).length := by
    have hle := length_le_encPi encIntBin q.1.pos h
    rw [length_encIntBin] at hle
    have := encScanPrevState_pos_length_le k q.1
    omega
  have hinit_prev (hd : Fin k × Fin 3) :
      (encPrevEntry (q.1.prev hd)).length ≤ (encScanPrevState k q.1).length :=
    (length_le_encPi encPrevEntry q.1.prev hd).trans (encScanPrevState_prev_length_le k q.1)
  have hcur_sz : (q.1.cur + j).size ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 :=
    ((Nat.size_le_size (by omega : q.1.cur + j ≤ q.1.cur + q.2.length)).trans
      (Nat.size_add_le _ _)).trans (by omega)
  have hs_cur : (encNat s.cur).length ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, hcur, htk]
    exact hcur_sz
  have hs_tgt : (encNat s.target).length = q.1.target.size := by
    rw [htgt, encNat_apply, Nat.size_eq_bits_len]
  have hs_pos : (encPi encIntBin s.pos).length ≤
      k * (2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1) := by
    have h := length_encPi_le encIntBin s.pos
      (bound := (encScanPrevState k q.1).length + q.2.length.size + 2) fun h => by
        rw [length_encIntBin]
        have ha : (s.pos h).natAbs ≤ (q.1.pos h).natAbs + q.2.length :=
          (hpos_abs h).trans (by omega)
        have := (Nat.size_le_size ha).trans (Nat.size_add_le _ _)
        have := hinit_pos h
        omega
    simpa only [Fintype.card_fin] using h
  have hs_prev : (encPi encPrevEntry s.prev).length ≤
      (3 * k) * (2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1) := by
    have h := length_encPi_le encPrevEntry s.prev
      (bound := 2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) fun hd => by
        have ha := hprev_len hd
        rw [htk] at ha
        have := hinit_prev hd
        omega
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] using h
  set A := q.2.length.size + q.1.target.size + maxWordLen q.2 + (encScanPrevState k q.1).length + 4
  have hmul_k1 : k * (2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1) ≤
      3 * ((k + 1) * A) := by
    calc _ ≤ (k + 1) * (3 * A) := Nat.mul_le_mul (Nat.le_succ k) (by dsimp only [A]; omega)
      _ = 3 * ((k + 1) * A) := by ring
  have hmul_k2 :
      (3 * k) * (2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1) ≤
      24 * ((k + 1) * A) := by
    calc _ ≤ (3 * (k + 1)) * (8 * A) := Nat.mul_le_mul (by omega) (by dsimp only [A]; omega)
      _ = 24 * ((k + 1) * A) := by ring
  simp only [encScanPrevState_apply, encScanPrevStateFields, length_encProd, htp]
  have hA_exp : (64 * (k + 1) + 32) * A = 64 * ((k + 1) * A) + 32 * A := by ring
  rw [hA_exp]
  omega

private lemma scanPrevStep_polyTime (k : ℕ) :
    ComputableInPolyTime (scanPrevStep k)
      (encProd (encScanPrevState k) encBits) (encScanPrevState k) := by
  have hfst := ComputableInPolyTime.fst (encScanPrevState k) encBits
  have hcur := encScanPrevState_cur_polyTime k hfst
  have htgt := encScanPrevState_target_polyTime k hfst
  have htp := encScanPrevState_targetPos_polyTime k hfst
  have hpos := encScanPrevState_pos_polyTime k hfst
  have hprev := encScanPrevState_prev_polyTime k hfst
  have hm : ComputableInPolyTime (fun p : ScanPrevState k × List Bool => decodeMoveVec k p.2)
      (encProd (encScanPrevState k) encBits) (encFinite (MoveVec k)) :=
    (decoderFinite (MoveVec k)).computableInPolyTime.comp (by polytime)
  have hpos' : ComputableInPolyTime
      (fun p : ScanPrevState k × List Bool =>
        fun h : Fin k => p.1.pos h + (decodeMoveVec k p.2 (some h) : ℤ))
      (encProd (encScanPrevState k) encBits) (encPi encIntBin) :=
    ComputableInPolyTime.pi fun h =>
      ComputableInPolyTime.intBin_add'
        ((ComputableInPolyTime.pi_apply encIntBin h).comp hpos)
        ((ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
          (encOut := encIntBin) fun m : MoveVec k => (m (some h) : ℤ)).comp hm)
  have hlt := ComputableInPolyTime.binary_lt' hcur htgt
  refine encScanPrevState_mk_polyTime k (by polytime) htgt htp hpos'
    (ComputableInPolyTime.pi fun hd => ?_)
  have hdiff : ComputableInPolyTime
      (fun p : ScanPrevState k × List Bool =>
        p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1)
      (encProd (encScanPrevState k) encBits) encIntBin :=
    ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_add'
          ((ComputableInPolyTime.pi_apply encIntBin hd.1).comp htp)
          (ComputableInPolyTime.const (hd.2.val : ℤ)))
        (ComputableInPolyTime.const 1))
      ((ComputableInPolyTime.pi_apply encIntBin hd.1).comp hpos)
  have hcond : ComputableInPolyTime
      (fun p : ScanPrevState k × List Bool =>
        decide (p.1.cur < p.1.target ∧
          -1 ≤ p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1 ∧
          p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1 ≤ 1))
      (encProd (encScanPrevState k) encBits) encBool :=
    (ComputableInPolyTime.bool_and' hlt
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.intBin_le' (ComputableInPolyTime.const (-1 : ℤ)) hdiff)
        (ComputableInPolyTime.intBin_le' hdiff (ComputableInPolyTime.const (1 : ℤ))))).of_enc_eq
      fun p => by
        simp only [encBool_apply, List.cons.injEq, and_true]
        by_cases h1 : p.1.cur < p.1.target <;>
          by_cases h2 : -1 ≤ p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1 <;>
          by_cases h3 : p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1 ≤ 1 <;>
          simp [h1, h2, h3]
  have hport : ComputableInPolyTime
      (fun p : ScanPrevState k × List Bool =>
        portOfDiff (p.1.targetPos hd.1 + (hd.2.val : ℤ) - 1 - p.1.pos hd.1))
      (encProd (encScanPrevState k) encBits) (encFinite (Fin 3)) :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hdiff (ComputableInPolyTime.const (-1 : ℤ)))
      (ComputableInPolyTime.const (0 : Fin 3))
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hdiff (ComputableInPolyTime.const (0 : ℤ)))
        (ComputableInPolyTime.const (1 : Fin 3))
        (ComputableInPolyTime.const (2 : Fin 3)))
  exact ComputableInPolyTime.ite_decide hcond
    ((ComputableInPolyTime.optionSome (encProd encNat (encFinite (Fin 3)))).comp (hcur.prod hport))
    ((ComputableInPolyTime.pi_apply encPrevEntry hd).comp hprev)

private lemma scanPrevAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInO
      (fun p : (ℕ × (Fin k → ℤ)) × List (List Bool) => scanPrevAt k p.1.1 p.1.2 p.2)
      (encProd (encProd encNat (encPi encIntBin)) (encList encBits))
      (encPi encPrevEntry)
      (fun p => (encProd (encProd encNat (encPi encIntBin)) (encList encBits) p).length +
        (p.2.length + 1) *
          (p.2.length.size + p.1.1.size + (encPi encIntBin p.1.2).length +
            maxWordLen p.2 + 1) ^ d)
      (fun p => (encProd (encProd encNat (encPi encIntBin)) (encList encBits) p).length +
        (p.2.length.size + p.1.1.size + (encPi encIntBin p.1.2).length +
          maxWordLen p.2 + 1) ^ d) := by
  let Ck := 64 * (k + 1) + 32
  let lMax (q : ScanPrevState k × List (List Bool)) : ℕ :=
    Ck * (q.2.length.size + q.1.target.size + maxWordLen q.2 + (encScanPrevState k q.1).length + 4)
  obtain ⟨d, hfold⟩ := ComputableInO.streamFold_pair_final (finish := id) (scanPrevStep_polyTime k)
    (ComputableInPolyTime.of_eq fun _ => rfl) (fun q j hj => scanPrev_streamState_len_le k q hj)
    (fun q _ hj => encBits_getElem_le_streamMax (encScanPrevState k) (·.target.size) (C := Ck)
      (by dsimp only [Ck]; omega) q hj)
  let mkInit (p : (ℕ × (Fin k → ℤ)) × List (List Bool)) :
      ScanPrevState k × List (List Bool) :=
    (⟨0, p.1.1, p.1.2, fun _ => 0, fun _ => none⟩, p.2)
  have hinit : ComputableInO mkInit
      (encProd (encProd encNat (encPi encIntBin)) (encList encBits))
      (encProd (encScanPrevState k) (encList encBits))
      (fun p => (encProd (encProd encNat (encPi encIntBin)) (encList encBits) p).length)
      (fun p => (encProd (encProd encNat (encPi encIntBin)) (encList encBits) p).length) := by
    have h1 := ComputableInO.fst (encProd encNat (encPi (Index := Fin k) encIntBin))
      (encList encBits)
    have h2 := ComputableInO.snd (encProd encNat (encPi (Index := Fin k) encIntBin))
      (encList encBits)
    exact ((encScanPrevState_mk_inO k (ComputableInO.const 0) h1.fst' h1.snd'
        (ComputableInO.const (encMid := encPi encIntBin) (fun _ => 0))
        (ComputableInO.const (encMid := encPi encPrevEntry) (fun _ => none))).prod h2).mono 16
      (fun _ => by omega) (fun _ => by omega)
  let cInitLen : ℕ := 2 * (encPi encIntBin (fun _ : Fin k => (0 : ℤ))).length +
    (encPi encPrevEntry (fun _ : Fin k × Fin 3 => none)).length + 16
  let M : ℕ := Ck * (cInitLen + 16) + 16
  have hl_bound (p : (ℕ × (Fin k → ℤ)) × List (List Bool)) :
      lMax (mkInit p) + 1 ≤
        M * (p.2.length.size + p.1.1.size + (encPi encIntBin p.1.2).length +
          maxWordLen p.2 + 1) := by
    have hst_len : (encScanPrevState k (mkInit p).1).length ≤
        4 * p.1.1.size + 4 * (encPi encIntBin p.1.2).length + cInitLen := by
      simp only [mkInit, cInitLen, encScanPrevState_apply, encScanPrevStateFields, length_encProd,
        encNat_apply, Nat.zero_bits, List.length_nil, Nat.size_eq_bits_len]
      omega
    have harg : p.2.length.size + p.1.1.size + maxWordLen p.2 +
        (encScanPrevState k (mkInit p).1).length + 4 ≤
        (cInitLen + 8) * (p.2.length.size + p.1.1.size + (encPi encIntBin p.1.2).length +
          maxWordLen p.2 + 1) := by nlinarith
    have hmul := Nat.mul_le_mul_left Ck harg
    dsimp only [lMax, mkInit, M] at hmul ⊢
    nlinarith
  refine ⟨d, ((encScanPrevState_prev_inO k).comp_linear (hfold.comp hinit)).mono
    (M ^ d + 32) (fun p => ?_) (fun p => ?_)⟩
  · exact (streamFold_scale_bounds (by dsimp only [M]; omega) (by omega) (hl_bound p)).1
  · exact (streamFold_scale_bounds (k := 1) (by dsimp only [M]; omega) (by omega) (hl_bound p)).2

/-! #### Linear-time table lookup (`lookupRaw`) in `(J_idx, J_views)` or `(A_idx, A_views)` -/

/-- Fetch `views[pos]` (`headD []` of `views.drop pos`) when `pos < idx.length`. -/
private def fetchAt (views : List (List Bool)) (pos : ℕ) : List Bool :=
  (views.drop pos).headD []

private lemma fetchAt_inO :
    ComputableInO (fun p : List (List Bool) × ℕ => fetchAt p.1 p.2)
      (encProd (encList encBits) encNat) encBits
      (fun p => (encProd (encList encBits) encNat p).length + p.2)
      (fun p => (encProd (encList encBits) encNat p).length + p.2) := by
  have hv := ComputableInO.fst (encList encBits) encNat
  have hp := ComputableInO.natToUnary.comp (ComputableInO.snd (encList encBits) encNat)
  have hdrop := ComputableInO.drop' hv hp
  refine ((ComputableInO.headD' (enc := encBits) []).comp_linear hdrop).mono 8
    (fun p => ?_) (fun p => ?_)
  all_goals
    have h1 : (encList encBits p.1).length ≤ (encProd (encList encBits) encNat p).length := by
      simp only [length_encProd]; omega
    simp only [length_encProd, encUnary_apply, List.length_replicate, Function.comp_apply]
    omega

/-- Look up `target` in `(idx, views)`, returning `some (views[pos])` if
`findPosByVal target idx = some pos`. -/
private def lookupInTable (target : ℕ) (idx views : List (List Bool)) : Option (List Bool) :=
  (findPosByVal target idx).map (fetchAt views)

private lemma lookupInTable_inO :
    ∃ d : ℕ, ComputableInO
      (fun p : ℕ × List (List Bool) × List (List Bool) => lookupInTable p.1 p.2.1 p.2.2)
      (encProd encNat (encProd (encList encBits) (encList encBits))) (encOption encBits)
      (fun p => (encProd encNat (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length + 1) * (p.2.1.length.size + p.1.size + maxWordLen p.2.1 + 1) ^ d)
      (fun p => (encProd encNat (encProd (encList encBits) (encList encBits)) p).length +
        (p.2.1.length.size + p.1.size + maxWordLen p.2.1 + 1) ^ d) := by
  obtain ⟨d, hfind⟩ := findPosByVal_inO
  let eP := encProd encNat (encProd (encList encBits) (encList encBits))
  have ht := ComputableInO.fst encNat (encProd (encList encBits) (encList encBits))
  have hr := ComputableInO.snd encNat (encProd (encList encBits) (encList encBits))
  have hidx := hr.fst'
  have hvw := hr.snd'
  have hq : ComputableInO
      (fun p : ℕ × List (List Bool) × List (List Bool) => (p.1, p.2.1))
      eP (encProd encNat (encList encBits))
      (fun p => (eP p).length) (fun p => (eP p).length) :=
    (ht.prod hidx).mono 2 (fun p => by dsimp only [eP]; omega) (fun p => by dsimp only [eP]; omega)
  have hf := hfind.comp hq
  have hbody : ComputableInO
      (fun q : (ℕ × List (List Bool) × List (List Bool)) × ℕ => some (fetchAt q.1.2.2 q.2))
      (encProd eP encNat) (encOption encBits)
      (fun q => (encProd eP encNat q).length + q.2)
      (fun q => (encProd eP encNat q).length + q.2) := by
    have hq1 := ComputableInO.fst eP encNat
    have hq2 := ComputableInO.snd eP encNat
    have hpair : ComputableInO
        (fun q : (ℕ × List (List Bool) × List (List Bool)) × ℕ => (q.1.2.2, q.2))
        (encProd eP encNat) (encProd (encList encBits) encNat)
        (fun q => (encProd eP encNat q).length) (fun q => (encProd eP encNat q).length) :=
      ((hvw.comp_linear hq1).prod hq2).mono 2 (fun _ => by omega) (fun _ => by omega)
    exact (ComputableInO.some'.comp_linear (fetchAt_inO.comp hpair)).mono 4
      (fun q => by
        have hle : (encProd (encList encBits) encNat (q.1.2.2, q.2)).length ≤
            (encProd eP encNat q).length := by
          simp only [eP, length_encProd]; omega
        omega)
      (fun q => by
        have hle : (encProd (encList encBits) encNat (q.1.2.2, q.2)).length ≤
            (encProd eP encNat q).length := by
          simp only [eP, length_encProd]; omega
        omega)
  have helim := ComputableInO.optionElimWithInput
    (body := fun p pos => some (fetchAt p.2.2 pos)) hf
    (ComputableInO.const (encIn := eP) (encMid := encOption encBits) none) hbody
  refine ⟨d, (helim.of_enc_eq (g := fun p => lookupInTable p.1 p.2.1 p.2.2) fun p => by
    cases h : findPosByVal p.1 p.2.1 <;> simp [lookupInTable, h]).mono 16
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hqlen : (encProd encNat (encList encBits) (p.1, p.2.1)).length ≤ (eP p).length := by
      simp only [eP, length_encProd]; omega
    cases hfv : findPosByVal p.1 p.2.1 with
    | none =>
      simp only [Function.comp_apply]
      rw [hfv]
      simp only [Option.elim_none]
      dsimp only [eP] at hqlen ⊢
      omega
    | some pos =>
      simp only [Function.comp_apply]
      rw [hfv]
      simp only [Option.elim_some]
      have hpair_pos : (encProd eP encNat (p, pos)).length =
          2 * (eP p).length + 1 + (encNat pos).length := length_encProd eP encNat (p, pos)
      have hpos_lt : pos < p.2.1.length := (findPosByVal_eq_some_iff.mp hfv).1
      have hpos_le : pos ≤ (eP p).length :=
        hpos_lt.le.trans ((length_le_length_encList encBits p.2.1).trans
          (by simp only [eP, length_encProd]; omega))
      have hpos_enc : (encNat pos).length ≤ (eP p).length :=
        (by rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self :
          (encNat pos).length ≤ pos).trans hpos_le
      dsimp only [eP] at hqlen hpair_pos hpos_le hpos_enc ⊢
      omega

/-- Look up `target` first in `(J_idx, J_views)`, falling back to `(A_idx, A_views)`. -/
private def lookupProvider (target : ℕ) (J_idx J_views A_idx A_views : List (List Bool)) :
    Option (List Bool) :=
  match lookupInTable target J_idx J_views with
  | some raw => some raw
  | none => lookupInTable target A_idx A_views

/-! ### Part 4: Local epoch verification and full PPST verifier -/

/-- Bundled local arguments for checking a single `b`-step epoch in polynomial time in
`(b + log q)` (independent of `|x|`, `q`, `|J|`, and `|A|`). -/
private structure LocalEpochBundle (k : ℕ) where
  b : ℕ
  J : Option (Fin k) → ℤ
  δ : Option (Fin k) → SignType
  u : ℕ
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)
  xWin : List Bool
  uRaw : List Bool
  ctrlPredOpt : Option (List Bool)
  workPredOpt : Fin k × Fin 3 → Option (List Bool)

noncomputable section

private enc_structure encLocalEpochBundle (k : ℕ) : LocalEpochBundle k where
  b : encUnary,
  J : (encPi (Index := Option (Fin k)) encIntBin),
  δ : (encFinite (MoveVec k)),
  u : encNat,
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry),
  xWin : encBits,
  uRaw : encBits,
  ctrlPredOpt : (encOption encBits),
  workPredOpt : (encPi (Index := Fin k × Fin 3) (encOption encBits))

end

private noncomputable def checkAcceptRaw (k : ℕ) (State : Type) [Finite State]
    (raw : List Bool) : Bool :=
  decide ((decoderEpochView k State).decode raw |>.ctrl.2.2 = OutputSummary.accept)

private lemma computableInPolyTime_checkAcceptRaw (k : ℕ) (State : Type) [Finite State] :
    ComputableInPolyTime (checkAcceptRaw k State) encBits encBool := by
  have hdec := (decoderEpochView k State).computableInPolyTime
  have hctrl : ComputableInPolyTime
      (fun raw : List Bool => ((decoderEpochView k State).decode raw).ctrl)
      encBits (encProd (encFinite (Option State))
        (encProd (encPi encUnary) (encFinite OutputSummary))) :=
    (encEpochView_ctrl_polyTime hdec).of_enc_eq fun raw => (encControlData_apply _).symm
  exact ComputableInPolyTime.decide_eq' hctrl.snd'.snd'
    (ComputableInPolyTime.const OutputSummary.accept)

private noncomputable def checkLocalEpoch {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) (B : LocalEpochBundle k) : Bool :=
  if B.b = 0 then false
  else if !B.ctrlPredOpt.isSome then false
  else if !((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) then false
  else
    let D := decoderEpochView k State
    let uView := D.decode B.uRaw
    let cIn : ControlData k State :=
      if B.u = 0 then (some M.q₀, fun _ => 0, .empty)
      else (D.decode (B.ctrlPredOpt.getD [])).ctrl
    let slot (h : Fin k) (d : Fin 3) : List (Option Bool) :=
      match B.prev (h, d) with
      | none => List.replicate B.b none
      | some (_, d') => extractSlot B.b ((D.decode ((B.workPredOpt (h, d)).getD [])).win h) d'
    let wIn (h : Fin k) : List (Option Bool) := slot h 0 ++ slot h 1 ++ slot h 2
    let J_shift : Option (Fin k) → ℤ := Function.update B.J none (min (B.J none) 1)
    decide ((MultiTapePTM.ofDeterministic M).LocalIntervalStepData
      B.b B.xWin J_shift B.δ cIn wIn uView.ctrl uView.win (List.replicate B.b false))

private lemma computableInPolyTime_checkLocalEpoch {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) :
    ComputableInPolyTime (checkLocalEpoch M) (encLocalEpochBundle k) encBool := by
  let eB := encLocalEpochBundle k
  have hid : ComputableInPolyTime (fun B : LocalEpochBundle k => B) eB eB :=
    ComputableInPolyTime.id'
  have hb := encLocalEpochBundle_b_polyTime k hid
  have hJ := encLocalEpochBundle_J_polyTime k hid
  have hδ := encLocalEpochBundle_δ_polyTime k hid
  have hu := encLocalEpochBundle_u_polyTime k hid
  have hprev := encLocalEpochBundle_prev_polyTime k hid
  have hxWin := encLocalEpochBundle_xWin_polyTime k hid
  have huRaw := encLocalEpochBundle_uRaw_polyTime k hid
  have hctrlOpt := encLocalEpochBundle_ctrlPredOpt_polyTime k hid
  have hworkOpt := encLocalEpochBundle_workPredOpt_polyTime k hid
  have hdec := (decoderEpochView k State).computableInPolyTime
  have hctrlRaw : ComputableInPolyTime (fun B : LocalEpochBundle k => B.ctrlPredOpt.getD [])
      eB encBits :=
    ComputableInPolyTime.optionGetDWithInput hctrlOpt (ComputableInPolyTime.const [])
  have hcIn : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        if B.u = 0 then ((some M.q₀, fun _ => 0, .empty) : ControlData k State)
        else ((decoderEpochView k State).decode (B.ctrlPredOpt.getD [])).ctrl)
      eB encControlData :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hu (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const _) (encEpochView_ctrl_polyTime (hdec.comp hctrlRaw))
  have hslot (h : Fin k) (d : Fin 3) : ComputableInPolyTime
      (fun B : LocalEpochBundle k =>
        match B.prev (h, d) with
        | none => List.replicate B.b none
        | some (_, d') =>
          extractSlot B.b
            (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) d')
      eB (encList (encOption encBool)) := by
    have hB := ComputableInPolyTime.fst eB (encProd encNat (encFinite (Fin 3)))
    have hrawHD := ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.pi_apply (encOption encBits) (h, d)).comp (hworkOpt.comp hB))
      (ComputableInPolyTime.const [])
    have hcells := (ComputableInPolyTime.pi_apply (encList (encOption encBool)) h).comp
      (encEpochView_win_polyTime (hdec.comp hrawHD))
    have hmul := ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin 3)) (encOut := encUnary)
        Fin.val).comp (ComputableInPolyTime.snd eB (encProd encNat (encFinite (Fin 3)))).snd')
      (hb.comp hB)
    have hbody : ComputableInPolyTime
        (fun p : LocalEpochBundle k × (ℕ × Fin 3) =>
          extractSlot p.1.b
            (((decoderEpochView k State).decode ((p.1.workPredOpt (h, d)).getD [])).win h) p.2.2)
        (encProd eB (encProd encNat (encFinite (Fin 3)))) (encList (encOption encBool)) :=
      (ComputableInPolyTime.listTakeWithInput
        (ComputableInPolyTime.listDropWithInput hcells hmul) (hb.comp hB)).of_enc_eq fun _ => rfl
    exact (((ComputableInPolyTime.pi_apply encPrevEntry (h, d)).comp hprev).optionElimWithInput
      (body := fun (B : LocalEpochBundle k) (p : ℕ × Fin 3) =>
        extractSlot B.b
          (((decoderEpochView k State).decode ((B.workPredOpt (h, d)).getD [])).win h) p.2)
      (ComputableInPolyTime.replicate hb (ComputableInPolyTime.const none))
      hbody).of_enc_eq fun B => by
        cases hB : B.prev (h, d) with
        | none => simp [hB]
        | some p => simp [hB]
  have hJn := (ComputableInPolyTime.pi_apply encIntBin none).comp hJ
  have hJshift : ComputableInPolyTime
      (fun B : LocalEpochBundle k => Function.update B.J none (min (B.J none) 1))
      eB (encPi encIntBin) :=
    ComputableInPolyTime.pi_update hJ
      ((ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.intBin_le' hJn (ComputableInPolyTime.const (1 : ℤ)))
        hJn (ComputableInPolyTime.const (1 : ℤ))).of_enc_eq fun B => by
          by_cases h : B.J none ≤ 1
          · simp [h]
          · simp [h, min_eq_right (le_of_not_ge h)]) none
  have hID := IntervalData.computableInPolyTime_mk hxWin hb hJshift hδ hcIn
    (ComputableInPolyTime.pi fun h =>
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' (hslot h 0) (hslot h 1)) (hslot h 2))
    (encEpochView_ctrl_polyTime (hdec.comp huRaw))
    (encEpochView_win_polyTime (hdec.comp huRaw))
  have hstep := MultiTapePTM.computableInPolyTime_localIntervalStepData
    (MultiTapePTM.ofDeterministic M) hID ((ComputableInPolyTime.bitsReplicate false).comp hb)
  have hallW : ComputableInPolyTime
      (fun B : LocalEpochBundle k => (List.finRange k).all fun h =>
        (List.finRange 3).all fun d => (B.workPredOpt (h, d)).isSome) eB encBool :=
    ComputableInPolyTime.allConst _ fun h _ =>
      ComputableInPolyTime.allConst _ fun d _ =>
        ComputableInPolyTime.optionIsSome
          ((ComputableInPolyTime.pi_apply (encOption encBits) (h, d)).comp hworkOpt)
  exact (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hb (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const false)
    ((ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome hctrlOpt)).ite
      (ComputableInPolyTime.const false)
      ((ComputableInPolyTime.bool_not.comp hallW).ite (ComputableInPolyTime.const false)
        hstep))).of_enc_eq fun B => by dsimp only [Function.comp_apply, checkLocalEpoch]

/-- Unpacked top-level components of `(x, ⟨u₁, w₂, u₃, w₄⟩)` (extracted in strictly linear time). -/
private structure PPSTUnpacked where
  x : List Bool
  b : ℕ
  σFrames : List (List Bool)
  JIdx : List (List Bool)
  JViews : List (List Bool)
  AIdx : List (List Bool)
  AViews : List (List Bool)
  idxJ : ℕ
  idxA : ℕ

private enc_structure encPPSTUnpacked : PPSTUnpacked where
  x : encBits,
  b : encNat,
  σFrames : (encList encBits),
  JIdx : (encList encBits),
  JViews : (encList encBits),
  AIdx : (encList encBits),
  AViews : (encList encBits),
  idxJ : encNat,
  idxA : encNat

private def extractXWin (p : List Bool × ℕ × ℤ) : List Bool :=
  let base := ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat
  let lo := min base (p.1.length + 1)
  (p.1.drop lo).take (3 * p.2.1)

private def unpackPPST (q : List Bool × SigmaFourWitness) : PPSTUnpacked :=
  let u₁ := q.2.u₁
  let b := ofBits (undelimit u₁)
  let r₁ := dropDelimited u₁
  let σRaw := undelimit r₁
  let r₂ := dropDelimited r₁
  let JIdxRaw := undelimit r₂
  let JViewsRaw := dropDelimited r₂
  let u₃ := q.2.u₃
  let AIdxRaw := undelimit u₃
  let AViewsRaw := dropDelimited u₃
  ⟨q.1, b, frames σRaw, frames JIdxRaw, frames JViewsRaw, frames AIdxRaw, frames AViewsRaw,
    ofBits q.2.w₂, ofBits q.2.w₄⟩

private lemma unpackPPST_inO :
    ComputableInO unpackPPST (encProd encBits encSigmaFourWitness) encPPSTUnpacked
      (fun q => (encProd encBits encSigmaFourWitness q).length)
      (fun q => (encProd encBits encSigmaFourWitness q).length) := by
  have hx := ComputableInO.fst encBits encSigmaFourWitness
  have hw := ComputableInO.snd encBits encSigmaFourWitness
  have hu₁ := encSigmaFourWitness_u₁_inO.comp_linear hw
  have hw₂ := encSigmaFourWitness_w₂_inO.comp_linear hw
  have hu₃ := encSigmaFourWitness_u₃_inO.comp_linear hw
  have hw₄ := encSigmaFourWitness_w₄_inO.comp_linear hw
  have hunf : ComputableInO undelimit encBits encBits List.length List.length :=
    ComputableInO.of_linear (.of_undelimit fun _ => rfl)
  have hdrp : ComputableInO dropDelimited encBits encBits List.length List.length :=
    ComputableInO.of_linear (.of_dropDelimited fun _ => rfl)
  have hfr : ComputableInO frames encBits (encList encBits) List.length List.length :=
    computableInDegree_frames.inO_one
  have hb := ComputableInO.bitsToNat.comp_linear (hunf.comp_linear hu₁)
  have hr₁ := hdrp.comp_linear hu₁
  have hσ := hfr.comp_linear (hunf.comp_linear hr₁)
  have hr₂ := hdrp.comp_linear hr₁
  have hJi := hfr.comp_linear (hunf.comp_linear hr₂)
  have hJv := hfr.comp_linear (hdrp.comp_linear hr₂)
  have hAi := hfr.comp_linear (hunf.comp_linear hu₃)
  have hAv := hfr.comp_linear (hdrp.comp_linear hu₃)
  have hiJ := ComputableInO.bitsToNat.comp_linear hw₂
  have hiA := ComputableInO.bitsToNat.comp_linear hw₄
  exact ((hx.prod (hb.prod (hσ.prod (hJi.prod (hJv.prod (hAi.prod (hAv.prod
    (hiJ.prod hiA)))))))).of_enc_eq (g := unpackPPST) (encC := encPPSTUnpacked)
    fun _ => rfl).mono 16
    (fun _ => by omega) (fun _ => by omega)

/-- Core PPST verifier on unpacked inputs. -/
private noncomputable def ppstCore {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  let q := U.σFrames.length
  if U.b = 0 then false
  else if q = 0 then false
  else
    match lookupInTable (q - 1) U.JIdx U.JViews with
    | none => false
    | some lastRaw =>
      if !checkAcceptRaw k State lastRaw then false
      else if !(U.idxJ < U.JIdx.length) then true
      else
        let v := ofBits (fetchAt U.JIdx U.idxJ)
        let vJRaw := fetchAt U.JViews U.idxJ
        if !(v < q) then false
        else
          match lookupInTable v U.AIdx U.AViews with
          | none => false
          | some vARaw =>
            if !(vARaw = vJRaw) then false
            else if !(U.idxA < U.AIdx.length) then true
            else
              let u := ofBits (fetchAt U.AIdx U.idxA)
              if !(u ≤ v) then false
              else
                let sp := scanPosAt k u U.σFrames
                let J_u := sp.savedPos
                let δ_u := sp.savedMove
                let prev_u := scanPrevAt k u (fun h => J_u (some h)) U.σFrames
                let uRaw := fetchAt U.AViews U.idxA
                let ctrlOpt : Option (List Bool) :=
                  if u = 0 then some []
                  else lookupProvider (u - 1) U.JIdx U.JViews U.AIdx U.AViews
                let workOpts : Fin k × Fin 3 → Option (List Bool) := fun hd =>
                  match prev_u hd with
                  | none => some []
                  | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews
                let xWin := extractXWin (U.x, U.b, J_u none)
                checkLocalEpoch M ⟨U.b, J_u, δ_u, u, prev_u, xWin, uRaw, ctrlOpt, workOpts⟩

/-- Full PPST verifier on `(x, ⟨u₁, w₂, u₃, w₄⟩)`. -/
private noncomputable def ppstVerifier {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (q : List Bool × SigmaFourWitness) : Bool :=
  ppstCore M (unpackPPST q)

/-- Well-formedness conditions satisfied by honest unpacked PPST witnesses. -/
private def PPSTUnpacked.Honest (k : ℕ) (Cv : ℕ) (U : PPSTUnpacked) : Prop :=
  U.JIdx.length ≤ U.σFrames.length ∧
  U.AIdx.length ≤ U.σFrames.length ∧
  maxWordLen U.JIdx ≤ U.σFrames.length.size ∧
  maxWordLen U.AIdx ≤ U.σFrames.length.size ∧
  maxWordLen U.σFrames ≤ Nat.card (MoveVec k) ∧
  (∀ w ∈ U.JViews, w.length ≤ Cv * (U.b + 1)) ∧
  (∀ w ∈ U.AViews, w.length ≤ Cv * (U.b + 1)) ∧
  (∀ w ∈ U.JIdx, ofBits w < U.σFrames.length) ∧
  (∀ w ∈ U.AIdx, ofBits w < U.σFrames.length)

private lemma fetchAt_mem_or_nil (xs : List (List Bool)) (pos : ℕ) :
    fetchAt xs pos = [] ∨ fetchAt xs pos ∈ xs := by
  unfold fetchAt
  by_cases h : pos < xs.length
  · right
    have heq : (xs.drop pos).headD [] = xs[pos] := by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h, Option.getD_some]
    rw [heq]
    exact List.getElem_mem h
  · left
    rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h)]
    rfl

private lemma fetchAt_eq_getElem {xs : List (List Bool)} {pos : ℕ} (h : pos < xs.length) :
    fetchAt xs pos = xs[pos] := by
  unfold fetchAt
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h, Option.getD_some]

private lemma lookupInTable_mem_or_nil {target : ℕ} {idx views : List (List Bool)} {raw : List Bool}
    (h : lookupInTable target idx views = some raw) :
    raw = [] ∨ raw ∈ views := by
  unfold lookupInTable at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨pos, -, rfl⟩ := h
  exact fetchAt_mem_or_nil views pos

private lemma lookupProvider_mem_or_nil {target : ℕ} {Ji Jv Ai Av : List (List Bool)}
    {raw : List Bool} (h : lookupProvider target Ji Jv Ai Av = some raw) :
    raw = [] ∨ raw ∈ Jv ∨ raw ∈ Av := by
  unfold lookupProvider at h
  cases h1 : lookupInTable target Ji Jv with
  | some r =>
    rw [h1] at h
    injection h with hr
    subst hr
    rcases lookupInTable_mem_or_nil h1 with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Or.inl hm)
  | none =>
    rw [h1] at h
    rcases lookupInTable_mem_or_nil h with h0 | hm
    · exact Or.inl h0
    · exact Or.inr (Or.inr hm)

private lemma lookupProvider_inO :
    ∃ d : ℕ, ComputableInO
      (fun p : ℕ × (List (List Bool) × List (List Bool)) ×
          (List (List Bool) × List (List Bool)) =>
        lookupProvider p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd encNat (encProd (encProd (encList encBits) (encList encBits))
        (encProd (encList encBits) (encList encBits))))
      (encOption encBits)
      (fun p =>
        let eP := encProd encNat (encProd (encProd (encList encBits) (encList encBits))
          (encProd (encList encBits) (encList encBits)))
        (eP p).length +
          (p.2.1.1.length + p.2.2.1.length + 1) *
            (p.2.1.1.length.size + p.2.2.1.length.size + p.1.size +
              maxWordLen p.2.1.1 + maxWordLen p.2.2.1 + 1) ^ d)
      (fun p =>
        let eP := encProd encNat (encProd (encProd (encList encBits) (encList encBits))
          (encProd (encList encBits) (encList encBits)))
        (eP p).length +
          (p.2.1.1.length.size + p.2.2.1.length.size + p.1.size +
            maxWordLen p.2.1.1 + maxWordLen p.2.2.1 + 1) ^ d) := by
  obtain ⟨d, hLk⟩ := lookupInTable_inO
  let eP := encProd encNat (encProd (encProd (encList encBits) (encList encBits))
    (encProd (encList encBits) (encList encBits)))
  have ht := ComputableInO.fst encNat (encProd (encProd (encList encBits) (encList encBits))
    (encProd (encList encBits) (encList encBits)))
  have hr := ComputableInO.snd encNat (encProd (encProd (encList encBits) (encList encBits))
    (encProd (encList encBits) (encList encBits)))
  have hJ := hLk.comp ((ht.prod hr.fst').mono
    (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 2
    (fun p => by dsimp only [eP]; omega) (fun p => by dsimp only [eP]; omega))
  have hA := hLk.comp ((ht.prod hr.snd').mono
    (T' := fun p => (eP p).length) (S' := fun p => (eP p).length) 2
    (fun p => by dsimp only [eP]; omega) (fun p => by dsimp only [eP]; omega))
  have helim := ComputableInO.optionElimWithInput (body := fun _ raw => some raw) hJ hA
    (ComputableInO.some'.comp_linear (ComputableInO.snd eP encBits))
  refine ⟨d, (helim.of_enc_eq (g := fun p => lookupProvider p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    fun p => by cases h : lookupInTable p.1 p.2.1.1 p.2.1.2 <;> simp [lookupProvider, h]).mono
    16 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have hlenJ : (encProd encNat (encProd (encList encBits) (encList encBits))
        (p.1, p.2.1)).length ≤ (eP p).length := by
      simp only [eP, length_encProd]; omega
    have hlenA : (encProd encNat (encProd (encList encBits) (encList encBits))
        (p.1, p.2.2)).length ≤ (eP p).length := by
      simp only [eP, length_encProd]; omega
    have hpowJ : (p.2.1.1.length.size + p.1.size + maxWordLen p.2.1.1 + 1) ^ d ≤
        (p.2.1.1.length.size + p.2.2.1.length.size + p.1.size +
          maxWordLen p.2.1.1 + maxWordLen p.2.2.1 + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    have hpowA : (p.2.2.1.length.size + p.1.size + maxWordLen p.2.2.1 + 1) ^ d ≤
        (p.2.1.1.length.size + p.2.2.1.length.size + p.1.size +
          maxWordLen p.2.1.1 + maxWordLen p.2.2.1 + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    cases hJval : lookupInTable p.1 p.2.1.1 p.2.1.2 with
    | none =>
      simp only [Function.comp_apply]
      rw [hJval]
      simp only [Option.elim_none]
      have h1 := Nat.mul_le_mul (by omega : p.2.1.1.length + 1 ≤
          p.2.1.1.length + p.2.2.1.length + 1) hpowJ
      have h2 := Nat.mul_le_mul (by omega : p.2.2.1.length + 1 ≤
          p.2.1.1.length + p.2.2.1.length + 1) hpowA
      dsimp only [eP] at hlenJ hlenA ⊢
      omega
    | some raw =>
      simp only [Function.comp_apply]
      rw [hJval]
      simp only [Option.elim_some]
      have hpair_raw : (encProd eP encBits (p, raw)).length =
          2 * (eP p).length + 1 + raw.length := by
        simpa only [encBits_apply] using length_encProd (enc₁ := eP) (enc₂ := encBits) (p, raw)
      have hraw_le : raw.length ≤ (eP p).length := by
        rcases lookupInTable_mem_or_nil hJval with rfl | hmem
        · simp
        · exact (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
            p.2.1.2 raw hmem).trans (by simp only [eP, length_encProd]; omega)
      have h1 := Nat.mul_le_mul (by omega : p.2.1.1.length + 1 ≤
          p.2.1.1.length + p.2.2.1.length + 1) hpowJ
      dsimp only [eP] at hlenJ hlenA hpair_raw hraw_le ⊢
      omega

private lemma extractXWin_inO :
    ∃ d : ℕ, ComputableInO extractXWin (encProd encBits (encProd encNat encIntBin)) encBits
      (fun p => (encProd encBits (encProd encNat encIntBin) p).length + p.2.1 +
        (p.2.1.size + p.2.2.natAbs.size + 1) ^ d)
      (fun p => (encProd encBits (encProd encNat encIntBin) p).length + p.2.1 +
        (p.2.1.size + p.2.2.natAbs.size + 1) ^ d) := by
  let eP := encProd encBits (encProd encNat encIntBin)
  have hx := ComputableInO.fst encBits (encProd encNat encIntBin)
  have hbj := ComputableInO.snd encBits (encProd encNat encIntBin)
  have hbase_pt : ComputableInPolyTime
      (fun p : ℕ × ℤ => ((p.1 : ℤ) * (p.2 - 1)).toNat) (encProd encNat encIntBin) encNat := by
    polytime
  obtain ⟨Tbs, Sbs, hTbs, hSbs, hBs⟩ := hbase_pt.exists_computableInO
  obtain ⟨c1, d1, hTbs_le⟩ := hTbs.exists_le
  obtain ⟨c2, d2, hSbs_le⟩ := hSbs.exists_le
  let d := max d1 d2 + 1
  have hbase : ComputableInO (fun p : List Bool × ℕ × ℤ => ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat)
      eP encNat
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d)
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d) := by
    have hbd (p : List Bool × ℕ × ℤ) :
        Tbs p.2 ≤ ((c1 + c2 + 1) * 4 ^ d) * (p.2.1.size + p.2.2.natAbs.size + 1) ^ d ∧
        Sbs p.2 ≤ ((c1 + c2 + 1) * 4 ^ d) * (p.2.1.size + p.2.2.natAbs.size + 1) ^ d := by
      have hlen : (encProd encNat encIntBin p.2).length + 1 ≤
          4 * (p.2.1.size + p.2.2.natAbs.size + 1) := by
        simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len, length_encIntBin]
        omega
      have hpow (e : ℕ) (he : e ≤ d) :
          ((encProd encNat encIntBin p.2).length + 1) ^ e ≤
            4 ^ d * (p.2.1.size + p.2.2.natAbs.size + 1) ^ d :=
        ((Nat.pow_le_pow_right (Nat.succ_pos _) he).trans
          (Nat.pow_le_pow_left hlen d)).trans_eq (mul_pow _ _ _)
      have ht := (hTbs_le p.2).trans (Nat.mul_le_mul_left c1 (hpow d1 (by dsimp only [d]; omega)))
      have hs := (hSbs_le p.2).trans (Nat.mul_le_mul_left c2 (hpow d2 (by dsimp only [d]; omega)))
      have h1 : c1 * 4 ^ d ≤ (c1 + c2 + 1) * 4 ^ d := Nat.mul_le_mul_right _ (by omega)
      have h2 : c2 * 4 ^ d ≤ (c1 + c2 + 1) * 4 ^ d := Nat.mul_le_mul_right _ (by omega)
      refine ⟨ht.trans ?_, hs.trans ?_⟩
      · rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h1
      · rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h2
    refine (hBs.comp hbj).mono ((c1 + c2 + 1) * 4 ^ d + 8) (fun p => ?_) (fun p => ?_)
    all_goals
      obtain ⟨ht, hs⟩ := hbd p
      set L := (encProd encBits (encProd encNat encIntBin) p).length
      set P := (p.2.1.size + p.2.2.natAbs.size + 1) ^ d
      have hexp : ((c1 + c2 + 1) * 4 ^ d + 8) * (L + P + 1) =
          (c1 + c2 + 1) * 4 ^ d * L + (c1 + c2 + 1) * 4 ^ d * P + (c1 + c2 + 1) * 4 ^ d +
            8 * L + 8 * P + 8 := by ring
      omega
  have hxlen1 := (ComputableInO.of_linear ComputableInDegree.natSucc).comp_linear
    (ComputableInO.lengthNat.comp_linear hx)
  have hminNat : ComputableInO (fun q : ℕ × ℕ => min q.1 q.2) (encProd encNat encNat) encNat
      (fun q => (encProd encNat encNat q).length) (fun q => (encProd encNat encNat q).length) :=
    (((ComputableInO.of_linear ComputableInDegree.natLe).ite
        (ComputableInO.fst encNat encNat) (ComputableInO.snd encNat encNat)).of_enc_eq fun q => by
      by_cases h : q.1 ≤ q.2
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_le h)]).mono 4
      (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)
  have hlo : ComputableInO (fun p : List Bool × ℕ × ℤ =>
      min ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat (p.1.length + 1)) eP encNat
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d)
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d) :=
    (hminNat.comp_linear (hbase.prod hxlen1)).mono 4
      (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega)
  have hloU : ComputableInO (fun p : List Bool × ℕ × ℤ =>
      min ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat (p.1.length + 1)) eP encUnary
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d)
      (fun p => (eP p).length + (p.2.1.size + p.2.2.natAbs.size + 1) ^ d) := by
    refine (ComputableInO.natToUnary.comp hlo).mono 4 (fun p => ?_) (fun p => ?_)
    all_goals
      have h1 : min ((p.2.1 : ℤ) * (p.2.2 - 1)).toNat (p.1.length + 1) ≤ p.1.length + 1 :=
        Nat.min_le_right _ _
      have h2 : p.1.length ≤ (eP p).length := by
        simp only [eP, length_encProd, encBits_apply]
        omega
      omega
  have hbU := ComputableInO.natToUnary.comp hbj.fst'
  have h3bU : ComputableInO (fun p : List Bool × ℕ × ℤ => 3 * p.2.1) eP encUnary
      (fun p => (eP p).length + p.2.1) (fun p => (eP p).length + p.2.1) :=
    ((hbU.append (hbU.append hbU (encOut := encUnary) (g := fun p => 2 * p.2.1) fun p => by
      simp only [Function.comp_apply, encUnary_apply, ← List.replicate_add]
      congr 1
      ring)
      (encOut := encUnary) (g := fun p => 3 * p.2.1) fun p => by
      simp only [Function.comp_apply, encUnary_apply, ← List.replicate_add]
      congr 1
      ring)).mono 4
      (fun _ => by dsimp only [eP]; omega) (fun _ => by dsimp only [eP]; omega)
  have hdrop := ComputableInDegree.bitsDrop.inO_one.comp_linear (hx.prod hloU)
  have htake := ComputableInDegree.bitsTake.inO_one.comp_linear (hdrop.prod h3bU)
  exact ⟨d, htake.mono 8 (fun p => by dsimp only [eP]; omega) (fun p => by dsimp only [eP]; omega)⟩

/-- Local epoch bundle extracted from a `PPSTUnpacked` input. -/
private noncomputable def ppstLocalBundle (k : ℕ) (U : PPSTUnpacked) : LocalEpochBundle k :=
  ⟨U.b, (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos,
    (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedMove,
    ofBits (fetchAt U.AIdx U.idxA),
    scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
      (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
      U.σFrames,
    extractXWin (U.x, U.b,
      (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos none),
    fetchAt U.AViews U.idxA,
    if ofBits (fetchAt U.AIdx U.idxA) = 0 then some []
    else lookupProvider (ofBits (fetchAt U.AIdx U.idxA) - 1) U.JIdx U.JViews U.AIdx U.AViews,
    fun hd => match scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
        (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
        U.σFrames hd with
      | none => some []
      | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews⟩

private lemma ppst_pair_list_idx_len_le {N idx : ℕ} {xs : List (List Bool)}
    (hxs : (encList encBits xs).length ≤ N) (hidx : idx ≤ N) :
    (encProd (encList encBits) encNat (xs, idx)).length ≤ 4 * N + 1 := by
  have h1 : (encNat idx).length ≤ N := (length_encNat_le_self _).trans hidx
  simp only [length_encProd]; omega

private lemma ppst_scanPow_le {a B e d C qS : ℕ} (hB : 0 < B) (he : e ≤ d) (hC : B ^ d ≤ C)
    (ha : a ≤ B * (qS + 1)) :
    a ^ e ≤ C * (qS + 1) ^ d := by
  have h1 : a ^ e ≤ (B * (qS + 1)) ^ d :=
    (Nat.pow_le_pow_left ha e).trans (Nat.pow_le_pow_right (Nat.mul_pos hB (Nat.succ_pos qS)) he)
  rw [mul_pow] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hC)

private lemma ppst_scanPos_time_bound {k u Cmv dPos dScan Ctot_scan : ℕ} (U : PPSTUnpacked)
    (hu_lt : u < U.σFrames.length) (hσm : maxWordLen U.σFrames ≤ Cmv)
    (hd : dPos ≤ dScan) (hC : (Cmv + 16 * (k + 1) + 16) ^ dScan ≤ Ctot_scan) :
    (encProd encNat (encList encBits) (u, U.σFrames)).length +
      (U.σFrames.length + 1) *
        (U.σFrames.length.size + u.size + maxWordLen U.σFrames + 1) ^ dPos ≤
    8 * (encPPSTUnpacked U).length + 8 +
      Ctot_scan * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan) := by
  have hσ_len := encPPSTUnpacked_σFrames_length_le U
  have hq_le_N : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
    (length_le_length_encList encBits U.σFrames).trans hσ_len
  have h1 : (encNat u).length ≤ U.σFrames.length := (length_encNat_le_self u).trans hu_lt.le
  have h2 : (encProd encNat (encList encBits) (u, U.σFrames)).length ≤
      8 * (encPPSTUnpacked U).length + 8 := by
    simp only [length_encProd]; omega
  have ha : U.σFrames.length.size + u.size + maxWordLen U.σFrames + 1 ≤
      (Cmv + 16 * (k + 1) + 16) * (U.σFrames.length.size + 1) := by
    have hsz := Nat.size_le_size hu_lt.le
    have hC1 : Cmv ≤ Cmv * (U.σFrames.length.size + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2Q : 2 * (U.σFrames.length.size + 1) ≤
        (16 * (k + 1) + 16) * (U.σFrames.length.size + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hdist : (Cmv + 16 * (k + 1) + 16) * (U.σFrames.length.size + 1) =
        Cmv * (U.σFrames.length.size + 1) +
          (16 * (k + 1) + 16) * (U.σFrames.length.size + 1) := by ring
    omega
  have hp := ppst_scanPow_le (by omega) hd hC ha
  have hmul := Nat.mul_le_mul_left (U.σFrames.length + 1) hp
  have heq : (U.σFrames.length + 1) * (Ctot_scan * (U.σFrames.length.size + 1) ^ dScan) =
      Ctot_scan * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan) := by ring
  omega

private lemma ppst_lookupTable_time_bound {k Cmv dLk dScan Ctot_scan q N key : ℕ}
    {idx views : List (List Bool)}
    (hidx_len : idx.length ≤ q) (hkey : key ≤ q) (hmax : maxWordLen idx ≤ q.size)
    (hqN : q ≤ N)
    (hidxN : (encList encBits idx).length ≤ N) (hviewsN : (encList encBits views).length ≤ N)
    (hd : dLk ≤ dScan) (hC : (Cmv + 16 * (k + 1) + 16) ^ dScan ≤ Ctot_scan) :
    (encProd encNat (encProd (encList encBits) (encList encBits)) (key, idx, views)).length +
      (idx.length + 1) * (idx.length.size + key.size + maxWordLen idx + 1) ^ dLk ≤
    8 * N + 8 + Ctot_scan * ((q + 1) * (q.size + 1) ^ dScan) := by
  have h1 : (encNat key).length ≤ q := (length_encNat_le_self key).trans hkey
  have hp_len : (encProd encNat (encProd (encList encBits) (encList encBits))
      (key, idx, views)).length ≤ 8 * N + 8 := by
    simp only [length_encProd]; omega
  have ha : idx.length.size + key.size + maxWordLen idx + 1 ≤
      (Cmv + 16 * (k + 1) + 16) * (q.size + 1) := by
    have hs1 : idx.length.size ≤ q.size := Nat.size_le_size hidx_len
    have hs2 : key.size ≤ q.size := Nat.size_le_size hkey
    have h3 : 3 * (q.size + 1) ≤ (Cmv + 16 * (k + 1) + 16) * (q.size + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hp := ppst_scanPow_le (by omega) hd hC ha
  have hmul := Nat.mul_le_mul (by omega : idx.length + 1 ≤ q + 1) hp
  have heq : (q + 1) * (Ctot_scan * (q.size + 1) ^ dScan) =
      Ctot_scan * ((q + 1) * (q.size + 1) ^ dScan) := by ring
  omega

private lemma ppst_sub_poly_bound {Tsub cSub dSub dScan Ctot_loc q m : ℕ}
    (hTsub : Tsub ≤ cSub * ((encNat m).length + 1) ^ dSub)
    (hm : m ≤ q) (hd : dSub ≤ dScan) (hc : cSub ≤ Ctot_loc) :
    Tsub ≤ Ctot_loc * ((q + 1) * (q.size + 1) ^ dScan) := by
  have h2 : (encNat m).length + 1 ≤ q.size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.add_le_add_right (Nat.size_le_size hm) 1
  have h3 : Tsub ≤ cSub * (q.size + 1) ^ dScan := hTsub.trans (Nat.mul_le_mul_left cSub
    ((Nat.pow_le_pow_left h2 dSub).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))
  exact h3.trans ((Nat.mul_le_mul_right _ hc).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))))

private lemma ppst_sub_budget_le {T N q b c dS dL dScan dLoc Ctot_scan Ctot_loc : ℕ}
    (hT : T ≤ c * (N + (q + 1) * (q.size + 1) ^ dS + (b + q.size + 1) ^ dL))
    (hdS : dS ≤ dScan) (hdL : dL ≤ dLoc) (hcS : c ≤ Ctot_scan) (hcL : c ≤ Ctot_loc) :
    T ≤ Ctot_scan * N + Ctot_scan * ((q + 1) * (q.size + 1) ^ dScan) +
      Ctot_loc * (b + q.size + 1) ^ dLoc := by
  have h2 : (q + 1) * (q.size + 1) ^ dS ≤ (q + 1) * (q.size + 1) ^ dScan :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdS)
  have h3 : (b + q.size + 1) ^ dL ≤ (b + q.size + 1) ^ dLoc :=
    Nat.pow_le_pow_right (by omega) hdL
  have h4 : T ≤ c * (N + (q + 1) * (q.size + 1) ^ dScan + (b + q.size + 1) ^ dLoc) :=
    hT.trans (Nat.mul_le_mul_left c (by omega))
  have h5 : c * (N + (q + 1) * (q.size + 1) ^ dScan + (b + q.size + 1) ^ dLoc) =
      c * N + c * ((q + 1) * (q.size + 1) ^ dScan) + c * (b + q.size + 1) ^ dLoc := by ring
  have h6 : c * N ≤ Ctot_scan * N := Nat.mul_le_mul_right N hcS
  have h7 : c * ((q + 1) * (q.size + 1) ^ dScan) ≤
      Ctot_scan * ((q + 1) * (q.size + 1) ^ dScan) := Nat.mul_le_mul_right _ hcS
  have h8 : c * (b + q.size + 1) ^ dLoc ≤ Ctot_loc * (b + q.size + 1) ^ dLoc :=
    Nat.mul_le_mul_right _ hcL
  omega

private lemma ppst_local_poly_bound {T c d dLoc M S Ctot_loc : ℕ}
    (hT : T ≤ c * (M * S) ^ d) (hM : 1 ≤ M) (hS : 1 ≤ S) (hd : d ≤ dLoc)
    (hC : c * M ^ dLoc ≤ Ctot_loc) :
    T ≤ Ctot_loc * S ^ dLoc := by
  have h1 : (M * S) ^ d ≤ M ^ dLoc * S ^ dLoc :=
    (Nat.pow_le_pow_right (Nat.mul_pos hM hS) hd).trans_eq (mul_pow M S dLoc)
  exact (hT.trans (Nat.mul_le_mul_left c h1)).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hC)

private lemma ppstScanPrev_inO (k Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (fun U : PPSTUnpacked =>
        scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
          (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
          U.σFrames)
        encPPSTUnpacked (encPi encPrevEntry) T S ∧
      ∃ (C dScan : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxA < U.AIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan) := by
  obtain ⟨dPos, hPos⟩ := scanPosAt_inO k
  obtain ⟨dPrv, hPrv⟩ := scanPrevAt_inO k
  have hu_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_idxA_inO))
  have hsp_inO := hPos.comp (hu_inO.prod encPPSTUnpacked_σFrames_inO)
  have hJuWork_inO := (ComputableInO.pi_gather encIntBin (fun h : Fin k => some h)).comp_linear
    ((encScanPosState_savedPos_inO k).comp_linear hsp_inO)
  refine ⟨_, _, hPrv.comp ((hu_inO.prod hJuWork_inO).prod encPPSTUnpacked_σFrames_inO), ?_⟩
  clear hPos hPrv hu_inO hsp_inO hJuWork_inO
  let dScan := max dPos dPrv + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let Ctot_scan := (Cmv + 16 * (k + 1) + 16) ^ dScan
  refine ⟨32 * (k + 1) * (Ctot_scan + 16), dScan, fun U hU hiA_lt' => ?_⟩
  obtain ⟨_, hAl, _, _, hσm, _, _, _, hAi_lt⟩ := hU
  have hσm' : maxWordLen U.σFrames ≤ Cmv := hσm.trans (by dsimp only [Cmv]; omega)
  set N := (encPPSTUnpacked U).length
  set q := U.σFrames.length
  set QS := q.size
  set S_scan := (q + 1) * (QS + 1) ^ dScan
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos QS))
  have hQS_le_scan : QS + 1 ≤ S_scan :=
    (Nat.le_self_pow (by dsimp only [dScan]; omega) (QS + 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hiA_le_N : U.idxA ≤ N := hiA_lt'.le.trans (hAl.trans hq_le_N)
  have hpair_Ai : (encProd (encList encBits) encNat (U.AIdx, U.idxA)).length ≤ 4 * N + 1 :=
    ppst_pair_list_idx_len_le (encPPSTUnpacked_AIdx_length_le U) hiA_le_N
  set u := ofBits (fetchAt U.AIdx U.idxA)
  have hu_lt_q : u < q := hAi_lt _ (fetchAt_eq_getElem hiA_lt' ▸ List.getElem_mem hiA_lt')
  set sp := scanPosAt k u U.σFrames
  have hsp_inv := scanPos_foldl_inv k U.σFrames u q le_rfl
  rw [List.take_length] at hsp_inv
  have hsp_abs : ∀ head, (sp.savedPos head).natAbs ≤ q := hsp_inv.2.2.2.2.1
  have hJuWork_len : (encPi encIntBin (fun h : Fin k => sp.savedPos (some h))).length ≤
      3 * ((k + 1) * (QS + 1)) := by
    have h := length_encPi_le encIntBin (fun h : Fin k => sp.savedPos (some h))
      (bound := QS + 1) fun h => by
        rw [length_encIntBin]
        have := Nat.size_le_size (hsp_abs (some h))
        omega
    rw [Fintype.card_fin] at h
    calc _ ≤ (k + 1) * (3 * (QS + 1)) := h.trans (Nat.mul_le_mul (Nat.le_succ k) (by omega))
      _ = 3 * ((k + 1) * (QS + 1)) := by ring
  have hPos_b := ppst_scanPos_time_bound (k := k) (Cmv := Cmv) (dPos := dPos) (dScan := dScan) U
    hu_lt_q hσm' (by dsimp only [dScan]; omega) (le_refl Ctot_scan)
  have hPrv_b : (encProd (encProd encNat (encPi encIntBin)) (encList encBits)
          ((u, fun h => sp.savedPos (some h)), U.σFrames)).length +
        (q + 1) * (QS + u.size +
          (encPi encIntBin (fun h => sp.savedPos (some h))).length +
          maxWordLen U.σFrames + 1) ^ dPrv ≤
      8 * N + 8 + 8 * ((k + 1) * (QS + 1)) + Ctot_scan * S_scan := by
    have h1 : (encNat u).length ≤ q := (length_encNat_le_self u).trans hu_lt_q.le
    have h2 : (encProd (encProd encNat (encPi encIntBin)) (encList encBits)
          ((u, fun h => sp.savedPos (some h)), U.σFrames)).length ≤
        8 * N + 8 + 8 * ((k + 1) * (QS + 1)) := by
      have := encPPSTUnpacked_σFrames_length_le U
      simp only [length_encProd]
      omega
    have ha : QS + u.size + (encPi encIntBin (fun h => sp.savedPos (some h))).length +
        maxWordLen U.σFrames + 1 ≤ (Cmv + 16 * (k + 1) + 16) * (QS + 1) := by
      have := Nat.size_le_size hu_lt_q.le
      nlinarith
    have hp := ppst_scanPow_le (e := dPrv) (d := dScan) (C := Ctot_scan)
      (by omega) (by dsimp only [dScan]; omega) le_rfl ha
    have hmul := Nat.mul_le_mul_left (q + 1) hp
    have heq : (q + 1) * (Ctot_scan * (QS + 1) ^ dScan) = Ctot_scan * S_scan := by
      dsimp only [S_scan]
      ring
    omega
  have hu_eq : ofBits (fetchAt U.AIdx U.idxA) = u := rfl
  have hsp_eq : scanPosAt k u U.σFrames = sp := rfl
  have hfn_eq : (sp.savedPos ∘ fun h : Fin k => some h) = fun h : Fin k => sp.savedPos (some h) :=
    rfl
  clear hsp_inv hJuWork_len
  simp only [Function.comp_apply, hu_eq, hsp_eq]
  rw [hfn_eq]
  have hK1_QS : 8 * ((k + 1) * (QS + 1)) ≤ 8 * ((k + 1) * S_scan) :=
    Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hQS_le_scan)
  change ((encProd encNat (encList encBits)) (u, U.σFrames)).length +
    (q + 1) * (QS + u.size + maxWordLen U.σFrames + 1) ^ dPos ≤
    8 * N + 8 + Ctot_scan * S_scan at hPos_b
  have hA : Ctot_scan * S_scan ≤ (k + 1) * (Ctot_scan * S_scan) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have hB : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have hC : S_scan ≤ (k + 1) * S_scan := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  have hE : 32 * (k + 1) * (Ctot_scan + 16) * (N + S_scan) =
      32 * ((k + 1) * (Ctot_scan * N)) + 32 * ((k + 1) * (Ctot_scan * S_scan)) +
        512 * ((k + 1) * N) + 512 * ((k + 1) * S_scan) := by ring
  omega

private lemma scanPrevAt_lt_length {k : ℕ} (σFrames : List (List Bool)) {u : ℕ}
    (hu : u < σFrames.length) (hd : Fin k × Fin 3) {u' : ℕ} {d' : Fin 3}
    (hpr : scanPrevAt k u (fun h => (scanPosAt k u σFrames).savedPos (some h))
      σFrames hd = some (u', d')) : u' < σFrames.length := by
  have hsp_inv := scanPos_foldl_inv k σFrames u σFrames.length le_rfl
  rw [List.take_length] at hsp_inv
  have hfun : (fun h => (scanPosAt k u σFrames).savedPos (some h)) =
      fun h => scheduleBlock (scheduleOfFrames k σFrames) u (some h) :=
    funext fun h => congrFun (hsp_inv.2.2.2.2.2 hu).1 (some h)
  rw [hfun, scanPrevAt_eq_prevSlot k σFrames ⟨u, hu⟩ hd.1 hd.2, Option.map_eq_some_iff] at hpr
  obtain ⟨⟨i', hi'⟩, -, heq⟩ := hpr
  have := (Prod.mk.inj heq).1
  omega

private lemma fetchAt_length_le {B : ℕ} {xs : List (List Bool)} {pos : ℕ}
    (hxs : ∀ w ∈ xs, w.length ≤ B) : (fetchAt xs pos).length ≤ B := by
  rcases fetchAt_mem_or_nil xs pos with h0 | hm
  · rw [h0]
    simp
  · exact hxs _ hm

private lemma length_encLocalEpochBundle_arith {k Cv Cmv b QS
    lPos lMov lU lPrev lXWin lURaw lCtrl lWork : ℕ}
    (hPos : lPos ≤ (k + 1) * (2 * (QS + 1) + 1)) (hMov : lMov < Cmv) (hU : lU ≤ QS)
    (hPrev : lPrev ≤ (3 * k) * (2 * (2 * QS + 8) + 1)) (hXWin : lXWin ≤ 3 * b)
    (hURaw : lURaw ≤ Cv * (b + 1)) (hCtrl : lCtrl ≤ Cv * (b + 1) + 2)
    (hWork : lWork ≤ (3 * k) * (2 * (Cv * (b + 1) + 2) + 1)) :
    2 * b + 1 + (2 * lPos + 1 + (2 * lMov + 1 + (2 * lU + 1 + (2 * lPrev + 1 +
      (2 * lXWin + 1 + (2 * lURaw + 1 + (2 * lCtrl + 1 + lWork))))))) + 1 ≤
      (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) * (b + QS + 1) := by
  set S := b + QS + 1
  have h1 : (k + 1) * (2 * (QS + 1) + 1) ≤ 3 * ((k + 1) * S) := by
    calc (k + 1) * (2 * (QS + 1) + 1) ≤ (k + 1) * (3 * S) :=
          Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
      _ = 3 * ((k + 1) * S) := by ring
  have h2 : (3 * k) * (2 * (2 * QS + 8) + 1) ≤ 51 * ((k + 1) * S) := by
    calc (3 * k) * (2 * (2 * QS + 8) + 1) ≤ (3 * (k + 1)) * (17 * S) :=
          Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
      _ = 51 * ((k + 1) * S) := by ring
  have h3 : (3 * k) * (2 * (Cv * (b + 1) + 2) + 1) ≤ 15 * ((k + 1) * (Cv + 4) * S) := by
    have hb : 2 * (Cv * (b + 1) + 2) + 1 ≤ 5 * ((Cv + 4) * S) := by
      have hcv : Cv * (b + 1) ≤ (Cv + 4) * S := Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
      have h4s : 4 ≤ (Cv + 4) * S :=
        (by omega : 4 ≤ Cv + 4).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S))
      omega
    calc (3 * k) * (2 * (Cv * (b + 1) + 2) + 1) ≤ (3 * (k + 1)) * (5 * ((Cv + 4) * S)) :=
          Nat.mul_le_mul (by omega) hb
      _ = 15 * ((k + 1) * (Cv + 4) * S) := by ring
  have h4 : Cv * (b + 1) ≤ (k + 1) * (Cv + 4) * S := by
    have hcv : Cv * (b + 1) ≤ (Cv + 4) * S := Nat.mul_le_mul (by omega) (by dsimp only [S]; omega)
    calc Cv * (b + 1) ≤ (Cv + 4) * S := hcv
      _ ≤ (k + 1) * ((Cv + 4) * S) := Nat.le_mul_of_pos_left _ (by omega)
      _ = (k + 1) * (Cv + 4) * S := by ring
  have h5 : 4 * ((k + 1) * S) ≤ (k + 1) * (Cv + 4) * S := by
    calc 4 * ((k + 1) * S) ≤ (Cv + 4) * ((k + 1) * S) := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * (Cv + 4) * S := by ring
  have h6 : Cmv ≤ Cmv * S := Nat.le_mul_of_pos_right _ (by dsimp only [S]; omega)
  have hexp : (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) * S =
      64 * ((k + 1) * (Cv + 4) * S) + 64 * (Cmv * S) + 64 * S := by ring
  change _ ≤ (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) * S
  rw [hexp]
  have hS : b + QS + 1 = S := rfl
  omega

private lemma length_encLocalEpochBundle_le {k Cv : ℕ} (U : PPSTUnpacked)
    (hU : U.Honest k Cv) (hiA_lt : U.idxA < U.AIdx.length) :
    (encLocalEpochBundle k (ppstLocalBundle k U)).length + 1 ≤
      (64 * (k + 1) * (Cv + 4) + 64 * (Nat.card (MoveVec k) + 8) + 64) *
        (U.b + U.σFrames.length.size + 1) := by
  obtain ⟨_, _, _, _, _, hJv_len, hAv_len, _, hAi_lt⟩ := hU
  set q := U.σFrames.length
  set QS := q.size
  set Cmv := Nat.card (MoveVec k) + 8
  set u := ofBits (fetchAt U.AIdx U.idxA)
  have hu_lt_q : u < q := hAi_lt _ (fetchAt_eq_getElem hiA_lt ▸ List.getElem_mem hiA_lt)
  set sp := scanPosAt k u U.σFrames
  have hsp_inv := scanPos_foldl_inv k U.σFrames u q le_rfl
  rw [List.take_length] at hsp_inv
  have hsp_abs : ∀ head, (sp.savedPos head).natAbs ≤ q := hsp_inv.2.2.2.2.1
  have hJuPi_len : (encPi encIntBin sp.savedPos).length ≤ (k + 1) * (2 * (QS + 1) + 1) := by
    have h := length_encPi_le encIntBin sp.savedPos (bound := QS + 1) fun head => by
      rw [length_encIntBin]
      have := Nat.size_le_size (hsp_abs head)
      omega
    simpa only [Fintype.card_option, Fintype.card_fin] using h
  set prev_u := scanPrevAt k u (fun h => sp.savedPos (some h)) U.σFrames
  have hprov_opt_len (t : ℕ) :
      (encOption encBits (lookupProvider t U.JIdx U.JViews U.AIdx U.AViews)).length ≤
        Cv * (U.b + 1) + 2 := by
    cases hc : lookupProvider t U.JIdx U.JViews U.AIdx U.AViews with
    | none => simp
    | some r =>
      simp only [encOption_some, List.length_cons, encBits_apply]
      rcases lookupProvider_mem_or_nil hc with rfl | hm | hm
      · simp
      · have := hJv_len _ hm
        omega
      · have := hAv_len _ hm
        omega
  have hxW_len : (extractXWin (U.x, U.b, sp.savedPos none)).length ≤ 3 * U.b :=
    List.length_take_le _ _
  have huRaw_len : (fetchAt U.AViews U.idxA).length ≤ Cv * (U.b + 1) := fetchAt_length_le hAv_len
  have hctrl_len : (encOption encBits (ppstLocalBundle k U).ctrlPredOpt).length ≤
      Cv * (U.b + 1) + 2 := by
    change (encOption encBits (if u = 0 then some []
      else lookupProvider (u - 1) U.JIdx U.JViews U.AIdx U.AViews)).length ≤ _
    split_ifs
    · simp
    · exact hprov_opt_len (u - 1)
  have hwork_len : (encPi (encOption encBits) (ppstLocalBundle k U).workPredOpt).length ≤
      (3 * k) * (2 * (Cv * (U.b + 1) + 2) + 1) := by
    have h := length_encPi_le (encOption encBits) (ppstLocalBundle k U).workPredOpt
      (bound := Cv * (U.b + 1) + 2) fun hd => by
        change (encOption encBits (match prev_u hd with
          | none => some []
          | some (u', _) => lookupProvider u' U.JIdx U.JViews U.AIdx U.AViews)).length ≤ _
        cases prev_u hd with
        | none => simp
        | some p' => exact hprov_opt_len p'.1
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] using h
  have hprev_len : (encPi encPrevEntry prev_u).length ≤ (3 * k) * (2 * (2 * QS + 8) + 1) := by
    have h := length_encPi_le encPrevEntry prev_u (bound := 2 * QS + 8) fun hd => by
      cases hpv : prev_u hd with
      | none => simp [encPrevEntry]
      | some p' =>
        have hsz : p'.1.size ≤ QS :=
          Nat.size_le_size (scanPrevAt_lt_length U.σFrames hu_lt_q hd hpv).le
        have hf3 : (encFinite (Fin 3) p'.2).length < 3 := by
          have := length_encFinite_lt p'.2
          have hc : Nat.card (Fin 3) = 3 := by simp
          omega
        simp only [encPrevEntry, encOption_some, List.length_cons, length_encProd,
          encNat_apply, Nat.size_eq_bits_len]
        omega
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] using h
  have hδ_len : (encFinite (MoveVec k) sp.savedMove).length < Cmv :=
    (length_encFinite_lt sp.savedMove).trans_le (by dsimp only [Cmv]; omega)
  have hu_len : (encNat u).length ≤ QS := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hu_lt_q.le
  have hhu : (encLocalEpochBundle k (ppstLocalBundle k U)).length =
      2 * U.b + 1 + (2 * (encPi encIntBin sp.savedPos).length + 1 +
        (2 * (encFinite (MoveVec k) sp.savedMove).length + 1 +
          (2 * (encNat u).length + 1 +
            (2 * (encPi encPrevEntry prev_u).length + 1 +
            (2 * (extractXWin (U.x, U.b, sp.savedPos none)).length + 1 +
              (2 * (fetchAt U.AViews U.idxA).length + 1 +
                (2 * (encOption encBits (ppstLocalBundle k U).ctrlPredOpt).length + 1 +
                  (encPi (encOption encBits) (ppstLocalBundle k U).workPredOpt).length))))))) := by
    rw [encLocalEpochBundle_apply, encLocalEpochBundleFields]
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    rfl
  rw [hhu]
  exact length_encLocalEpochBundle_arith hJuPi_len hδ_len hu_len hprev_len hxW_len huRaw_len
    hctrl_len hwork_len

private lemma ppst_lookupProvider_time_bound {k Cmv dPr dScan Ctot_scan N t : ℕ}
    (U : PPSTUnpacked) (hJl : U.JIdx.length ≤ U.σFrames.length)
    (hAl : U.AIdx.length ≤ U.σFrames.length)
    (hJm : maxWordLen U.JIdx ≤ U.σFrames.length.size)
    (hAm : maxWordLen U.AIdx ≤ U.σFrames.length.size)
    (hqN : U.σFrames.length ≤ N) (hUN : (encPPSTUnpacked U).length = N)
    (ht : t ≤ U.σFrames.length) (hd : dPr ≤ dScan)
    (hC : (Cmv + 16 * (k + 1) + 16) ^ dScan ≤ Ctot_scan) :
    (encProd encNat (encProd (encProd (encList encBits) (encList encBits))
        (encProd (encList encBits) (encList encBits)))
      (t, (U.JIdx, U.JViews), (U.AIdx, U.AViews))).length +
      (U.JIdx.length + U.AIdx.length + 1) *
        (U.JIdx.length.size + U.AIdx.length.size + t.size +
          maxWordLen U.JIdx + maxWordLen U.AIdx + 1) ^ dPr ≤
    16 * N + 16 +
      2 * (Ctot_scan * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan)) := by
  have h1 : (encNat t).length ≤ U.σFrames.length := (length_encNat_le_self t).trans ht
  have hlen : (encProd encNat (encProd (encProd (encList encBits) (encList encBits))
        (encProd (encList encBits) (encList encBits)))
      (t, (U.JIdx, U.JViews), (U.AIdx, U.AViews))).length ≤ 16 * N + 16 := by
    simp only [length_encProd, ← hUN, encPPSTUnpacked_apply] at hqN ⊢
    omega
  have ha : U.JIdx.length.size + U.AIdx.length.size + t.size +
      maxWordLen U.JIdx + maxWordLen U.AIdx + 1 ≤
      (Cmv + 16 * (k + 1) + 16) * (U.σFrames.length.size + 1) := by
    have := Nat.size_le_size hJl
    have := Nat.size_le_size hAl
    have := Nat.size_le_size ht
    nlinarith
  have hp := ppst_scanPow_le (by omega) hd hC ha
  have hmul := Nat.mul_le_mul
    (by omega : U.JIdx.length + U.AIdx.length + 1 ≤ 2 * (U.σFrames.length + 1)) hp
  have heq : 2 * (U.σFrames.length + 1) * (Ctot_scan * (U.σFrames.length.size + 1) ^ dScan) =
      2 * (Ctot_scan * ((U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan)) := by ring
  omega

private lemma ppst_scan_budget_mono {T N q d dScan c Ctot : ℕ}
    (hT : T ≤ c * (N + (q + 1) * (q.size + 1) ^ d)) (hd : d ≤ dScan) (hc : c ≤ Ctot) :
    T ≤ Ctot * (N + (q + 1) * (q.size + 1) ^ dScan) :=
  (hT.trans (Nat.mul_le_mul_left c (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)) N))).trans
    (Nat.mul_le_mul_right _ hc)

private lemma ppstWorkOpts_sum_arith {k N QS S_scan Ctot sumVal : ℕ}
    (h1_scan : 1 ≤ S_scan) (hQS : QS + 1 ≤ S_scan)
    (hsum : sumVal ≤ (3 * k) * (32 * N + 8 * QS + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64)) :
    N + sumVal ≤ 32 * (k + 1) * (Ctot + 32) * (N + S_scan) := by
  have hmul_b : (3 * k) * (32 * N + 8 * QS + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64) ≤
      (3 * (k + 1)) * (32 * N + 8 * S_scan + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64 * S_scan) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 : N ≤ (k + 1) * (N + S_scan) :=
    (Nat.le_add_right N S_scan).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have h2 : 32 * N + 8 * S_scan + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64 * S_scan ≤
      (4 * Ctot + 72) * (N + S_scan) := by
    have : (4 * Ctot + 72) * (N + S_scan) =
        4 * (Ctot * N) + 4 * (Ctot * S_scan) + 72 * N + 72 * S_scan := by ring
    omega
  have hfin : N + 3 * (k + 1) *
      (32 * N + 8 * S_scan + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64 * S_scan) ≤
      32 * (k + 1) * (Ctot + 32) * (N + S_scan) :=
    calc N + 3 * (k + 1) *
          (32 * N + 8 * S_scan + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64 * S_scan)
        ≤ 1 * ((k + 1) * (N + S_scan)) + 3 * (k + 1) * ((4 * Ctot + 72) * (N + S_scan)) := by
          rw [one_mul]
          exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
      _ = (12 * Ctot + 217) * ((k + 1) * (N + S_scan)) := by ring
      _ ≤ (32 * (Ctot + 32)) * ((k + 1) * (N + S_scan)) := Nat.mul_le_mul_right _ (by omega)
      _ = 32 * (k + 1) * (Ctot + 32) * (N + S_scan) := by ring
  omega

private lemma ppst_encPair_prev_len_le {q : ℕ} (U : PPSTUnpacked) (p' : ℕ × Fin 3)
    (hlt : p'.1 < q) :
    (encProd encPPSTUnpacked (encProd encNat (encFinite (Fin 3))) (U, p')).length ≤
      4 * (encPPSTUnpacked U).length + 4 * q.size + 16 := by
  have hsz : (encNat p'.1).length ≤ q.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size hlt.le
  have hf3 : (encFinite (Fin 3) p'.2).length < 3 := by
    have := length_encFinite_lt p'.2
    have hc : Nat.card (Fin 3) = 3 := by simp
    omega
  simp only [length_encProd]
  omega

private lemma ppstWorkOpts_inO (k Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (fun U : PPSTUnpacked => (ppstLocalBundle k U).workPredOpt)
        encPPSTUnpacked (encPi (encOption encBits)) T S ∧
      ∃ (C dScan : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxA < U.AIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan) := by
  let eU := encPPSTUnpacked
  obtain ⟨dPr, hPr⟩ := lookupProvider_inO
  obtain ⟨T_p, S_p, hprev_inO, cP, dP, hTp_le⟩ := ppstScanPrev_inO k Cv
  have htables :=
    ((encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_JViews_inO).prod
      (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_AViews_inO)).mono
    (T' := fun U => (eU U).length) (S' := fun U => (eU U).length) 4
    (fun _ => by dsimp only [eU]; omega) (fun _ => by dsimp only [eU]; omega)
  have hworkOpts_inO := (ComputableInO.pi fun hd : Fin k × Fin 3 =>
    ComputableInO.optionElimWithInput
      (body := fun (U : PPSTUnpacked) (p' : ℕ × Fin 3) =>
        lookupProvider p'.1 U.JIdx U.JViews U.AIdx U.AViews)
      ((ComputableInO.pi_apply encPrevEntry hd).comp_linear hprev_inO)
      (ComputableInO.const (encIn := eU) (encMid := encOption encBits) (some []))
      ((hPr.comp ((ComputableInO.snd eU (encProd encNat (encFinite (Fin 3)))).fst'.prod
        (htables.comp_linear
          (ComputableInO.fst eU (encProd encNat (encFinite (Fin 3))))))).of_enc_eq
            fun _ => rfl)).of_enc_eq
      (g := fun U : PPSTUnpacked => (ppstLocalBundle k U).workPredOpt) fun U => by
        apply congrArg (encPi (encOption encBits))
        funext hd
        simp only [Function.comp_apply, ppstLocalBundle]
        cases scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
          (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
          U.σFrames hd <;> rfl
  refine ⟨_, _, hworkOpts_inO, ?_⟩
  clear hPr hprev_inO htables hworkOpts_inO
  let dScan := max dPr (max dP 2) + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let Ctot := (Cmv + 16 * (k + 1) + 16) ^ dScan + cP + 1
  refine ⟨32 * (k + 1) * (Ctot + 32), dScan, fun U hU hiA_lt => ?_⟩
  have ⟨hJl, hAl, hJm, hAm, _, _, _, _, hAi_lt⟩ := hU
  set N := (eU U).length
  set q := U.σFrames.length
  set QS := q.size
  set S_scan := (q + 1) * (QS + 1) ^ dScan
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos QS))
  have hQS_le_scan : QS + 1 ≤ S_scan :=
    (Nat.le_self_pow (by dsimp only [dScan]; omega) (QS + 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  set u := ofBits (fetchAt U.AIdx U.idxA)
  have hu_lt_q : u < q := hAi_lt _ (fetchAt_eq_getElem hiA_lt ▸ List.getElem_mem hiA_lt)
  have hTp_b : T_p U ≤ Ctot * N + Ctot * S_scan := by
    have h := ppst_scan_budget_mono (dScan := dScan) (Ctot := Ctot)
      (hTp_le U hU hiA_lt) (by dsimp only [dScan]; omega) (by dsimp only [Ctot]; omega)
    simpa only [Nat.mul_add] using h
  set prev_u := scanPrevAt k u (fun h => (scanPosAt k u U.σFrames).savedPos (some h)) U.σFrames
  have hsum_le : ∑ hd : Fin k × Fin 3,
      (2 * T_p U + N +
        (prev_u hd).elim N (fun p' =>
          (encProd eU (encProd encNat (encFinite (Fin 3))) (U, p')).length +
            (encProd eU (encProd encNat (encFinite (Fin 3))) (U, p')).length +
            ((encProd encNat
                (encProd (encProd (encList encBits) (encList encBits))
                  (encProd (encList encBits) (encList encBits)))
                (p'.1, (U.JIdx, U.JViews), (U.AIdx, U.AViews))).length +
              (U.JIdx.length + U.AIdx.length + 1) *
                (U.JIdx.length.size + U.AIdx.length.size + p'.1.size +
                  maxWordLen U.JIdx + maxWordLen U.AIdx + 1) ^ dPr))) ≤
      (3 * k) * (32 * N + 8 * QS + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64) := by
    calc _ ≤ ∑ _hd : Fin k × Fin 3,
          (32 * N + 8 * QS + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64) :=
        Finset.sum_le_sum fun hd _ => by
          cases hpv : prev_u hd with
          | none =>
            simp only [Option.elim_none]
            omega
          | some p' =>
            simp only [Option.elim_some]
            have hlt : p'.1 < q := scanPrevAt_lt_length U.σFrames hu_lt_q hd hpv
            have hprb := ppst_lookupProvider_time_bound (k := k) (Cmv := Cmv) (dPr := dPr)
              (dScan := dScan) (Ctot_scan := Ctot) U hJl hAl hJm hAm hq_le_N rfl hlt.le
              (by dsimp only [dScan]; omega) (by dsimp only [Ctot]; omega)
            have hS_eq : (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan = S_scan :=
              rfl
            rw [hS_eq] at hprb
            have hp'len := ppst_encPair_prev_len_le U p' hlt
            change (encProd eU (encProd encNat (encFinite (Fin 3))) (U, p')).length ≤
              4 * N + 4 * QS + 16 at hp'len
            omega
      _ = (3 * k) * (32 * N + 8 * QS + 2 * (Ctot * N) + 4 * (Ctot * S_scan) + 64) := by
        simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3]
  have hprev_eq : scanPrevAt k (ofBits (fetchAt U.AIdx U.idxA))
      (fun h => (scanPosAt k (ofBits (fetchAt U.AIdx U.idxA)) U.σFrames).savedPos (some h))
      U.σFrames = prev_u := rfl
  simp only [Function.comp_apply, hprev_eq]
  exact ppstWorkOpts_sum_arith h1_scan hQS_le_scan hsum_le

private lemma ppst_extractXWin_time_bound {dXw dLoc : ℕ} (U : PPSTUnpacked) {z : ℤ}
    (hz : z.natAbs ≤ U.σFrames.length) (hd : dXw ≤ dLoc) :
    (encProd encBits (encProd encNat encIntBin) (U.x, U.b, z)).length + U.b +
      (U.b.size + z.natAbs.size + 1) ^ dXw ≤
    8 * (encPPSTUnpacked U).length + 8 * U.σFrames.length.size + 16 + U.b +
      (U.b + U.σFrames.length.size + 1) ^ dLoc := by
  have h1 : U.b.size ≤ U.b := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : z.natAbs.size ≤ U.σFrames.length.size := Nat.size_le_size hz
  have h3 : (U.b.size + z.natAbs.size + 1) ^ dXw ≤ (U.b + U.σFrames.length.size + 1) ^ dLoc :=
    (Nat.pow_le_pow_left (by omega) dXw).trans (Nat.pow_le_pow_right (by omega) hd)
  have hlen : (encProd encBits (encProd encNat encIntBin) (U.x, U.b, z)).length ≤
      8 * (encPPSTUnpacked U).length + 8 * U.σFrames.length.size + 16 := by
    simp only [length_encProd, encBits_apply, length_encIntBin, encPPSTUnpacked_apply]
    omega
  omega

private lemma ppst_budget_64_expand {C1 C2 N S L : ℕ} :
    64 * (C1 + C2 + 64) * (N + S + L) =
      64 * (C1 * N) + 64 * (C1 * S) + 64 * (C1 * L) +
        64 * (C2 * N) + 64 * (C2 * S) + 64 * (C2 * L) +
        4096 * N + 4096 * S + 4096 * L := by
  ring

private lemma ppst_64_mul_le_Mb {k Cv Cmv : ℕ} :
    64 * (Cv + 4) ≤ 64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64 := by
  have h : 64 * (Cv + 4) ≤ 64 * (k + 1) * (Cv + 4) :=
    (Nat.le_mul_of_pos_left (64 * (Cv + 4)) (by omega : 0 < k + 1)).trans_eq (by ring)
  omega

private def ppstCtrlOpt (U : PPSTUnpacked) : Option (List Bool) :=
  if ofBits (fetchAt U.AIdx U.idxA) = 0 then some []
  else lookupProvider (ofBits (fetchAt U.AIdx U.idxA) - 1) U.JIdx U.JViews U.AIdx U.AViews

private lemma ppstCtrlOpt_inO (k Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO ppstCtrlOpt encPPSTUnpacked (encOption encBits) T S ∧
      ∃ (C dScan : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxA < U.AIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan) := by
  let eU := encPPSTUnpacked
  have hzeroNat : ComputableInO (fun n : ℕ => decide (n = 0)) encNat encBool
      (fun n => (encNat n).length) (fun n => (encNat n).length) :=
    ComputableInO.natIsZero' (ComputableInO.of_eq fun _ => rfl)
  obtain ⟨dPr, hPr⟩ := lookupProvider_inO
  obtain ⟨Tsub, Ssub, hTsub, _, hSub⟩ :=
    (show ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat by polytime).exists_computableInO
  obtain ⟨cSub, dSub, hTsub_le⟩ := hTsub.exists_le
  have hu_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_idxA_inO))
  have htables :=
    ((encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_JViews_inO).prod
      (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_AViews_inO)).mono
    (T' := fun U => (eU U).length) (S' := fun U => (eU U).length) 4
    (fun _ => by dsimp only [eU]; omega) (fun _ => by dsimp only [eU]; omega)
  have hctrl_inO : ComputableInO ppstCtrlOpt eU (encOption encBits) _ _ :=
    ((hzeroNat.comp_linear hu_inO).ite
      (ComputableInO.const (encIn := eU) (encMid := encOption encBits) (some []))
      (hPr.comp ((hSub.comp hu_inO).prod htables))).of_enc_eq fun U => by
        simp only [Function.comp_apply, ppstCtrlOpt]
        by_cases h0 : ofBits (fetchAt U.AIdx U.idxA) = 0 <;> simp [h0]
  refine ⟨_, _, hctrl_inO, ?_⟩
  clear hzeroNat hPr hSub hTsub hu_inO htables hctrl_inO
  let dScan := max dPr (max dSub 2) + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let Ctot := (Cmv + 16 * (k + 1) + 16) ^ dScan + cSub + 1
  refine ⟨32 * (Ctot + 32), dScan, fun U hU hiA_lt => ?_⟩
  have ⟨hJl, hAl, hJm, hAm, _, _, _, _, hAi_lt⟩ := hU
  set N := (eU U).length
  set q := U.σFrames.length
  set S_scan := (q + 1) * (q.size + 1) ^ dScan
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos _))
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hpair_Ai : ((encProd (encList encBits) encNat) (U.AIdx, U.idxA)).length ≤ 4 * N + 1 :=
    ppst_pair_list_idx_len_le (encPPSTUnpacked_AIdx_length_le U)
      (hiA_lt.le.trans (hAl.trans hq_le_N))
  set u := ofBits (fetchAt U.AIdx U.idxA)
  have hu_lt_q : u < q := hAi_lt _ (fetchAt_eq_getElem hiA_lt ▸ List.getElem_mem hiA_lt)
  have hsub_le : Tsub u ≤ Ctot * S_scan :=
    ppst_sub_poly_bound (hTsub_le u) hu_lt_q.le (by dsimp only [dScan]; omega)
      (by dsimp only [Ctot]; omega)
  have hPr_u1 : (encProd encNat (encProd (encProd (encList encBits) (encList encBits))
        (encProd (encList encBits) (encList encBits)))
      (u - 1, (U.JIdx, U.JViews), (U.AIdx, U.AViews))).length +
      (U.JIdx.length + U.AIdx.length + 1) *
        (U.JIdx.length.size + U.AIdx.length.size + (u - 1).size +
          maxWordLen U.JIdx + maxWordLen U.AIdx + 1) ^ dPr ≤
      16 * N + 16 + 2 * (Ctot * S_scan) :=
    ppst_lookupProvider_time_bound (k := k) (Cmv := Cmv) (dPr := dPr) (dScan := dScan)
      (Ctot_scan := Ctot) U hJl hAl hJm hAm hq_le_N rfl ((Nat.sub_le u 1).trans hu_lt_q.le)
      (by dsimp only [dScan]; omega) (by dsimp only [Ctot]; omega)
  have hexp : 32 * (Ctot + 32) * (N + S_scan) =
      32 * (Ctot * N) + 32 * (Ctot * S_scan) + 1024 * N + 1024 * S_scan := by ring
  have hu_eq : ofBits (fetchAt U.AIdx U.idxA) = u := rfl
  simp only [Function.comp_apply, hu_eq]
  by_cases hu0 : u = 0
  · simp only [decide_eq_true hu0, ↓reduceIte]
    omega
  · simp only [decide_eq_false hu0, Bool.false_eq_true, ↓reduceIte]
    omega

private lemma ppstLocalBundle_inO (k Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (ppstLocalBundle k) encPPSTUnpacked (encLocalEpochBundle k) T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxA < U.AIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  let eU := encPPSTUnpacked
  obtain ⟨dPos, hPos⟩ := scanPosAt_inO k
  obtain ⟨T_p, S_p, hprev_inO, cP, dP, hTp_le⟩ := ppstScanPrev_inO k Cv
  obtain ⟨T_w, S_w, hworkOpts_inO, cW, dW, hTw_le⟩ := ppstWorkOpts_inO k Cv
  obtain ⟨T_c, S_c, hctrlOpt_inO, cC, dC, hTc_le⟩ := ppstCtrlOpt_inO k Cv
  obtain ⟨dXw, hXw⟩ := extractXWin_inO
  have hu_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_idxA_inO))
  have huRaw_inO := fetchAt_inO.comp (encPPSTUnpacked_AViews_inO.prod encPPSTUnpacked_idxA_inO)
  have hsp_inO := hPos.comp (hu_inO.prod encPPSTUnpacked_σFrames_inO)
  have hJu_inO := (encScanPosState_savedPos_inO k).comp_linear hsp_inO
  have hδu_inO := (encScanPosState_savedMove_inO k).comp_linear hsp_inO
  have hxWin_inO := hXw.comp (encPPSTUnpacked_x_inO.prod
    (encPPSTUnpacked_b_inO.prod ((ComputableInO.pi_apply encIntBin none).comp_linear hJu_inO)))
  have hbundle_inO := (encLocalEpochBundle_mk_inO k
    (ComputableInO.natToUnary.comp encPPSTUnpacked_b_inO) hJu_inO hδu_inO hu_inO hprev_inO
    hxWin_inO huRaw_inO hctrlOpt_inO hworkOpts_inO).of_enc_eq (g := ppstLocalBundle k) fun _ => rfl
  refine ⟨_, _, hbundle_inO, ?_⟩
  clear hPos hprev_inO hworkOpts_inO hctrlOpt_inO hXw hu_inO huRaw_inO hsp_inO hJu_inO hδu_inO
    hxWin_inO hbundle_inO
  let dScan := max dPos (max dP (max dW (max dC 2))) + 1
  let dLoc := max dXw 2 + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let Ctot_scan := (Cmv + 16 * (k + 1) + 16) ^ dScan + cP + cW + cC + 1
  refine ⟨64 * (Ctot_scan + 0 + 64), dScan, dLoc, fun U hU hiA_lt' => ?_⟩
  have ⟨_, hAl, _, _, hσm, _, _, _, hAi_lt⟩ := hU
  set N := (eU U).length
  set q := U.σFrames.length
  set QS := q.size
  set S_scan := (q + 1) * (QS + 1) ^ dScan
  set S_loc := (U.b + QS + 1) ^ dLoc
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos QS))
  have hQS_le_scan : QS + 1 ≤ S_scan :=
    (Nat.le_self_pow (by dsimp only [dScan]; omega) (QS + 1)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hiA_le_N : U.idxA ≤ N := hiA_lt'.le.trans (hAl.trans hq_le_N)
  have hb_le_loc : U.b + 1 ≤ S_loc :=
    (by omega : U.b + 1 ≤ U.b + QS + 1).trans (Nat.le_self_pow (by dsimp only [dLoc]; omega) _)
  have hpair_Ai : ((encProd (encList encBits) encNat) (U.AIdx, U.idxA)).length ≤ 4 * N + 1 :=
    ppst_pair_list_idx_len_le (encPPSTUnpacked_AIdx_length_le U) hiA_le_N
  have hpair_Av : ((encProd (encList encBits) encNat) (U.AViews, U.idxA)).length ≤ 4 * N + 1 :=
    ppst_pair_list_idx_len_le (encPPSTUnpacked_AViews_length_le U) hiA_le_N
  set u := ofBits (fetchAt U.AIdx U.idxA)
  have hu_lt_q : u < q := hAi_lt _ (fetchAt_eq_getElem hiA_lt' ▸ List.getElem_mem hiA_lt')
  have hTp_b : T_p U ≤ Ctot_scan * N + Ctot_scan * S_scan := by
    simpa only [Nat.mul_add] using ppst_scan_budget_mono (dScan := dScan) (Ctot := Ctot_scan)
      (hTp_le U hU hiA_lt') (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
  have hTw_b : T_w U ≤ Ctot_scan * N + Ctot_scan * S_scan := by
    simpa only [Nat.mul_add] using ppst_scan_budget_mono (dScan := dScan) (Ctot := Ctot_scan)
      (hTw_le U hU hiA_lt') (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
  have hTc_b : T_c U ≤ Ctot_scan * N + Ctot_scan * S_scan := by
    simpa only [Nat.mul_add] using ppst_scan_budget_mono (dScan := dScan) (Ctot := Ctot_scan)
      (hTc_le U hU hiA_lt') (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
  set sp := scanPosAt k u U.σFrames
  have hsp_inv := scanPos_foldl_inv k U.σFrames u q le_rfl
  rw [List.take_length] at hsp_inv
  have hPos_b : ((encProd encNat (encList encBits)) (u, U.σFrames)).length +
      (q + 1) * (QS + u.size + maxWordLen U.σFrames + 1) ^ dPos ≤
      8 * N + 8 + Ctot_scan * S_scan :=
    ppst_scanPos_time_bound (k := k) (Cmv := Cmv) (dPos := dPos) (dScan := dScan)
      (Ctot_scan := Ctot_scan) U hu_lt_q (hσm.trans (by dsimp only [Cmv]; omega))
      (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
  have hXw_b : (encProd encBits (encProd encNat encIntBin) (U.x, U.b, sp.savedPos none)).length +
      U.b + (U.b.size + (sp.savedPos none).natAbs.size + 1) ^ dXw ≤
      8 * N + 8 * QS + 16 + U.b + S_loc :=
    ppst_extractXWin_time_bound (dXw := dXw) (dLoc := dLoc) U (hsp_inv.2.2.2.2.1 none)
      (by dsimp only [dLoc]; omega)
  have hexp := ppst_budget_64_expand (C1 := Ctot_scan) (C2 := 0) (N := N) (S := S_scan) (L := S_loc)
  have hu_eq : ofBits (fetchAt U.AIdx U.idxA) = u := rfl
  have hsp_eq : scanPosAt k u U.σFrames = sp := rfl
  simp only [Function.comp_apply, hu_eq, hsp_eq]
  omega

private lemma ppstLocal_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (fun U : PPSTUnpacked => checkLocalEpoch M (ppstLocalBundle k U))
        encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxA < U.AIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  obtain ⟨Tb, Sb, hbundle, cB, dSB, dLB, hTb_le⟩ := ppstLocalBundle_inO k Cv
  obtain ⟨Tloc, Sloc, hTloc, _, hLoc⟩ :=
    (computableInPolyTime_checkLocalEpoch M).exists_computableInO
  obtain ⟨cLoc, dLoc0, hTloc_le⟩ := hTloc.exists_le
  refine ⟨_, _, hLoc.comp hbundle, ?_⟩
  let dLoc := max dLB dLoc0 + 1
  let M_b := 64 * (k + 1) * (Cv + 4) + 64 * (Nat.card (MoveVec k) + 8) + 64
  refine ⟨cB + cLoc * M_b ^ dLoc + 1, dSB, dLoc, fun U hU hiA => ?_⟩
  have hB_len := length_encLocalEpochBundle_le U hU hiA
  have hLoc_b : Tloc (ppstLocalBundle k U) ≤
      (cLoc * M_b ^ dLoc) * (U.b + U.σFrames.length.size + 1) ^ dLoc :=
    ppst_local_poly_bound (d := dLoc0) (dLoc := dLoc) (M := M_b)
      ((hTloc_le _).trans (Nat.mul_le_mul_left cLoc (Nat.pow_le_pow_left hB_len dLoc0)))
      (by dsimp only [M_b]; omega) (Nat.succ_pos _) (by dsimp only [dLoc]; omega) le_rfl
  have hTb' : Tb U ≤ cB * ((encPPSTUnpacked U).length +
      (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dSB +
      (U.b + U.σFrames.length.size + 1) ^ dLoc) :=
    (hTb_le U hU hiA).trans (Nat.mul_le_mul_left cB (Nat.add_le_add_left
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [dLoc]; omega)) _))
  have hLoc_b' : Tloc (ppstLocalBundle k U) ≤
      (cLoc * M_b ^ dLoc) * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dSB +
        (U.b + U.σFrames.length.size + 1) ^ dLoc) :=
    hLoc_b.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  omega

private lemma ppst_guarded_inO {P : PPSTUnpacked → Prop}
    {g1 g2 body : PPSTUnpacked → Bool} {T1 S1 T2 S2 Tb Sb : PPSTUnpacked → ℕ}
    {K1 K2 cb dS dL : ℕ}
    (hg1 : ComputableInO g1 encPPSTUnpacked encBool T1 S1)
    (hg2 : ComputableInO g2 encPPSTUnpacked encBool T2 S2)
    (hbody : ComputableInO body encPPSTUnpacked encBool Tb Sb)
    (hT1 : ∀ U, P U → T1 U ≤ K1 * (encPPSTUnpacked U).length + K1)
    (hT2 : ∀ U, P U → g1 U = true → T2 U ≤ K2 * (encPPSTUnpacked U).length + K2)
    (hTb : ∀ U, P U → g1 U = true → g2 U = true →
      Tb U ≤ cb * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dS +
        (U.b + U.σFrames.length.size + 1) ^ dL)) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (fun U => if !g1 U then true else if !g2 U then false else body U)
        encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U, P U →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  have hinner := hg2.not'.ite (ComputableInO.const false) hbody
  have hcomp := hg1.not'.ite (ComputableInO.const true) hinner
  refine ⟨_, _, hcomp, cb + 2 * K1 + 2 * K2 + 4, dS, dL, fun U hP => ?_⟩
  set N := (encPPSTUnpacked U).length
  set S_all := N + (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dS +
    (U.b + U.σFrames.length.size + 1) ^ dL
  have h1_all : 1 ≤ S_all := by
    have : 1 ≤ (U.b + U.σFrames.length.size + 1) ^ dL := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [S_all]
    omega
  have hN_le : N ≤ S_all := by dsimp only [S_all]; omega
  have h1 : T1 U ≤ K1 * N + K1 := hT1 U hP
  have hdist : (cb + 2 * K1 + 2 * K2 + 4) * S_all =
      cb * S_all + 2 * K1 * S_all + 2 * K2 * S_all + 4 * S_all := by ring
  change T1 U + (if (!g1 U) = true then N else T2 U + (if (!g2 U) = true then N else Tb U)) ≤
    (cb + 2 * K1 + 2 * K2 + 4) * S_all
  rw [hdist]
  cases hg1U : g1 U
  · simp only [Bool.not_false, ↓reduceIte]
    nlinarith
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h2 : T2 U ≤ K2 * N + K2 := hT2 U hP hg1U
    cases hg2U : g2 U
    · simp only [Bool.not_false, ↓reduceIte]
      nlinarith
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hb : Tb U ≤ cb * S_all := hTb U hP hg1U hg2U
      nlinarith

private noncomputable def ppstStep5 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxA < U.AIdx.length) then true
  else if !(ofBits (fetchAt U.AIdx U.idxA) ≤ ofBits (fetchAt U.JIdx U.idxJ)) then false
  else checkLocalEpoch M (ppstLocalBundle k U)

private lemma ppstStep5_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (ppstStep5 M) encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxJ < U.JIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  have hAlen := listLenNat_inO.comp_linear encPPSTUnpacked_AIdx_inO
  obtain ⟨Tloc', Sloc', hlocal_inO, cL', dSL', dLL', hTloc'_le⟩ := ppstLocal_inO M Cv
  have hv_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_idxJ_inO))
  have hu_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_idxA_inO))
  have hg1 := (ComputableInO.of_linear ComputableInDegree.natLt).comp_linear
    (encPPSTUnpacked_idxA_inO.prod hAlen)
  have hg2 := (ComputableInO.of_linear ComputableInDegree.natLe).comp_linear (hu_inO.prod hv_inO)
  obtain ⟨T, S, hcomp, C, dS, dL, hle⟩ := ppst_guarded_inO
    (P := fun U => U.Honest k Cv ∧ U.idxJ < U.JIdx.length)
    (K1 := 16) (K2 := 32) hg1 hg2 hlocal_inO
    (fun _ => by omega)
    (fun U ⟨hU, hiJ_lt⟩ hiA_t => by
      have ⟨hJl, hAl, _, _, _, _, _, _, _⟩ := hU
      have hq_le_N : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
        (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
      have hiA_lt : U.idxA < U.AIdx.length := of_decide_eq_true hiA_t
      have hpJ := ppst_pair_list_idx_len_le (encPPSTUnpacked_JIdx_length_le U)
        (hiJ_lt.le.trans (hJl.trans hq_le_N))
      have hpA := ppst_pair_list_idx_len_le (encPPSTUnpacked_AIdx_length_le U)
        (hiA_lt.le.trans (hAl.trans hq_le_N))
      dsimp only at hpJ hpA ⊢
      omega)
    (fun U ⟨hU, _⟩ hiA_t _ => hTloc'_le U hU (of_decide_eq_true hiA_t))
  exact ⟨T, S, hcomp.of_enc_eq fun _ => rfl, C, dS, dL, fun U hU hiJ => hle U ⟨hU, hiJ⟩⟩

private noncomputable def ppstStep4 {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  (lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews).elim false fun vARaw =>
    if !(vARaw = fetchAt U.JViews U.idxJ) then false else ppstStep5 M U

private lemma lookupInTable_entry_bounds {target B : ℕ} {idx views : List (List Bool)}
    {U : PPSTUnpacked} {raw : List Bool}
    (h : lookupInTable target idx views = some raw)
    (hviews_len : (encList encBits views).length ≤ (encPPSTUnpacked U).length)
    (hviews_B : ∀ w ∈ views, w.length ≤ B) :
    raw.length ≤ B ∧ (encProd encPPSTUnpacked encBits (U, raw)).length ≤
      3 * (encPPSTUnpacked U).length + 1 := by
  have hN : raw.length ≤ (encPPSTUnpacked U).length := by
    rcases lookupInTable_mem_or_nil h with rfl | hmem
    · simp
    · exact (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
        views raw hmem).trans hviews_len
  refine ⟨?_, ?_⟩
  · rcases lookupInTable_mem_or_nil h with rfl | hmem
    · simp
    · exact hviews_B raw hmem
  · simp only [length_encProd, encBits_apply]
    omega

private lemma ppst_eqWords_local_bound {Cv b QS M_b dLoc Ctot_loc : ℕ} {a w : List Bool}
    (ha : a.length ≤ Cv * (b + 1)) (hw : w.length ≤ Cv * (b + 1))
    (hM : 2 * Cv + 4 ≤ M_b) (hd : 2 ≤ dLoc) (hC : M_b ^ dLoc ≤ Ctot_loc) :
    (a.length + 1) * (a.length + w.length + 1) ≤ Ctot_loc * (b + QS + 1) ^ dLoc :=
  ppst_local_poly_bound (c := 1) (d := 2) (dLoc := dLoc) (M := M_b) (S := b + QS + 1)
    (by rw [one_mul, sq]; exact Nat.mul_le_mul (by nlinarith) (by nlinarith))
    (by omega) (by omega) hd (by simpa only [one_mul] using hC)

private lemma ppstStep4_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (ppstStep4 M) encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv → U.idxJ < U.JIdx.length →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  let eU := encPPSTUnpacked
  obtain ⟨dLk, hLk⟩ := lookupInTable_inO
  obtain ⟨T5, S5, hstep5, c5, dS5, dL5, hT5_le⟩ := ppstStep5_inO M Cv
  have hv_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_idxJ_inO))
  have hvJ_inO := fetchAt_inO.comp (encPPSTUnpacked_JViews_inO.prod encPPSTUnpacked_idxJ_inO)
  have hLkA_inO := hLk.comp
    (hv_inO.prod (encPPSTUnpacked_AIdx_inO.prod encPPSTUnpacked_AViews_inO))
  have heqRaw_inO := (ComputableInO.eqWords.comp
    ((ComputableInO.snd eU encBits).prod (hvJ_inO.comp (ComputableInO.fst eU encBits)))).not'
  let body4 (U : PPSTUnpacked) (vARaw : List Bool) : Bool :=
    if !(vARaw = fetchAt U.JViews U.idxJ) then false else ppstStep5 M U
  have hstep4 : ComputableInO (ppstStep4 M) eU encBool _ _ :=
    (ComputableInO.optionElimWithInput (body := body4) hLkA_inO (ComputableInO.const false)
      ((heqRaw_inO.ite (ComputableInO.const false)
        (hstep5.comp (ComputableInO.fst eU encBits))).of_enc_eq
          (g := fun q : PPSTUnpacked × List Bool => body4 q.1 q.2) fun _ => rfl)).of_enc_eq
      fun _ => rfl
  refine ⟨_, _, hstep4, ?_⟩
  clear hLk hstep5 hv_inO hvJ_inO hLkA_inO heqRaw_inO hstep4 body4
  let dScan := max dLk (max dS5 2) + 1
  let dLoc := max dL5 2 + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let M_b := 64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64
  let Ctot_scan := (Cmv + 16 * (k + 1) + 16) ^ dScan + c5 + 1
  let Ctot_loc := M_b ^ dLoc + c5 + 256
  refine ⟨64 * (Ctot_scan + Ctot_loc + 64), dScan, dLoc, fun U hU hiJ_lt' => ?_⟩
  have ⟨hJl, hAl, _, hAm, _, hJv_len, hAv_len, hJi_lt, _⟩ := hU
  set N := (eU U).length
  set q := U.σFrames.length
  set QS := q.size
  set S_scan := (q + 1) * (QS + 1) ^ dScan
  set S_loc := (U.b + QS + 1) ^ dLoc
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos QS))
  have h1_loc : 1 ≤ S_loc := Nat.pow_pos (by omega)
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hiJ_le_N : U.idxJ ≤ N := hiJ_lt'.le.trans (hJl.trans hq_le_N)
  have hpair_Ji : ((encProd (encList encBits) encNat) (U.JIdx, U.idxJ)).length ≤ 4 * N + 1 :=
    ppst_pair_list_idx_len_le (encPPSTUnpacked_JIdx_length_le U) hiJ_le_N
  set v := ofBits (fetchAt U.JIdx U.idxJ)
  have hv_lt_q : v < q := hJi_lt _ (fetchAt_eq_getElem hiJ_lt' ▸ List.getElem_mem hiJ_lt')
  have hLkA_b : ((encProd encNat (encProd (encList encBits) (encList encBits)))
        (v, U.AIdx, U.AViews)).length +
      (U.AIdx.length + 1) * (U.AIdx.length.size + v.size + maxWordLen U.AIdx + 1) ^ dLk ≤
      8 * N + 8 + Ctot_scan * S_scan :=
    ppst_lookupTable_time_bound (k := k) (Cmv := Cmv) (dLk := dLk) (dScan := dScan)
      (Ctot_scan := Ctot_scan) hAl hv_lt_q.le hAm hq_le_N (encPPSTUnpacked_AIdx_length_le U)
      (encPPSTUnpacked_AViews_length_le U) (by dsimp only [dScan]; omega)
      (by dsimp only [Ctot_scan]; omega)
  have hCv_M : 2 * Cv + 4 ≤ M_b := by
    have := ppst_64_mul_le_Mb (k := k) (Cv := Cv) (Cmv := Cmv)
    dsimp only [M_b]
    omega
  have hexp := ppst_budget_64_expand (C1 := Ctot_scan) (C2 := Ctot_loc)
    (N := N) (S := S_scan) (L := S_loc)
  have hv_eq : ofBits (fetchAt U.JIdx U.idxJ) = v := rfl
  simp only [Function.comp_apply, hv_eq]
  cases hvA : lookupInTable v U.AIdx U.AViews with
  | none =>
    simp only [Option.elim_none]
    omega
  | some vARaw =>
    simp only [Option.elim_some]
    obtain ⟨hvARaw_len, hpair_vA⟩ :=
      lookupInTable_entry_bounds hvA (encPPSTUnpacked_AViews_length_le U) hAv_len
    change ((encProd eU encBits) (U, vARaw)).length ≤ 3 * N + 1 at hpair_vA
    have hvJ_len : (fetchAt U.JViews U.idxJ).length ≤ Cv * (U.b + 1) := fetchAt_length_le hJv_len
    have hpair_Jv : ((encProd (encList encBits) encNat) (U.JViews, U.idxJ)).length ≤ 4 * N + 1 :=
      ppst_pair_list_idx_len_le (encPPSTUnpacked_JViews_length_le U) hiJ_le_N
    have heqW1 : (vARaw.length + 1) * (vARaw.length + (fetchAt U.JViews U.idxJ).length + 1) ≤
        Ctot_loc * S_loc :=
      ppst_eqWords_local_bound (QS := QS) (M_b := M_b) (dLoc := dLoc) (Ctot_loc := Ctot_loc)
        hvARaw_len hvJ_len hCv_M (by dsimp only [dLoc]; omega) (by dsimp only [Ctot_loc]; omega)
    have heqW2 : ((fetchAt U.JViews U.idxJ).length + 1) *
        ((fetchAt U.JViews U.idxJ).length + (fetchAt U.JViews U.idxJ).length + 1) ≤
        Ctot_loc * S_loc :=
      ppst_eqWords_local_bound (QS := QS) (M_b := M_b) (dLoc := dLoc) (Ctot_loc := Ctot_loc)
        hvJ_len hvJ_len hCv_M (by dsimp only [dLoc]; omega) (by dsimp only [Ctot_loc]; omega)
    have hN_eU : (encPPSTUnpacked U).length = N := rfl
    by_cases heqRaw_c : vARaw = fetchAt U.JViews U.idxJ
    · simp only [heqRaw_c, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN_eU]
      have hpair_JvA : (encProd eU encBits (U, fetchAt U.JViews U.idxJ)).length ≤ 3 * N + 1 := by
        rwa [← heqRaw_c]
      have hT5_b : T5 U ≤ Ctot_scan * N + Ctot_scan * S_scan + Ctot_loc * S_loc :=
        ppst_sub_budget_le (dScan := dScan) (dLoc := dLoc) (Ctot_scan := Ctot_scan)
          (Ctot_loc := Ctot_loc) (hT5_le U hU hiJ_lt') (by dsimp only [dScan]; omega)
          (by dsimp only [dLoc]; omega) (by dsimp only [Ctot_scan]; omega)
          (by dsimp only [Ctot_loc]; omega)
      omega
    · simp only [heqRaw_c, decide_false, Bool.not_false, ↓reduceIte, hN_eU]
      omega

private noncomputable def ppstChallenge {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) : Bool :=
  if !(U.idxJ < U.JIdx.length) then true
  else if !(ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) then false
  else ppstStep4 M U

private lemma ppstChallenge_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (ppstChallenge M) encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  have hq := listLenNat_inO.comp_linear encPPSTUnpacked_σFrames_inO
  have hJlen := listLenNat_inO.comp_linear encPPSTUnpacked_JIdx_inO
  obtain ⟨T4, S4, hstep4, c4, dS4, dL4, hT4_le⟩ := ppstStep4_inO M Cv
  have hv_inO := ComputableInO.bitsToNat.comp_linear
    (fetchAt_inO.comp (encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_idxJ_inO))
  have hg1 := (ComputableInO.of_linear ComputableInDegree.natLt).comp_linear
    (encPPSTUnpacked_idxJ_inO.prod hJlen)
  have hg2 := (ComputableInO.of_linear ComputableInDegree.natLt).comp_linear (hv_inO.prod hq)
  obtain ⟨T, S, hcomp, C, dS, dL, hle⟩ := ppst_guarded_inO
    (P := fun U => U.Honest k Cv) (K1 := 16) (K2 := 32) hg1 hg2 hstep4
    (fun _ => by omega)
    (fun U hU hiJ_t => by
      have ⟨hJl, _, _, _, _, _, _, _, _⟩ := hU
      have hq_le_N : U.σFrames.length ≤ (encPPSTUnpacked U).length :=
        (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
      have hiJ_lt : U.idxJ < U.JIdx.length := of_decide_eq_true hiJ_t
      have hpJ := ppst_pair_list_idx_len_le (encPPSTUnpacked_JIdx_length_le U)
        (hiJ_lt.le.trans (hJl.trans hq_le_N))
      dsimp only at hpJ ⊢
      omega)
    (fun U hU hiJ_t _ => hT4_le U hU (of_decide_eq_true hiJ_t))
  exact ⟨T, S, hcomp.of_enc_eq fun _ => rfl, C, dS, dL, hle⟩

private lemma ppstCore_eq_challenge {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (U : PPSTUnpacked) :
    ppstCore M U =
      if U.b = 0 then false
      else if U.σFrames.length = 0 then false
      else (lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews).elim false fun lastRaw =>
        if !checkAcceptRaw k State lastRaw then false else ppstChallenge M U := by
  dsimp only [ppstCore, ppstChallenge, ppstStep4, ppstStep5]
  by_cases hb : U.b = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]
    by_cases hq0 : U.σFrames.length = 0
    · simp [hq0]
    · simp only [hq0, ↓reduceIte]
      cases lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews with
      | none => rfl
      | some lastRaw =>
        simp only [Option.elim_some]
        by_cases hacc : checkAcceptRaw k State lastRaw = true
        · simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hiJ : U.idxJ < U.JIdx.length
          · simp only [hiJ, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length
            · simp only [hv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews <;> rfl
            · simp [hv]
          · simp [hiJ]
        · simp [Bool.eq_false_iff.mpr hacc]

private lemma ppst_lastRaw_poly_bound {k Cv Cmv b QS dAcc dLoc cAcc Ctot_loc : ℕ}
    {lastRaw : List Bool} {Tacc : List Bool → ℕ}
    (hTacc : Tacc lastRaw ≤ cAcc * (lastRaw.length + 1) ^ dAcc)
    (hlast_len : lastRaw.length ≤ Cv * (b + 1)) (hd : dAcc ≤ dLoc)
    (hC : cAcc * (64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64) ^ dLoc ≤ Ctot_loc) :
    Tacc lastRaw ≤ Ctot_loc * (b + QS + 1) ^ dLoc := by
  let M_b := 64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64
  have h64 : 64 * (Cv + 4) ≤ M_b := ppst_64_mul_le_Mb
  have hlast_M : lastRaw.length + 1 ≤ M_b * (b + QS + 1) :=
    (by nlinarith : lastRaw.length + 1 ≤ (Cv + 4) * (b + 1)).trans
      (Nat.mul_le_mul (by omega) (by omega))
  exact ppst_local_poly_bound (d := dAcc) (dLoc := dLoc) (M := M_b) (Ctot_loc := Ctot_loc)
    (hTacc.trans (Nat.mul_le_mul_left cAcc (Nat.pow_le_pow_left hlast_M dAcc)))
    (by dsimp only [M_b]; omega) (by omega) hd hC

/-- `ComputableInO` certificate for `ppstCore M`, with an explicit honest-witness time bound that
depends on `U.idxJ` and `U.idxA` only linearly through `(encPPSTUnpacked U).length`. -/
private lemma ppstCore_inO {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (Cv : ℕ) :
    ∃ (T S : PPSTUnpacked → ℕ),
      ComputableInO (ppstCore M) encPPSTUnpacked encBool T S ∧
      ∃ (C dScan dLoc : ℕ), ∀ U : PPSTUnpacked, U.Honest k Cv →
        T U ≤ C * ((encPPSTUnpacked U).length +
          (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
          (U.b + U.σFrames.length.size + 1) ^ dLoc) := by
  let eU := encPPSTUnpacked
  have hq := listLenNat_inO.comp_linear encPPSTUnpacked_σFrames_inO
  have hzeroNat := ComputableInO.natIsZero' (ComputableInO.of_eq (encIn := encNat) fun _ => rfl)
  obtain ⟨dLk, hLk⟩ := lookupInTable_inO
  obtain ⟨Tacc, Sacc, hTacc, _, hAcc⟩ :=
    (computableInPolyTime_checkAcceptRaw k State).exists_computableInO
  obtain ⟨cAcc, dAcc, hTacc_le⟩ := hTacc.exists_le
  obtain ⟨Tch, Sch, hch_inO, cCh, dSCh, dLCh, hTch_le⟩ := ppstChallenge_inO M Cv
  obtain ⟨Tsub, Ssub, hTsub, _, hSub⟩ :=
    (show ComputableInPolyTime (fun n : ℕ => n - 1) encNat encNat by polytime).exists_computableInO
  obtain ⟨cSub, dSub, hTsub_le⟩ := hTsub.exists_le
  have hLkLast_inO := hLk.comp
    ((hSub.comp hq).prod (encPPSTUnpacked_JIdx_inO.prod encPPSTUnpacked_JViews_inO))
  let body1 (U : PPSTUnpacked) (lastRaw : List Bool) : Bool :=
    if !checkAcceptRaw k State lastRaw then false else ppstChallenge M U
  have hstep1 := ComputableInO.optionElimWithInput (body := body1) hLkLast_inO
    (ComputableInO.const false)
    (((hAcc.comp (ComputableInO.snd eU encBits)).not'.ite (ComputableInO.const false)
      (hch_inO.comp (ComputableInO.fst eU encBits))).of_enc_eq
        (g := fun q : PPSTUnpacked × List Bool => body1 q.1 q.2) fun _ => rfl)
  have hfull_eq : ComputableInO (ppstCore M) eU encBool _ _ :=
    ((hzeroNat.comp_linear encPPSTUnpacked_b_inO).ite (ComputableInO.const false)
      ((hzeroNat.comp_linear hq).ite (ComputableInO.const false) hstep1)).of_enc_eq fun U => by
        rw [ppstCore_eq_challenge M U]
        simp only [Function.comp_apply, decide_eq_true_eq, body1]
  refine ⟨_, _, hfull_eq, ?_⟩
  clear hLk hAcc hch_inO hSub hLkLast_inO hstep1 hfull_eq hzeroNat hq hTacc hTsub body1
  let dScan := max dLk (max dSub (max dSCh 2)) + 1
  let dLoc := max dAcc (max dLCh 2) + 1
  let Cmv := Nat.card (MoveVec k) + 8
  let M_b := 64 * (k + 1) * (Cv + 4) + 64 * Cmv + 64
  let Ctot_scan := (Cmv + 16 * (k + 1) + 16) ^ dScan + cCh + cSub + 1
  let Ctot_loc := cAcc * M_b ^ dLoc + cCh + 256
  refine ⟨64 * (Ctot_scan + Ctot_loc + 64), dScan, dLoc, fun U hU => ?_⟩
  have ⟨hJl, _, hJm, _, _, hJv_len, _, _, _⟩ := hU
  set N := (eU U).length
  set q := U.σFrames.length
  set QS := q.size
  set S_scan := (q + 1) * (QS + 1) ^ dScan
  set S_loc := (U.b + QS + 1) ^ dLoc
  have h1_scan : 1 ≤ S_scan := Nat.mul_pos (Nat.succ_pos q) (Nat.pow_pos (Nat.succ_pos QS))
  have h1_loc : 1 ≤ S_loc := Nat.pow_pos (by omega)
  have hq_le_N : q ≤ N :=
    (length_le_length_encList encBits U.σFrames).trans (encPPSTUnpacked_σFrames_length_le U)
  have hsub_q : Tsub q ≤ Ctot_scan * S_scan :=
    ppst_sub_poly_bound (dScan := dScan) (Ctot_loc := Ctot_scan) (hTsub_le q) le_rfl
      (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
  have hexp := ppst_budget_64_expand (C1 := Ctot_scan) (C2 := Ctot_loc)
    (N := N) (S := S_scan) (L := S_loc)
  have hq_eq : U.σFrames.length = q := rfl
  simp only [Function.comp_apply, hq_eq]
  by_cases hb0_c : U.b = 0
  · simp only [hb0_c, decide_true, ↓reduceIte]
    omega
  · simp only [hb0_c, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hq0_c : q = 0
    · simp only [hq0_c, decide_true, ↓reduceIte]
      omega
    · simp only [hq0_c, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hLkLast_b : ((encProd encNat (encProd (encList encBits) (encList encBits)))
            (q - 1, U.JIdx, U.JViews)).length +
          (U.JIdx.length + 1) * (U.JIdx.length.size + (q - 1).size + maxWordLen U.JIdx + 1) ^ dLk ≤
          8 * N + 8 + Ctot_scan * S_scan :=
        ppst_lookupTable_time_bound (k := k) (Cmv := Cmv) (dLk := dLk) (dScan := dScan)
          (Ctot_scan := Ctot_scan) hJl (Nat.sub_le q 1) hJm hq_le_N
          (encPPSTUnpacked_JIdx_length_le U) (encPPSTUnpacked_JViews_length_le U)
          (by dsimp only [dScan]; omega) (by dsimp only [Ctot_scan]; omega)
      cases hlast : lookupInTable (q - 1) U.JIdx U.JViews with
      | none =>
        simp only [Option.elim_none]
        omega
      | some lastRaw =>
        simp only [Option.elim_some]
        obtain ⟨hlast_len, hpair_last⟩ :=
          lookupInTable_entry_bounds hlast (encPPSTUnpacked_JViews_length_le U) hJv_len
        change ((encProd eU encBits) (U, lastRaw)).length ≤ 3 * N + 1 at hpair_last
        have hAcc_b : Tacc lastRaw ≤ Ctot_loc * S_loc :=
          ppst_lastRaw_poly_bound (k := k) (Cv := Cv) (Cmv := Cmv) (QS := QS)
            (by simpa only [encBits_apply] using hTacc_le lastRaw) hlast_len
            (by dsimp only [dLoc]; omega) (by dsimp only [Ctot_loc, M_b]; omega)
        by_cases hacc_c : checkAcceptRaw k State lastRaw = true
        · simp only [hacc_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hTch_b : Tch U ≤ Ctot_scan * N + Ctot_scan * S_scan + Ctot_loc * S_loc :=
            ppst_sub_budget_le (dScan := dScan) (dLoc := dLoc) (Ctot_scan := Ctot_scan)
              (Ctot_loc := Ctot_loc) (hTch_le U hU) (by dsimp only [dScan]; omega)
              (by dsimp only [dLoc]; omega) (by dsimp only [Ctot_scan]; omega)
              (by dsimp only [Ctot_loc]; omega)
          omega
        · simp only [Bool.eq_false_iff.mpr hacc_c, Bool.not_false, ↓reduceIte]
          omega

/-! ### Part 5: Soundness, completeness, and PPST speedup -/

private lemma size_le_of_lt {n L : ℕ} (h : n < L) : n.size ≤ L := by
  have h1 : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private lemma signType_eq_of_block_eq {b : ℕ} {J : ℤ} {s₁ s₂ : SignType} {o₁ o₂ : ℕ}
    (h₁ : o₁ < b) (h₂ : o₂ < b)
    (heq : (b : ℤ) * (J + (s₁ : ℤ)) + (o₁ : ℤ) = (b : ℤ) * (J + (s₂ : ℤ)) + (o₂ : ℤ)) :
    s₂ = s₁ ∧ o₁ = o₂ := by
  have hdiff : (s₁ : ℤ) = (s₂ : ℤ) := by nlinarith
  have hs : s₂ = s₁ := by cases s₁ <;> cases s₂ <;> simp_all
  refine ⟨hs, ?_⟩
  subst hs
  omega

private lemma u1_len_arith {a b c d A B C Q : ℕ}
    (ha : a ≤ A * Q) (hb : b ≤ B * Q) {c' d' : ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (hcd : 2 * c' + d' ≤ C * Q) (hQ : 1 ≤ Q) :
    2 * a + 1 + (2 * b + 1 + (2 * c + 1 + d)) ≤ (2 * A + 2 * B + C + 4) * Q := by
  have hexp : (2 * A + 2 * B + C + 4) * Q =
      2 * (A * Q) + 2 * (B * Q) + C * Q + 4 * Q := by ring
  omega

private lemma u3_len_arith {c d c' d' C Q : ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (hcd : 2 * c' + d' ≤ C * Q) (hQ : 1 ≤ Q) :
    2 * c + 1 + d ≤ (C + 1) * Q := by
  rw [Nat.add_mul, one_mul]
  omega

private lemma workWindow_eq_of_prevProviders {k b q : ℕ} {State : Type}
    [Finite State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hblk_eq : ∀ i' ≤ u.val,
      ((MultiTapePTM.ofDeterministic M).intervalStart b (List.replicate (q * b) false)
        (Cfg.init M.q₀ x) i').blockIndex b = scheduleBlock σ i')
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hprov_win : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∃ raw, workOpts (h, d) = some raw ∧
        ((decoderEpochView k State).decode raw).win h =
          windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
            (List.replicate (q * b) false) (Cfg.init M.q₀ x) (u'.val + 1)).windowContents b
            (scheduleBlock σ u'.val) h))
    (h : Fin k) :
    (match prev_u (h, 0) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 0)).getD [])).win h) d') ++
    (match prev_u (h, 1) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 1)).getD [])).win h) d') ++
    (match prev_u (h, 2) with
      | none => List.replicate b none
      | some (_, d') =>
        extractSlot b (((decoderEpochView k State).decode ((workOpts (h, 2)).getD [])).win h) d') =
    windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
      (List.replicate (q * b) false) (Cfg.init M.q₀ x) u.val).windowContents b
      (scheduleBlock σ u.val) h) := by
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  let coinsAll := List.replicate (q * b) false
  let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  rw [windowCells_eq_append_slots hb_pos]
  have hslot (d : Fin 3) :
      (match prev_u (h, d) with
        | none => List.replicate b none
        | some (_, d') =>
          extractSlot b
            (((decoderEpochView k State).decode ((workOpts (h, d)).getD [])).win h) d') =
      (List.range b).map fun r : ℕ =>
        (trueRun u.val).windowContents b (scheduleBlock σ u.val) h d (r : ZMod b) := by
    have huntouched (i₁ : ℕ) (hi₁ : i₁ ≤ u.val)
        (hnot : ∀ i'' : Fin q, i₁ ≤ i''.val → i''.val < u.val →
          ¬ InWindow σ h (portBlock σ u h d) i'') (r : ZMod b) :
        (trueRun u.val).workTapes h (b * portBlock σ u h d + r.val) =
          (trueRun i₁).workTapes h (b * portBlock σ u h d + r.val) := by
      refine P.workTapes_intervalStart_eq_of_notMem_blockWindow hb_pos coinsAll
        (Cfg.init M.q₀ x) hi₁ fun i'' hi'' hi''u => MultiTapePTM.notMem_blockWindow ?_ r
      rw [hblk_eq i'' hi''u.le]
      exact hnot ⟨i'', hi''u.trans u.isLt⟩ hi'' hi''u
    rw [hprev_eq h d]
    cases hpv : prevSlot σ u h d with
    | none =>
      rw [Option.map_none, replicate_none_eq_map_range]
      refine List.map_congr_left fun r _ => ?_
      have hnone := prevSlot_eq_none_iff.mp hpv
      change none = (trueRun u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [huntouched 0 (Nat.zero_le _) (fun i'' _ hi'' => hnone i'' hi'') (r : ZMod b)]
      simp [trueRun, MultiTapePTM.intervalStart_zero, Cfg.init]
    | some p' =>
      obtain ⟨u', d'⟩ := p'
      obtain ⟨hu'u, hpb, hbet⟩ := prevSlot_eq_some_iff.mp hpv
      obtain ⟨raw, hraw, hwin⟩ := hprov_win h d u' d' hpv
      rw [Option.map_some, hraw, Option.getD_some, hwin]
      dsimp only
      rw [extractSlot_windowCells hb_pos]
      refine List.map_congr_left fun r _ => ?_
      change (trueRun (u'.val + 1)).workTapes h (b * portBlock σ u' h d' + ((r : ZMod b).val : ℤ)) =
        (trueRun u.val).workTapes h (b * portBlock σ u h d + ((r : ZMod b).val : ℤ))
      rw [hpb, huntouched (u'.val + 1) hu'u
        (fun i'' h1 h2 => hbet i'' (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr h2)) (r : ZMod b)]
  rw [hslot 0, hslot 1, hslot 2]

private lemma inputHead_shift_bounds {k b : ℕ} {State : Type} [NeZero b]
    (hb_pos : 0 < b) {x : List Bool} (cfg : Cfg k Bool State x) :
    (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).2.1 none ∧
    (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).2.1 none ≤ x.length ∧
    extractXWin (x, b, cfg.blockIndex b none) =
      (x.drop ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat).take (3 * b) := by
  have hcoord : (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).2.1 none).val =
      cfg.headPos none := by
    simp only [Cfg.blockIndex, Cfg.blockControl, ZMod.val_intCast]
    exact Int.mul_ediv_add_emod _ _
  have hlo : (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none +
      (controlData (cfg.blockControl b)).2.1 none := by
    change (-1 : ℤ) ≤ (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).2.1 none).val
    rw [hcoord, Cfg.headPos_none]
    omega
  have hhi : (b : ℤ) * cfg.blockIndex b none +
      (controlData (cfg.blockControl b)).2.1 none ≤ x.length := by
    change (b : ℤ) * cfg.blockIndex b none + ((cfg.blockControl b).2.1 none).val ≤ x.length
    rw [hcoord, Cfg.headPos_none]
    have := cfg.inputPos.isLt
    omega
  refine ⟨hlo, hhi, ?_⟩
  have hbase : ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat ≤ x.length := by
    by_cases hJ : cfg.blockIndex b none ≤ 1
    · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))]
      exact Nat.zero_le _
    · have hmul : (b : ℤ) * (cfg.blockIndex b none - 1) ≤
          (b : ℤ) * cfg.blockIndex b none + (controlData (cfg.blockControl b)).2.1 none := by
        nlinarith
      omega
  simp only [extractXWin, Nat.min_eq_left (by omega :
    ((b : ℤ) * (cfg.blockIndex b none - 1)).toNat ≤ x.length + 1)]

private lemma trueRun_localIntervalStepData {k b q : ℕ} {State : Type} [NeZero b]
    (M : MultiTapeTM k Bool State) (hb_pos : 0 < b) (x : List Bool) (u : Fin q) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    P.LocalIntervalStepData b x ((trueRun u.val).blockIndex b)
      (P.schedule b q coinsAll (Cfg.init M.q₀ x) u)
      (controlData ((trueRun u.val).blockControl b))
      (fun h => windowCells b ((trueRun u.val).windowContents b ((trueRun u.val).blockIndex b) h))
      (controlData ((trueRun (u.val + 1)).blockControl b))
      (fun h => windowCells b
        ((trueRun (u.val + 1)).windowContents b ((trueRun u.val).blockIndex b) h))
      (List.replicate b false) := by
  intro P coinsAll trueRun
  have hcoins : (coinsAll.drop (u.val * b)).take b = List.replicate b false := by
    have hle : u.val * b + b ≤ q * b := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right b u.isLt
    simp only [coinsAll, List.drop_replicate, List.take_replicate,
      Nat.min_eq_left (by omega : b ≤ q * b - u.val * b)]
  have hsucc : trueRun (u.val + 1) = P.stepCoins (List.replicate b false) (trueRun u.val) := by
    change P.intervalStart b coinsAll (Cfg.init M.q₀ x) (u.val + 1) = _
    rw [P.intervalStart_succ, hcoins]
  rw [P.localIntervalStepData_iff, ← P.intervalStep_iff_localIntervalStep,
    P.intervalStep_view_iff b _ (by simp), ← hsucc]
  refine ⟨rfl, rfl, fun head => ?_⟩
  have hsc := P.coe_schedule hb_pos q coinsAll (Cfg.init M.q₀ x) u head
  simp only [Cfg.blockIndex, trueRun] at hsc ⊢
  omega

private lemma checkLocalEpoch_sound {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (σ : Schedule k q) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (outRaw : List Bool) (ctrlOpt : Option (List Bool))
    (workOpts : Fin k × Fin 3 → Option (List Bool))
    (hcheck : checkLocalEpoch M ⟨b, scheduleBlock σ u.val, σ u, u.val, prev_u,
      extractXWin (x, b, scheduleBlock σ u.val none), outRaw, ctrlOpt, workOpts⟩ = true)
    (hprev_eq : ∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2))
    (hctrl_prov : u.val ≠ 0 → ∀ raw, ctrlOpt = some raw →
      (∀ j : Fin q, j.val < u.val →
        (MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
          (Cfg.init M.q₀ x) j = σ j) ∧
      ((decoderEpochView k State).decode raw).ctrl =
        controlData (((MultiTapePTM.ofDeterministic M).intervalStart b
          (List.replicate (q * b) false) (Cfg.init M.q₀ x) u.val).blockControl b))
    (hwork_prov : ∀ h d u' d', prevSlot σ u h d = some (u', d') →
      ∀ raw, workOpts (h, d) = some raw →
        ((decoderEpochView k State).decode raw).win h =
          windowCells b (((MultiTapePTM.ofDeterministic M).intervalStart b
            (List.replicate (q * b) false) (Cfg.init M.q₀ x) (u'.val + 1)).windowContents b
            (scheduleBlock σ u'.val) h)) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    (∀ j : Fin q, j.val ≤ u.val → P.schedule b q coinsAll (Cfg.init M.q₀ x) j = σ j) ∧
    (decoderEpochView k State).decode outRaw =
      ⟨controlData ((trueRun (u.val + 1)).blockControl b),
       fun h => windowCells b
         ((trueRun (u.val + 1)).windowContents b (scheduleBlock σ u.val) h)⟩ := by
  intro P coinsAll trueRun
  let D := decoderEpochView k State
  unfold checkLocalEpoch at hcheck
  simp only [show b ≠ 0 from Nat.ne_of_gt hb_pos, ↓reduceIte] at hcheck
  have hctrl_isSome : ctrlOpt.isSome = true := by
    by_contra hc
    simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at hcheck
    exact Bool.noConfusion hcheck
  have hallW : ((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (workOpts (h, d)).isSome) = true := by
    by_contra hc
    simp only [hctrl_isSome, Bool.eq_false_iff.mpr hc, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] at hcheck
  have hwork_isSome (h : Fin k) (d : Fin 3) : (workOpts (h, d)).isSome = true :=
    (List.all_eq_true.mp (List.all_eq_true.mp hallW h (List.mem_finRange h))) d
      (List.mem_finRange d)
  simp only [hctrl_isSome, hallW, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at hcheck
  have hbefore_and_ctrl :
      (∀ j : Fin q, j.val < u.val → P.schedule b q coinsAll (Cfg.init M.q₀ x) j = σ j) ∧
      (if u.val = 0 then ((some M.q₀, fun _ => 0, .empty) : ControlData k State)
        else (D.decode (ctrlOpt.getD [])).ctrl) = controlData ((trueRun u.val).blockControl b) := by
    by_cases hu0 : u.val = 0
    · refine ⟨fun j hj => by omega, ?_⟩
      simp only [hu0, ↓reduceIte, trueRun, intervalStart_zero, Cfg.blockControl, controlData,
        Cfg.headPos_init, Int.cast_zero, ZMod.val_zero]
      rfl
    · obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hctrl_isSome
      simp only [hu0, ↓reduceIte, hraw, Option.getD_some]
      exact hctrl_prov hu0 raw hraw
  obtain ⟨hsched_lt, hcIn_eq⟩ := hbefore_and_ctrl
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) : (trueRun i').blockIndex b = scheduleBlock σ i' :=
    P.blockIndex_intervalStart_eq_scheduleBlock b coinsAll σ (hi'.trans u.isLt.le)
      fun j hj => hsched_lt j (hj.trans_le hi')
  have hJ_true : scheduleBlock σ u.val = (trueRun u.val).blockIndex b := (hblk_eq u.val le_rfl).symm
  have hwIn_eq (h : Fin k) := workWindow_eq_of_prevProviders M hb_pos x σ u prev_u workOpts
    hblk_eq hprev_eq (fun h' d' u' d'' hpv => by
      obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp (hwork_isSome h' d')
      exact ⟨raw, hraw, hwork_prov h' d' u' d'' hpv raw hraw⟩) h
  obtain ⟨hin_lo, hin_hi, hxwin_eq⟩ := inputHead_shift_bounds hb_pos (trueRun u.val)
  rw [← hJ_true] at hin_lo hin_hi hxwin_eq
  have hstep_full : P.LocalIntervalStepData b x (scheduleBlock σ u.val) (σ u)
      (controlData ((trueRun u.val).blockControl b))
      (fun h => windowCells b ((trueRun u.val).windowContents b (scheduleBlock σ u.val) h))
      (D.decode outRaw).ctrl (D.decode outRaw).win (List.replicate b false) := by
    refine (localIntervalStepData_shift_iff P hb_pos x (scheduleBlock σ u.val) (σ u)
      (controlData ((trueRun u.val).blockControl b))
      (fun h => windowCells b ((trueRun u.val).windowContents b (scheduleBlock σ u.val) h))
      (D.decode outRaw).ctrl (D.decode outRaw).win (by simp) (ZMod.val_lt _) hin_lo hin_hi).mp ?_
    convert hcheck using 2
    · exact hxwin_eq.symm
    · exact hcIn_eq.symm
    · exact (hwIn_eq _).symm
  have htrue_local := trueRun_localIntervalStepData M hb_pos x u
  dsimp only at htrue_local
  rw [LocalIntervalStepData] at hstep_full htrue_local
  rw [hJ_true] at hstep_full
  have hhead_eq (head : Option (Fin k)) :
      P.schedule b q coinsAll (Cfg.init M.q₀ x) u head = σ u head ∧
      (D.decode outRaw).ctrl.2.1 head =
        (controlData ((trueRun (u.val + 1)).blockControl b)).2.1 head := by
    obtain ⟨h1_lt, h1_eq⟩ := hstep_full.2.2.1 head
    obtain ⟨h2_lt, h2_eq⟩ := htrue_local.2.2.1 head
    exact signType_eq_of_block_eq h1_lt h2_lt (h1_eq.symm.trans h2_eq)
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · exact hsched_lt j hlt
    · exact (Fin.ext heq : j = u) ▸ funext fun head => (hhead_eq head).1
  · cases hd : D.decode outRaw with
    | mk ctrl win =>
      obtain ⟨st, off, tr⟩ := ctrl
      have hst : st = (controlData ((trueRun (u.val + 1)).blockControl b)).1 := by
        have := hstep_full.1.symm.trans htrue_local.1
        rw [hd] at this
        exact this
      have htr : tr = (controlData ((trueRun (u.val + 1)).blockControl b)).2.2 := by
        have := hstep_full.2.1.symm.trans htrue_local.2.1
        rw [hd] at this
        exact this
      have hoff : off = (controlData ((trueRun (u.val + 1)).blockControl b)).2.1 :=
        funext fun head => by
          have := (hhead_eq head).2
          rw [hd] at this
          exact this
      have hwin : win = fun h =>
          windowCells b ((trueRun (u.val + 1)).windowContents b (scheduleBlock σ u.val) h) := by
        funext h
        have h1 := hstep_full.2.2.2 h
        have h2 := htrue_local.2.2.2 h
        rw [hd] at h1
        rw [hJ_true]
        exact h1.symm.trans h2
      simp only [hst, hoff, htr, hwin]

private lemma checkLocalEpoch_complete {k b q : ℕ} {State : Type}
    [Finite State] [DecidableEq State] [NeZero b] (M : MultiTapeTM k Bool State)
    (hb_pos : 0 < b) (x : List Bool) (u : Fin q)
    (prev_u : Fin k × Fin 3 → Option (ℕ × Fin 3))
    (ctrlOpt : Option (List Bool)) (workOpts : Fin k × Fin 3 → Option (List Bool)) :
    let P := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let σ := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    (∀ h d, prev_u (h, d) = (prevSlot σ u h d).map fun p => (p.1.val, p.2)) →
    ctrlOpt = (if u.val = 0 then some []
      else some (encEpochView (trueView ⟨u.val - 1, by omega⟩))) →
    (∀ h d u' d', prevSlot σ u h d = some (u', d') →
      workOpts (h, d) = some (encEpochView (trueView u'))) →
    (∀ h d, prevSlot σ u h d = none → workOpts (h, d) = some []) →
    checkLocalEpoch M ⟨b, scheduleBlock σ u.val, σ u, u.val, prev_u,
      extractXWin (x, b, scheduleBlock σ u.val none), encEpochView (trueView u),
      ctrlOpt, workOpts⟩ = true := by
  intro P coinsAll σ trueRun trueView hprev_eq hctrl_eq hwork_some_eq hwork_none_eq
  let D := decoderEpochView k State
  have hctrl_some : ctrlOpt.isSome = true := by rw [hctrl_eq]; split_ifs <;> rfl
  have hwork_some (h : Fin k) (d : Fin 3) : (workOpts (h, d)).isSome = true := by
    cases hpv : prevSlot σ u h d with
    | none => rw [hwork_none_eq h d hpv]; rfl
    | some p' => rw [hwork_some_eq h d p'.1 p'.2 hpv]; rfl
  have hallW : ((List.finRange k).all fun h =>
      (List.finRange 3).all fun d => (workOpts (h, d)).isSome) = true := by
    rw [List.all_eq_true]
    intro h _
    rw [List.all_eq_true]
    intro d _
    exact hwork_some h d
  unfold checkLocalEpoch
  simp only [show b ≠ 0 from Nat.ne_of_gt hb_pos, ↓reduceIte, hctrl_some, hallW,
    Bool.not_true, Bool.false_eq_true, decide_eq_true_eq]
  have hcIn_eq : (if u.val = 0 then ((some M.q₀, fun _ => 0, .empty) : ControlData k State)
      else (D.decode (ctrlOpt.getD [])).ctrl) = controlData ((trueRun u.val).blockControl b) := by
    rw [hctrl_eq]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte, trueRun, intervalStart_zero, Cfg.blockControl, controlData,
        Cfg.headPos_init, Int.cast_zero, ZMod.val_zero]
      rfl
    · simp only [hu0, ↓reduceIte, Option.getD_some, D.decode_enc, trueView,
        show u.val - 1 + 1 = u.val by omega]
  have hblk_eq (i' : ℕ) (hi' : i' ≤ u.val) : (trueRun i').blockIndex b = scheduleBlock σ i' :=
    P.blockIndex_intervalStart_eq_scheduleBlock b coinsAll σ (hi'.trans u.isLt.le) fun _ _ => rfl
  have hwIn_eq (h : Fin k) := workWindow_eq_of_prevProviders M hb_pos x σ u prev_u workOpts
    hblk_eq hprev_eq (fun h' d' u' d'' hpv =>
      ⟨encEpochView (trueView u'), hwork_some_eq h' d' u' d'' hpv, by
        rw [(decoderEpochView k State).decode_enc]⟩) h
  obtain ⟨hin_lo, hin_hi, hxwin_eq⟩ := inputHead_shift_bounds hb_pos (trueRun u.val)
  rw [hblk_eq u.val le_rfl] at hin_lo hin_hi hxwin_eq
  have hstep_true := trueRun_localIntervalStepData M hb_pos x u
  dsimp only at hstep_true
  rw [hblk_eq u.val le_rfl] at hstep_true
  rw [hxwin_eq, hcIn_eq, funext hwIn_eq, D.decode_enc]
  exact (localIntervalStepData_shift_iff P hb_pos x (scheduleBlock σ u.val) (σ u)
    (controlData ((trueRun u.val).blockControl b))
    (fun h => windowCells b ((trueRun u.val).windowContents b (scheduleBlock σ u.val) h))
    (trueView u).ctrl (trueView u).win (by simp) (ZMod.val_lt _) hin_lo hin_hi).mpr hstep_true

private lemma ppstCore_header_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstCore M U = true) :
    0 < U.b ∧ 0 < U.σFrames.length ∧
    ∃ posLast, findPosByVal (U.σFrames.length - 1) U.JIdx = some posLast ∧
      checkAcceptRaw k State (fetchAt U.JViews posLast) = true := by
  unfold ppstCore at h
  have hb_pos : 0 < U.b := by
    by_contra hc
    have hb0 : U.b = 0 := by omega
    simp only [hb0, ↓reduceIte] at h
    exact Bool.noConfusion h
  have hq_pos : 0 < U.σFrames.length := by
    by_contra hc
    have hq0 : U.σFrames.length = 0 := by omega
    simp only [Nat.ne_of_gt hb_pos, hq0, ↓reduceIte] at h
    exact Bool.noConfusion h
  refine ⟨hb_pos, hq_pos, ?_⟩
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte] at h
  cases hlk : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews with
  | none =>
    rw [hlk] at h
    exact Bool.noConfusion h
  | some lastRaw =>
    rw [hlk] at h
    have hacc : checkAcceptRaw k State lastRaw = true := by
      by_contra hc
      simp only [Bool.eq_false_iff.mpr hc, Bool.not_false, ↓reduceIte] at h
      exact Bool.noConfusion h
    unfold lookupInTable at hlk
    rw [Option.map_eq_some_iff] at hlk
    obtain ⟨posLast, hfind, rfl⟩ := hlk
    exact ⟨posLast, hfind, hacc⟩

private lemma ppstCore_v_in_A_of_true {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) {U : PPSTUnpacked} (h : ppstCore M U = true)
    (hidxJ : U.idxJ < U.JIdx.length)
    (hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length) :
    ∃ posAv, findPosByVal (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx = some posAv ∧
      fetchAt U.AViews posAv = fetchAt U.JViews U.idxJ := by
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ := ppstCore_header_of_true M h
  unfold ppstCore at h
  have hlkLast : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews =
      some (fetchAt U.JViews posLast) := by simp [lookupInTable, hfl]
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte, hlkLast, haccl,
    Bool.not_true, Bool.false_eq_true, hidxJ, decide_true, hv] at h
  cases hlkA : lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews with
  | none =>
    rw [hlkA] at h
    exact Bool.noConfusion h
  | some vARaw =>
    rw [hlkA] at h
    have heq : vARaw = fetchAt U.JViews U.idxJ := by
      by_contra hne
      simp only [hne, decide_false, Bool.not_false, ↓reduceIte] at h
      exact Bool.noConfusion h
    unfold lookupInTable at hlkA
    rw [Option.map_eq_some_iff] at hlkA
    obtain ⟨posAv, hfa, rfl⟩ := hlkA
    exact ⟨posAv, hfa, heq⟩

private lemma ppstCore_checkLocalEpoch_of_true {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (M : MultiTapeTM k Bool State) {U : PPSTUnpacked}
    (h : ppstCore M U = true) (hidxJ : U.idxJ < U.JIdx.length)
    (hv : ofBits (fetchAt U.JIdx U.idxJ) < U.σFrames.length)
    (hidxA : U.idxA < U.AIdx.length)
    (huv : ofBits (fetchAt U.AIdx U.idxA) ≤ ofBits (fetchAt U.JIdx U.idxJ)) :
    checkLocalEpoch M (ppstLocalBundle k U) = true := by
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ := ppstCore_header_of_true M h
  obtain ⟨posAv, hfav, heqv⟩ := ppstCore_v_in_A_of_true M h hidxJ hv
  unfold ppstCore at h
  have hlkLast : lookupInTable (U.σFrames.length - 1) U.JIdx U.JViews =
      some (fetchAt U.JViews posLast) := by simp [lookupInTable, hfl]
  have hlkAv : lookupInTable (ofBits (fetchAt U.JIdx U.idxJ)) U.AIdx U.AViews =
      some (fetchAt U.AViews posAv) := by simp [lookupInTable, hfav]
  simp only [Nat.ne_of_gt hb_pos, Nat.ne_of_gt hq_pos, ↓reduceIte, hlkLast, haccl,
    Bool.not_true, Bool.false_eq_true, hidxJ, decide_true, hv, hlkAv, heqv, hidxA, huv] at h
  exact h

private lemma ppstVerifier_sound_inner {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    (M : MultiTapeTM k Bool State) (x u₁ w₂ u₃ : List Bool) (L : ℕ) (hu₃_len : u₃.length ≤ L)
    (v posJ : ℕ)
    (hb_pos : 0 < ofBits (undelimit u₁))
    (hposJ_lt : posJ < (frames (undelimit (dropDelimited (dropDelimited u₁)))).length)
    (hvalJ : ofBits (frames (undelimit (dropDelimited (dropDelimited u₁))))[posJ] = v)
    (hw₂_bits : ofBits w₂ = posJ)
    (hv : v < (frames (undelimit (dropDelimited u₁))).length)
    (hu₃_all : ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) :
    let b := ofBits (undelimit u₁)
    let r₁ := dropDelimited u₁
    let σFrames := frames (undelimit r₁)
    let r₂ := dropDelimited r₁
    let JIdx := frames (undelimit r₂)
    let JViews := frames (dropDelimited r₂)
    let AIdx := frames (undelimit u₃)
    let AViews := frames (dropDelimited u₃)
    let q := σFrames.length
    let σ := scheduleOfFrames k σFrames
    let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueSched := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    (∀ w < v, ∀ hw : w < q, ∀ pJ, findPosByVal w JIdx = some pJ →
      (∀ j : Fin q, j.val ≤ w → trueSched j = σ j) ∧
      (decoderEpochView k State).decode (fetchAt JViews pJ) = trueView ⟨w, hw⟩) →
    ∀ u, ∀ huv : u ≤ v, ∀ posA, findPosByVal u AIdx = some posA →
      (∀ j : Fin q, j.val ≤ u → trueSched j = σ j) ∧
      (decoderEpochView k State).decode (fetchAt AViews posA) =
        trueView ⟨u, Nat.lt_of_le_of_lt huv hv⟩ := by
  intro b r₁ σFrames r₂ JIdx JViews AIdx AViews q σ P coinsAll trueRun trueSched trueView ihJ
  change 0 < b at hb_pos
  change posJ < JIdx.length at hposJ_lt
  change ofBits JIdx[posJ] = v at hvalJ
  change v < q at hv
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hAIdx_le_L : AIdx.length ≤ L :=
    (length_frames_le (undelimit u₃)).trans ((length_undelimit_le u₃).trans hu₃_len)
  have hunp (w₄ : List Bool) : unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
      ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits w₄⟩ := by
    simp only [unpackPPST, hw₂_bits, b, r₁, σFrames, r₂, JIdx, JViews, AIdx, AViews]
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ihA =>
    intro huv posA hfindA
    have hu_lt_q : u < q := Nat.lt_of_le_of_lt huv hv
    obtain ⟨hposA_lt, hvalA, -⟩ := findPosByVal_eq_some_iff.mp hfindA
    have hposA_sz : posA.size ≤ L := size_le_of_lt (hposA_lt.trans_le hAIdx_le_L)
    let w₄ := encNat posA ++ List.replicate (L - posA.size) false
    have hw₄_len : w₄.length = L := by
      simp only [w₄, List.length_append, List.length_replicate, encNat_apply, Nat.size_eq_bits_len]
      omega
    have hw₄_bits : ofBits w₄ = posA := ofBits_append_replicate_false posA _
    have hcore := hu₃_all w₄ hw₄_len
    rw [ppstVerifier, hunp w₄, hw₄_bits] at hcore
    have hcheck := ppstCore_checkLocalEpoch_of_true M hcore hposJ_lt
      (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ]) hposA_lt
      (by rwa [fetchAt_eq_getElem hposJ_lt, fetchAt_eq_getElem hposA_lt, hvalJ, hvalA])
    have hsp_inv := scanPos_foldl_inv k σFrames u q le_rfl
    rw [List.take_length] at hsp_inv
    obtain ⟨hJu_eq, hδu_eq⟩ := hsp_inv.2.2.2.2.2 hu_lt_q
    have hprev_eq (h : Fin k) (d : Fin 3) :
        scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames (h, d) =
          (prevSlot σ ⟨u, hu_lt_q⟩ h d).map fun p => (p.1.val, p.2) :=
      scanPrevAt_eq_prevSlot k σFrames ⟨u, hu_lt_q⟩ h d
    have hprov (w : ℕ) (hwu : w < u) (raw : List Bool)
        (hraw : lookupProvider w JIdx JViews AIdx AViews = some raw) :
        (∀ j : Fin q, j.val ≤ w → trueSched j = σ j) ∧
        (decoderEpochView k State).decode raw = trueView ⟨w, by omega⟩ := by
      unfold lookupProvider at hraw
      cases hJ : lookupInTable w JIdx JViews with
      | some r =>
        rw [hJ] at hraw
        injection hraw with hr
        subst hr
        unfold lookupInTable at hJ
        rw [Option.map_eq_some_iff] at hJ
        obtain ⟨pJ, hfpJ, rfl⟩ := hJ
        exact ihJ w (by omega) (by omega) pJ hfpJ
      | none =>
        rw [hJ] at hraw
        unfold lookupInTable at hraw
        rw [Option.map_eq_some_iff] at hraw
        obtain ⟨pA, hfpA, rfl⟩ := hraw
        exact ihA w hwu (by omega) pA hfpA
    have hcheck' : checkLocalEpoch M ⟨b, scheduleBlock σ u, σ ⟨u, hu_lt_q⟩, u,
        scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames,
        extractXWin (x, b, scheduleBlock σ u none), fetchAt AViews posA,
        if u = 0 then some [] else lookupProvider (u - 1) JIdx JViews AIdx AViews,
        fun hd => match scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames hd with
          | none => some []
          | some (u', _) => lookupProvider u' JIdx JViews AIdx AViews⟩ = true := by
      simpa only [ppstLocalBundle, fetchAt_eq_getElem hposA_lt, hvalA,
        show (scanPosAt k u σFrames).savedPos = scheduleBlock σ u from hJu_eq,
        show (scanPosAt k u σFrames).savedMove = σ ⟨u, hu_lt_q⟩ from hδu_eq] using hcheck
    refine checkLocalEpoch_sound M hb_pos x σ ⟨u, hu_lt_q⟩ _ _ _ _ hcheck' hprev_eq
      (fun hu0 raw hraw => ?_) (fun h d u' d' hpv raw hraw => ?_)
    · dsimp only at hu0
      simp only [hu0, ↓reduceIte] at hraw
      obtain ⟨hsch, hvw⟩ := hprov (u - 1) (by omega) raw hraw
      refine ⟨fun j hj => hsch j (by dsimp only at hj; omega), ?_⟩
      change ((decoderEpochView k State).decode raw).ctrl =
        controlData ((trueRun u).blockControl b)
      rw [hvw]
      simp only [trueView, show u - 1 + 1 = u by omega]
    · have hpv' : scanPrevAt k u (fun h' => scheduleBlock σ u (some h')) σFrames (h, d) =
          some (u'.val, d') := by
        rw [hprev_eq h d, hpv]
        rfl
      simp only [hpv'] at hraw
      obtain ⟨hu'u, -, -⟩ := prevSlot_eq_some_iff.mp hpv
      exact congrFun (congrArg EpochView.win (hprov u'.val hu'u raw hraw).2) h

/-- Soundness of `ppstVerifier M`: whenever `u₁` (`|u₁| ≤ L`) withstands all universal challenges
`w₂, w₄` of length `L`, `M` emits `[true]` after `q * b` steps, hence `x ∈ A`. -/
private theorem ppstVerifier_sound {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {A : Set (List Bool)} (M : MultiTapeTM k Bool State) {T_M : List Bool → ℕ}
    (hM : ∀ x, M.ComputesInTimeAndSpace x (encBool (indicator A x)) (T_M x) (T_M x))
    (x : List Bool) (L : ℕ) (u₁ : List Bool) (hu₁_len : u₁.length ≤ L)
    (hall : ∀ w₂ : List Bool, w₂.length = L →
      ∃ u₃ : List Bool, u₃.length ≤ L ∧
        ∀ w₄ : List Bool, w₄.length = L → ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) :
    x ∈ A := by
  let b := ofBits (undelimit u₁)
  let r₁ := dropDelimited u₁
  let σFrames := frames (undelimit r₁)
  let r₂ := dropDelimited r₁
  let JIdx := frames (undelimit r₂)
  let JViews := frames (dropDelimited r₂)
  let q := σFrames.length
  let σ := scheduleOfFrames k σFrames
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  let D := decoderEpochView k State
  obtain ⟨u₃_0, -, hu₃_0⟩ := hall (List.replicate L false) List.length_replicate
  obtain ⟨hb_pos, hq_pos, posLast, hfl, haccl⟩ :=
    ppstCore_header_of_true M (hu₃_0 (List.replicate L false) List.length_replicate)
  change 0 < b at hb_pos
  change 0 < q at hq_pos
  change findPosByVal (q - 1) JIdx = some posLast at hfl
  change checkAcceptRaw k State (fetchAt JViews posLast) = true at haccl
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  have hJIdx_le_L : JIdx.length ≤ L :=
    (length_frames_le _).trans ((length_undelimit_le _).trans
      ((length_dropDelimited_le _).trans ((length_dropDelimited_le _).trans hu₁_len)))
  let coinsAll := List.replicate (q * b) false
  let trueRun (i : ℕ) : Cfg k Bool State x := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  let trueSched : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
  let trueView (i : Fin q) : EpochView k State :=
    ⟨controlData ((trueRun (i.val + 1)).blockControl b),
     fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
  have hOuter : ∀ v : ℕ, ∀ hv : v < q, ∀ posJ, findPosByVal v JIdx = some posJ →
      (∀ j : Fin q, j.val ≤ v → trueSched j = σ j) ∧
      D.decode (fetchAt JViews posJ) = trueView ⟨v, hv⟩ := by
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ihJ =>
      intro hv posJ hfindJ
      obtain ⟨hposJ_lt, hvalJ, -⟩ := findPosByVal_eq_some_iff.mp hfindJ
      have hposJ_sz : posJ.size ≤ L := size_le_of_lt (hposJ_lt.trans_le hJIdx_le_L)
      let w₂ := encNat posJ ++ List.replicate (L - posJ.size) false
      have hw₂_len : w₂.length = L := by
        simp only [w₂, List.length_append, List.length_replicate, encNat_apply,
          Nat.size_eq_bits_len]
        omega
      have hw₂_bits : ofBits w₂ = posJ := ofBits_append_replicate_false posJ _
      obtain ⟨u₃, hu₃_len, hu₃_all⟩ := hall w₂ hw₂_len
      let AIdx := frames (undelimit u₃)
      let AViews := frames (dropDelimited u₃)
      have htest := hu₃_all (List.replicate L false) List.length_replicate
      rw [ppstVerifier, show unpackPPST (x, ⟨u₁, w₂, u₃, List.replicate L false⟩) =
        ⟨x, b, σFrames, JIdx, JViews, AIdx, AViews, posJ, ofBits (List.replicate L false)⟩ by
          simp only [unpackPPST, hw₂_bits, b, r₁, σFrames, r₂, JIdx, JViews, AIdx, AViews]] at htest
      have hv_in_A := ppstCore_v_in_A_of_true M htest hposJ_lt
        (by rwa [fetchAt_eq_getElem hposJ_lt, hvalJ])
      rw [fetchAt_eq_getElem hposJ_lt, hvalJ] at hv_in_A
      obtain ⟨posAv, hfav, heqv⟩ := hv_in_A
      have hres := ppstVerifier_sound_inner M x u₁ w₂ u₃ L hu₃_len v posJ hb_pos hposJ_lt hvalJ
        hw₂_bits hv hu₃_all ihJ v le_rfl posAv hfav
      change (∀ j : Fin q, j.val ≤ v → trueSched j = σ j) ∧
        D.decode (fetchAt AViews posAv) = trueView ⟨v, hv⟩ at hres
      rwa [heqv] at hres
  obtain ⟨-, hviewLast⟩ := hOuter (q - 1) (by omega) posLast hfl
  have htrack : OutputSummary.ofList (trueRun q).output = OutputSummary.accept := by
    rw [checkAcceptRaw, decide_eq_true_eq] at haccl
    change (D.decode (fetchAt JViews posLast)).ctrl.2.2 = OutputSummary.accept at haccl
    rw [hviewLast] at haccl
    simpa only [trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega] using haccl
  have hout_true : (trueRun q).output = [true] := OutputSummary.ofList_eq_accept_iff.mp htrack
  have hrun_eq : trueRun q = M.runFrom (Cfg.init M.q₀ x) (q * b) :=
    BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl
  rw [hrun_eq] at hout_true
  have hpre := (hM x).output_runFrom_prefix (q * b)
  rw [show M.initCfg x = Cfg.init M.q₀ x from rfl, hout_true, encBool_apply] at hpre
  obtain ⟨_, hsuf⟩ := hpre
  have hind : indicator A x = true := (List.cons.inj hsuf).1.symm
  by_contra hxA
  simp [indicator, hxA] at hind

/-! ### Parameter selection and PPST (1983) speedup -/

private theorem logStar_two_pow_le (m : ℕ) : Nat.logStar (2 ^ m) ≤ Nat.logStar m + 1 :=
  Nat.logStar_le_iff.2 <| by
    rw [Nat.twoTower_succ]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_twoTower_logStar m)

private theorem exists_logStar_div_size_pow (D : ℕ) :
    ∃ N₀ : ℕ, ∀ T, N₀ ≤ T → Nat.logStar T ≤ Nat.logStar (T / (T.size + 1) ^ D) + 1 := by
  obtain ⟨C, hC⟩ := exists_pow_length_encNat_le (D + 2)
  refine ⟨max (2 ^ (2 * C + 2)) 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTpow : 2 ^ (2 * C + 2) ≤ T := (le_max_left _ _).trans hT
  have hsz_gt : 2 * C + 2 < T.size := Nat.lt_size.mpr hTpow
  have hCT := hC T
  rw [encNat_apply, Nat.size_eq_bits_len] at hCT
  have hCpos : 0 < C := by
    by_contra h0
    have h1 : 1 ≤ C * (T + 1) := (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hCT
    have hC0 : C = 0 := by omega
    rw [hC0, zero_mul] at h1
    omega
  have hmul_le : T.size * (T.size + 1) ^ D ≤ T := by
    have h1 : (2 * C) * (T.size * (T.size + 1) ^ D) ≤ (T.size + 1) ^ (D + 2) := by
      calc (2 * C) * (T.size * (T.size + 1) ^ D)
          = ((2 * C) * T.size) * (T.size + 1) ^ D := by ring
        _ ≤ ((T.size + 1) * (T.size + 1)) * (T.size + 1) ^ D :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        _ = (T.size + 1) ^ (D + 2) := by rw [pow_add, pow_two]; ring
    have h2 : C * (T + 1) ≤ (2 * C) * T := by
      have := Nat.mul_le_mul_left C (by omega : T + 1 ≤ 2 * T)
      linarith
    exact Nat.le_of_mul_le_mul_left (h1.trans (hCT.trans h2)) (by omega)
  have hsz_le_div : T.size ≤ T / (T.size + 1) ^ D :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos _))).mpr hmul_le
  have hT_le_pow : T ≤ 2 ^ (T / (T.size + 1) ^ D) :=
    (Nat.lt_size_self T).le.trans (Nat.pow_le_pow_right Nat.two_pos hsz_le_div)
  exact (Nat.logStar_mono hT_le_pow).trans (logStar_two_pow_le _)

private lemma choose_ppst_params_loc_bound {dScan dLoc C_sz_loc T q : ℕ}
    (hC_sz_loc : ((encNat T).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤ C_sz_loc * (T + 1))
    (hqsz_le : q.size ≤ T.size) (hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2) :
    let b := (T.size + 1) ^ (dScan + 2)
    (b + q.size + 1) ^ dLoc ≤
      (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) := by
  intro b
  have hsz_le_b : T.size + 1 ≤ b := Nat.le_self_pow (by omega) (T.size + 1)
  have hpow_l : (b + q.size + 1) ^ dLoc ≤ 2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc) := by
    calc (b + q.size + 1) ^ dLoc ≤ (2 * b) ^ dLoc := Nat.pow_le_pow_left (by omega) dLoc
      _ = 2 ^ dLoc * ((T.size + 1) ^ (dScan + 2)) ^ dLoc := mul_pow _ _ _
      _ = 2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc) := by rw [← pow_mul]
  rw [encNat_apply, Nat.size_eq_bits_len] at hC_sz_loc
  have hmul_ls : (b + q.size + 1) ^ dLoc * (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 1) * C_sz_loc * (T + 1) :=
    calc (b + q.size + 1) ^ dLoc * (Nat.logStar T + 1)
        ≤ (2 ^ dLoc * (T.size + 1) ^ ((dScan + 2) * dLoc)) * (2 * (T.size + 1)) :=
          Nat.mul_le_mul hpow_l (by omega)
      _ = 2 ^ (dLoc + 1) * (T.size + 1) ^ ((dScan + 2) * dLoc + 1) := by
          rw [pow_succ, pow_succ]
          ring
      _ ≤ 2 ^ (dLoc + 1) * (T.size + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      _ ≤ 2 ^ (dLoc + 1) * (C_sz_loc * (T + 1)) := Nat.mul_le_mul_left _ hC_sz_loc
      _ = 2 ^ (dLoc + 1) * C_sz_loc * (T + 1) := by ring
  have hdm := Nat.div_add_mod T (Nat.logStar T + 1)
  have hml := Nat.mod_lt T (Nat.succ_pos (Nat.logStar T))
  have hT1 : T + 1 ≤ 2 * ((T / (Nat.logStar T + 1) + 1) * (Nat.logStar T + 1)) := by nlinarith
  have hdiv2 : (2 ^ (dLoc + 1) * C_sz_loc * (T + 1)) / (Nat.logStar T + 1) ≤
      2 ^ (dLoc + 2) * C_sz_loc * (T / (Nat.logStar T + 1) + 1) :=
    Nat.div_le_of_le_mul <| by
      have h2p : 2 ^ (dLoc + 2) = 2 ^ (dLoc + 1) * 2 := by rw [pow_succ]
      calc 2 ^ (dLoc + 1) * C_sz_loc * (T + 1)
          ≤ 2 ^ (dLoc + 1) * C_sz_loc *
              (2 * ((T / (Nat.logStar T + 1) + 1) * (Nat.logStar T + 1))) :=
            Nat.mul_le_mul_left _ hT1
        _ = (Nat.logStar T + 1) *
              ((2 ^ (dLoc + 1) * 2) * C_sz_loc * (T / (Nat.logStar T + 1) + 1)) := by ring
        _ = _ := by rw [← h2p]
  exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hmul_ls).trans
    (hdiv2.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Arithmetic bounds for the asymptotic PPST parameter choice `b = (T.size + 1) ^ (dScan + 2)`
and `q = ⌈T / b⌉` when `T` exceeds the threshold `T₀`. -/
private lemma choose_ppst_params_arith {dScan dLoc N₀_seg N₀_ls C_sz_loc C_sz_b T : ℕ}
    (hN₀_pos : 1 ≤ N₀_seg)
    (hls_div : ∀ n, N₀_ls ≤ n → Nat.logStar n ≤ Nat.logStar (n / (n.size + 1) ^ (dScan + 2)) + 1)
    (hC_sz_loc : ∀ n, ((encNat n).length + 1) ^ ((dScan + 2) * dLoc + dLoc + 2) ≤
      C_sz_loc * (n + 1))
    (hC_sz_b : ∀ n, ((encNat n).length + 1) ^ (dScan + 4) ≤ C_sz_b * (n + 1))
    (hT_ge_ls : N₀_ls ≤ T)
    (hT_ge_pow : 2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4) ≤ T)
    (hT_ge16 : 16 ≤ T) :
    let b := (T.size + 1) ^ (dScan + 2)
    let q := (T + b - 1) / b
    1 ≤ b ∧ N₀_seg ≤ q ∧ 1 ≤ q ∧ T ≤ q * b ∧ q * b ≤ 2 * T ∧
    q ≤ 2 * (T / (Nat.logStar T + 1)) ∧
    (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) ∧
    (b + q.size + 1) ^ dLoc ≤ (2 ^ (dLoc + 2) * C_sz_loc + 8) * (T / (Nat.logStar T + 1) + 1) ∧
    q.size + 1 ≤ b ∧ Nat.logStar T + 1 ≤ 2 * (Nat.logStar q + 1) := by
  intro b q
  have hTsz_gt : 2 * C_sz_b * (N₀_seg + 4) + 4 < T.size := Nat.lt_size.mpr hT_ge_pow
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsz_b := hC_sz_b T
  rw [encNat_apply, Nat.size_eq_bits_len] at hsz_b
  have hNb_le_T : (N₀_seg + 4) * b ≤ T := by
    have h1 : (2 * C_sz_b) * ((N₀_seg + 4) * b) ≤ (T.size + 1) ^ (dScan + 3) := by
      have : 2 * C_sz_b * (N₀_seg + 4) ≤ T.size + 1 := by omega
      calc (2 * C_sz_b) * ((N₀_seg + 4) * b) = (2 * C_sz_b * (N₀_seg + 4)) * b := by ring
        _ ≤ (T.size + 1) * b := Nat.mul_le_mul_right b this
        _ = (T.size + 1) ^ (dScan + 3) := by
            dsimp only [b]
            rw [← pow_succ']
    have h2 : (T.size + 1) ^ (dScan + 3) ≤ C_sz_b * (T + 1) :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hsz_b
    have h3 : C_sz_b * (T + 1) ≤ (2 * C_sz_b) * T := by
      have := Nat.mul_le_mul_left C_sz_b (by omega : T + 1 ≤ 2 * T)
      linarith
    have hCpos : 0 < 2 * C_sz_b := by
      have h1p : 1 ≤ C_sz_b * (T + 1) := (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hsz_b
      by_contra h0
      have : C_sz_b = 0 := by omega
      rw [this, zero_mul] at h1p
      omega
    exact Nat.le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hCpos
  have hb_le_T : b ≤ T := (Nat.le_mul_of_pos_left b (by omega : 0 < N₀_seg + 4)).trans hNb_le_T
  have hTb_ge : N₀_seg + 4 ≤ T / b := (Nat.le_div_iff_mul_le hb_pos).mpr hNb_le_T
  have hTb_le_q : T / b ≤ q := Nat.div_le_div_right (by omega)
  have hq_ge : N₀_seg ≤ q := (by omega : N₀_seg ≤ N₀_seg + 4).trans (hTb_ge.trans hTb_le_q)
  have hq_le_Tb1 : q ≤ T / b + 1 :=
    (Nat.div_le_div_right (by omega : T + b - 1 ≤ T + b)).trans (by rw [Nat.add_div_right T hb_pos])
  have hT_le_qb : T ≤ q * b := by
    have hdm := Nat.div_add_mod (T + b - 1) b
    have hml := Nat.mod_lt (T + b - 1) hb_pos
    have hmul : b * ((T + b - 1) / b) = q * b := Nat.mul_comm b q
    omega
  have hqb_le_2T : q * b ≤ 2 * T := by
    have h1 := Nat.mul_le_mul_right b hq_le_Tb1
    have h2 := Nat.div_mul_le_self T b
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hq_le_T : q ≤ T := by
    have h1 : T + b - 1 ≤ b * T + (b - 1) := by
      have := Nat.le_mul_of_pos_left T hb_pos
      omega
    have h2 : (b * T + (b - 1)) / b = T := by
      rw [Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), add_zero]
    exact (Nat.div_le_div_right h1).trans_eq h2
  have hqsz_le : q.size ≤ T.size := Nat.size_le_size hq_le_T
  have hls_le_sz1 : Nat.logStar T + 1 ≤ T.size + 2 := by
    have h1 := (Nat.logStar_mono (Nat.lt_size_self T).le).trans (logStar_two_pow_le T.size)
    have h2 := Nat.logStar_le_self T.size
    omega
  have hls_le_sq : Nat.logStar T + 1 ≤ (T.size + 1) ^ 2 := by
    rw [sq]
    nlinarith
  have hTb_div_ls : (T / b) * (T.size + 1) ^ dScan ≤ T / (Nat.logStar T + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <|
      calc (T / b) * (T.size + 1) ^ dScan * (Nat.logStar T + 1)
          ≤ (T / b) * (T.size + 1) ^ dScan * (T.size + 1) ^ 2 := Nat.mul_le_mul_left _ hls_le_sq
        _ = (T / b) * b := by
            dsimp only [b]
            rw [pow_add]
            ring
        _ ≤ T := Nat.div_mul_le_self T b
  refine ⟨hb_pos, hq_ge, hN₀_pos.trans hq_ge, hT_le_qb, hqb_le_2T, ?_, ?_,
    choose_ppst_params_loc_bound (hC_sz_loc T) hqsz_le hls_le_sz1, ?_, ?_⟩
  · have hmul_ls : T / b ≤ T / (Nat.logStar T + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr <|
        (Nat.mul_le_mul_left _ (hls_le_sq.trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans (Nat.div_mul_le_self T b)
    omega
  · calc (q + 1) * (q.size + 1) ^ dScan
        ≤ (2 * (T / b)) * (T.size + 1) ^ dScan :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) dScan)
      _ = 2 * ((T / b) * (T.size + 1) ^ dScan) := by ring
      _ ≤ 2 * (T / (Nat.logStar T + 1)) := Nat.mul_le_mul_left 2 hTb_div_ls
      _ ≤ 8 * (T / (Nat.logStar T + 1)) := by omega
  · exact (by omega : q.size + 1 ≤ T.size + 1).trans (Nat.le_self_pow (by omega) _)
  · have h1 : Nat.logStar T ≤ Nat.logStar (T / b) + 1 := hls_div T hT_ge_ls
    have h2 := Nat.logStar_mono hTb_le_q
    omega

private lemma choose_ppst_params_small {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) {dScan dLoc T₀ C_loc_fac T : ℕ}
    (x : List Bool) (hT_pos : 1 ≤ T) (hsmall : T < T₀) :
    let C_small := (T₀ + 2) * (T₀ + 2) ^ dScan + (T₀ + 4) ^ dLoc +
      256 * (k + 2) * (T₀ + 2) ^ 2 + 64
    ∃ (b q : ℕ), 1 ≤ b ∧ ∃ hq : 1 ≤ q, T ≤ q * b ∧
      q ≤ 2 * (T / (Nat.logStar T + 1)) + C_small ∧
      (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) + C_small ∧
      (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
      ∃ (J : Finset (Fin q)),
        ⟨q - 1, by omega⟩ ∈ J ∧
        (#J) * (b + q.size + 1) ≤
          256 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
        ∀ v : Fin q,
          #(ancestorsAvoiding (scheduleMultiPushdownGraph
            ((MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
              (Cfg.init M.q₀ x))) J v) * (b + q.size + 1) ≤
            512 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small := by
  intro C_small
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  have hsz : T.size ≤ T := Nat.size_le.mpr Nat.lt_two_pow_self
  have hsq_le : (T₀ + 2) ^ 2 ≤ 256 * (k + 2) * (T₀ + 2) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨1, T, le_rfl, hT_pos, by rw [mul_one], ?_, ?_, ?_,
    Finset.univ, Finset.mem_univ _, ?_, fun v => ?_⟩
  · have h1 : T ≤ (T₀ + 2) ^ 2 :=
      (by omega : T ≤ T₀ + 2).trans (Nat.le_self_pow (by decide) _)
    dsimp only [C_small]
    omega
  · have h1 := Nat.mul_le_mul (by omega : T + 1 ≤ T₀ + 2)
      (Nat.pow_le_pow_left (by omega : T.size + 1 ≤ T₀ + 2) dScan)
    dsimp only [C_small]
    omega
  · have h1 := Nat.pow_le_pow_left (by omega : 1 + T.size + 1 ≤ T₀ + 4) dLoc
    dsimp only [C_small]
    omega
  · have h1 : #(Finset.univ : Finset (Fin T)) * (1 + T.size + 1) ≤ (T₀ + 2) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_fin, sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    dsimp only [C_small]
    omega
  · have hcard : #(ancestorsAvoiding (scheduleMultiPushdownGraph
        (P.schedule 1 T (List.replicate (T * 1) false) (Cfg.init M.q₀ x))) Finset.univ v) ≤ T :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    have h1 : #(ancestorsAvoiding (scheduleMultiPushdownGraph
        (P.schedule 1 T (List.replicate (T * 1) false) (Cfg.init M.q₀ x))) Finset.univ v) *
          (1 + T.size + 1) ≤ (T₀ + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (hcard.trans (by omega)) (by omega)
    change #(ancestorsAvoiding (scheduleMultiPushdownGraph
      (P.schedule 1 T (List.replicate (T * 1) false) (Cfg.init M.q₀ x))) Finset.univ v) * _ ≤ _
    dsimp only [C_small]
    omega

/-- Uniform PPST parameter choice `(b, q, J)` for any step bound `T ≥ 1`, separating the small
regime `T < T₀` (`b = 1, q = T, J = univ`) from the asymptotic regime `T ≥ T₀`
(`b = (T.size + 1) ^ (dScan + 2)`, `q = ⌈T / b⌉`, segregator `J` from
`exists_segregator_multiPushdown_logStar`). -/
private lemma choose_ppst_params {k : ℕ} {State : Type}
    (M : MultiTapeTM k Bool State) (dScan dLoc : ℕ) (hdLoc : 1 ≤ dLoc) :
    ∃ (C_loc_fac C_small : ℕ), 1 ≤ C_loc_fac ∧
      ∀ (x : List Bool) (T : ℕ), 1 ≤ T →
        ∃ (b q : ℕ), 1 ≤ b ∧ ∃ hq : 1 ≤ q, T ≤ q * b ∧
          q ≤ 2 * (T / (Nat.logStar T + 1)) + C_small ∧
          (q + 1) * (q.size + 1) ^ dScan ≤ 8 * (T / (Nat.logStar T + 1)) + C_small ∧
          (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
          ∃ (J : Finset (Fin q)),
            ⟨q - 1, by omega⟩ ∈ J ∧
            (#J) * (b + q.size + 1) ≤
              256 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small ∧
            ∀ v : Fin q,
              #(ancestorsAvoiding (scheduleMultiPushdownGraph
                ((MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
                  (Cfg.init M.q₀ x))) J v) * (b + q.size + 1) ≤
                512 * (k + 2) * C_loc_fac * (T / (Nat.logStar T + 1) + 1) + C_small := by
  obtain ⟨N₀_seg, hN₀_pos, hSeg⟩ :=
    exists_segregator_multiPushdown_logStar (r := 2 * k + 1)
  obtain ⟨N₀_ls, hls_div⟩ := exists_logStar_div_size_pow (dScan + 2)
  obtain ⟨C_sz_loc, hC_sz_loc⟩ := exists_pow_length_encNat_le ((dScan + 2) * dLoc + dLoc + 2)
  obtain ⟨C_sz_b, hC_sz_b⟩ := exists_pow_length_encNat_le (dScan + 4)
  let T₀ : ℕ := max N₀_ls (max (2 ^ (2 * C_sz_b * (N₀_seg + 4) + 4)) 16)
  let C_loc_fac : ℕ := 2 ^ (dLoc + 2) * C_sz_loc + 8
  let C_small : ℕ := (T₀ + 2) * (T₀ + 2) ^ dScan + (T₀ + 4) ^ dLoc +
    256 * (k + 2) * (T₀ + 2) ^ 2 + 64
  refine ⟨C_loc_fac, C_small, by dsimp only [C_loc_fac]; omega, fun x T hT_pos => ?_⟩
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  by_cases hsmall : T < T₀
  · exact choose_ppst_params_small M x hT_pos hsmall
  · have hT_ge₀ : T₀ ≤ T := Nat.le_of_not_lt hsmall
    obtain ⟨hb_pos, hq_ge, hq_pos, hT_le_qb, hqb_le_2T, hq_b, hscan_b, hloc_b, hsz_le_b, hls_q⟩ :=
      choose_ppst_params_arith hN₀_pos hls_div hC_sz_loc hC_sz_b
        ((le_max_left _ _).trans hT_ge₀)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge₀)
        (((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge₀)
    set b := (T.size + 1) ^ (dScan + 2)
    set q := (T + b - 1) / b
    set Q := T / (Nat.logStar T + 1) + 1
    have hb_le_Tls : b ≤ C_loc_fac * Q :=
      ((by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)).trans hloc_b
    set G := scheduleMultiPushdownGraph
      (P.schedule b q (List.replicate (q * b) false) (Cfg.init M.q₀ x))
    obtain ⟨J, hlast, hJ_card, hanc_card⟩ := hSeg q hq_ge G
    have hq_div_b (c : ℕ) : (c * q / (Nat.logStar q + 1)) * (2 * b) ≤ 8 * c * Q := by
      have h1 : (c * q / (Nat.logStar q + 1)) * (2 * b) * (Nat.logStar T + 1) ≤ 8 * c * T :=
        calc (c * q / (Nat.logStar q + 1)) * (2 * b) * (Nat.logStar T + 1)
            ≤ (c * q / (Nat.logStar q + 1)) * (2 * b) * (2 * (Nat.logStar q + 1)) :=
              Nat.mul_le_mul_left _ hls_q
          _ = 4 * ((c * q / (Nat.logStar q + 1)) * (Nat.logStar q + 1)) * b := by ring
          _ ≤ 4 * (c * q) * b :=
              Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _))
          _ = 4 * c * (q * b) := by ring
          _ ≤ 4 * c * (2 * T) := Nat.mul_le_mul_left _ hqb_le_2T
          _ = 8 * c * T := by ring
      have hdm := Nat.div_add_mod T (Nat.logStar T + 1)
      have hml := Nat.mod_lt T (Nat.succ_pos (Nat.logStar T))
      have hTle : T ≤ (Nat.logStar T + 1) * Q := by
        dsimp only [Q]
        rw [Nat.mul_add, Nat.mul_one]
        linarith
      exact ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr h1).trans
        (Nat.div_le_of_le_mul ((Nat.mul_le_mul_left (8 * c) hTle).trans_eq (by
          rw [Nat.succ_eq_add_one]; ring)))
    have hCf_pos : 1 ≤ C_loc_fac := by dsimp only [C_loc_fac]; omega
    have hseg_bound (x c1 c2 m : ℕ) (hx : x ≤ c1 * q / (Nat.logStar q + 1) + c2)
        (hc1 : 8 * c1 ≤ m * (k + 2)) (hc2 : 2 * c2 ≤ m * (k + 2)) :
        x * (b + q.size + 1) ≤ (2 * m) * (k + 2) * C_loc_fac * Q + C_small := by
      have h1 := Nat.mul_le_mul hx (by omega : b + q.size + 1 ≤ 2 * b)
      have h2 := hq_div_b c1
      rw [Nat.add_mul] at h1
      have hA : 8 * c1 * Q ≤ m * (k + 2) * C_loc_fac * Q :=
        Nat.mul_le_mul_right Q (hc1.trans (Nat.le_mul_of_pos_right _ hCf_pos))
      have hB : c2 * (2 * b) ≤ m * (k + 2) * C_loc_fac * Q :=
        calc c2 * (2 * b) = 2 * c2 * b := by ring
          _ ≤ 2 * c2 * (C_loc_fac * Q) := Nat.mul_le_mul_left _ hb_le_Tls
          _ ≤ (m * (k + 2)) * (C_loc_fac * Q) := Nat.mul_le_mul_right _ hc2
          _ = m * (k + 2) * C_loc_fac * Q := by ring
      have hexp : (2 * m) * (k + 2) * C_loc_fac * Q =
          m * (k + 2) * C_loc_fac * Q + m * (k + 2) * C_loc_fac * Q := by ring
      omega
    change (b + q.size + 1) ^ dLoc ≤ C_loc_fac * Q at hloc_b
    refine ⟨b, q, hb_pos, hq_pos, hT_le_qb, by omega, by omega, by omega, J, hlast, ?_, fun v => ?_⟩
    · exact hseg_bound _ (8 * (2 * k + 1 + 1)) 2 128 hJ_card (by omega) (by omega)
    · exact hseg_bound _ (16 * (2 * k + 1)) 1 256 (by simpa only [Nat.add_comm 1] using hanc_card v)
        (by omega) (by omega)

private lemma ppst_table_pair_len_bound {Cv M C_small b qSize card Q : ℕ}
    (hQ1 : 1 ≤ Q) (hcard : card * (b + qSize + 1) ≤ M * Q + C_small) :
    2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1) ≤
      ((2 * Cv + 6) * (M + C_small)) * Q := by
  have hQ : card * (b + qSize + 1) ≤ (M + C_small) * Q := by
    rw [Nat.add_mul]
    exact hcard.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ1) _)
  have h1 : card * (2 * qSize + 1) ≤ 2 * (card * (b + qSize + 1)) := by
    calc card * (2 * qSize + 1) ≤ card * (2 * (b + qSize + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (card * (b + qSize + 1)) := by ring
  have h2 : card * (2 * (Cv * (b + 1)) + 1) ≤ (2 * Cv + 2) * (card * (b + qSize + 1)) := by
    have hb : 2 * (Cv * (b + 1)) + 1 ≤ (2 * Cv + 2) * (b + qSize + 1) := by nlinarith
    calc card * (2 * (Cv * (b + 1)) + 1) ≤ card * ((2 * Cv + 2) * (b + qSize + 1)) :=
          Nat.mul_le_mul_left _ hb
      _ = (2 * Cv + 2) * (card * (b + qSize + 1)) := by ring
  have htot : 2 * (card * (2 * qSize + 1)) + card * (2 * (Cv * (b + 1)) + 1) ≤
      (2 * Cv + 6) * (card * (b + qSize + 1)) := by
    have : 2 * (2 * (card * (b + qSize + 1))) + (2 * Cv + 2) * (card * (b + qSize + 1)) =
        (2 * Cv + 6) * (card * (b + qSize + 1)) := by ring
    omega
  exact htot.trans ((Nat.mul_le_mul_left _ hQ).trans_eq (by ring))

private lemma ppst_wit_len_le_K {Ccore C_loc_fac C_small cM' C_wit K n t_div T_div len : ℕ}
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hcore : len ≤ C_wit * (T_div + 1)) :
    len ≤ K * (n + t_div) + K := by
  have h1 : T_div + 1 ≤ (3 * cM' + 4) * (n + t_div + 1) := by
    have hexp : (3 * cM' + 4) * (n + t_div + 1) =
        (3 * cM' + 4) * n + 3 * (cM' * t_div) + 4 * t_div + 3 * cM' + 4 := by ring
    omega
  have h2 : C_wit * (T_div + 1) ≤ (C_wit * (3 * cM' + 4)) * (n + t_div + 1) :=
    (Nat.mul_le_mul_left C_wit h1).trans_eq (by ring)
  have hCK : C_wit * (3 * cM' + 4) ≤ K := by
    rw [hK]
    have h1' : C_wit ≤ (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) := by
      calc C_wit ≤ 64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256 := by omega
        _ ≤ (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) :=
            Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.mul_le_mul_right (3 * cM' + 4) h1').trans (Nat.le_add_right _ _)
  have h3 := (hcore.trans h2).trans (Nat.mul_le_mul_right _ hCK)
  rw [Nat.mul_add, Nat.mul_one] at h3
  exact h3

private lemma ppst_table_coef_le {m k Cv Cmv C_loc_fac C_small : ℕ} (hm : 1 ≤ m) :
    (2 * Cv + 6) * (m * (k + 2) * C_loc_fac + C_small) ≤
      (2 * m) * ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) := by
  have h1 : m * (k + 2) * C_loc_fac + C_small ≤ m * (k + 2) * (C_loc_fac + C_small + 64) := by
    have : C_small ≤ m * (k + 2) * C_small :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hm (by omega))
    have hmul : m * (k + 2) * (C_loc_fac + C_small + 64) =
        m * (k + 2) * C_loc_fac + m * (k + 2) * C_small + m * (k + 2) * 64 := by ring
    omega
  calc (2 * Cv + 6) * (m * (k + 2) * C_loc_fac + C_small)
      ≤ (2 * (Cv + Cmv + 16)) * (m * (k + 2) * (C_loc_fac + C_small + 64)) :=
        Nat.mul_le_mul (by omega) h1
    _ = (2 * m) * ((k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)) := by ring

private lemma ppst_u1_len_bound {k Cv Cmv Ccore dLoc C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div b q cardJ lenB lenS lenJI lenJV u1Len : ℕ}
    (hdLoc : 1 ≤ dLoc)
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hq_b : q ≤ 2 * T_div + C_small)
    (hloc_b : (b + q.size + 1) ^ dLoc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hJ_b : cardJ * (b + q.size + 1) ≤ 256 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenB : lenB ≤ b) (hlenS : lenS ≤ q * (2 * Cmv + 1))
    (hlenJI : lenJI ≤ cardJ * (2 * q.size + 1))
    (hlenJV : lenJV ≤ cardJ * (2 * (Cv * (b + 1)) + 1))
    (hu1_eq : u1Len = 2 * lenB + 1 + (2 * lenS + 1 + (2 * lenJI + 1 + lenJV))) :
    u1Len ≤ C_wit * (T_div + 1) ∧ u1Len ≤ K * (n + t_div) + K := by
  set Q := T_div + 1
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hb_le_loc : b ≤ (b + q.size + 1) ^ dLoc :=
    (by omega : b ≤ b + q.size + 1).trans (Nat.le_self_pow (by omega) _)
  have hb_Q : b ≤ (C_loc_fac + C_small) * Q := by
    have : C_loc_fac * Q + C_small ≤ (C_loc_fac + C_small) * Q := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ1) _
    exact (hb_le_loc.trans hloc_b).trans this
  have hq_Q : q ≤ (2 + C_small) * Q := by
    have h1 : 2 * T_div + C_small ≤ 2 * Q + C_small * Q :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_succ _)) (Nat.le_mul_of_pos_right _ hQ1)
    rw [← Nat.add_mul] at h1
    exact hq_b.trans h1
  have hσ_Q : q * (2 * Cmv + 1) ≤ ((2 + C_small) * (2 * Cmv + 1)) * Q := by
    calc q * (2 * Cmv + 1) ≤ ((2 + C_small) * Q) * (2 * Cmv + 1) := Nat.mul_le_mul_right _ hq_Q
      _ = ((2 + C_small) * (2 * Cmv + 1)) * Q := by ring
  have hJtot_Q := ppst_table_pair_len_bound (Cv := Cv) (M := 256 * (k + 2) * C_loc_fac) hQ1 hJ_b
  have hcoef : 2 * (C_loc_fac + C_small) + 2 * ((2 + C_small) * (2 * Cmv + 1)) +
      (2 * Cv + 6) * (256 * (k + 2) * C_loc_fac + C_small) + 4 ≤ C_wit := by
    set B := (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
    have h2 : (2 * Cv + 6) * (256 * (k + 2) * C_loc_fac + C_small) ≤ 512 * B :=
      ppst_table_coef_le (m := 256) (by decide)
    have h3 : 2 * ((2 + C_small) * (2 * Cmv + 1)) ≤ 4 * B := by
      have hk2 : 1 ≤ k + 2 := by omega
      calc 2 * ((2 + C_small) * (2 * Cmv + 1)) = (4 * Cmv + 2) * (2 + C_small) := by ring
        _ ≤ (4 * (Cv + Cmv + 16)) * (C_loc_fac + C_small + 64) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (k + 2) * ((4 * (Cv + Cmv + 16)) * (C_loc_fac + C_small + 64)) :=
            Nat.le_mul_of_pos_left _ hk2
        _ = 4 * B := by dsimp only [B]; ring
    have h4 : 2 * (C_loc_fac + C_small) + 4 ≤ 2 * B := by
      have hk2 : 1 ≤ k + 2 := by omega
      have hcv : 1 ≤ Cv + Cmv + 16 := by omega
      calc 2 * (C_loc_fac + C_small) + 4 ≤ 2 * (C_loc_fac + C_small + 64) := by omega
        _ ≤ ((k + 2) * (Cv + Cmv + 16)) * (2 * (C_loc_fac + C_small + 64)) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hk2 hcv)
        _ = 2 * B := by dsimp only [B]; ring
    have hCwB : C_wit = 4096 * B := by rw [hC_wit]; dsimp only [B]; ring
    omega
  have hcore : u1Len ≤ C_wit * Q := by
    have hsum_le : u1Len ≤ (2 * (C_loc_fac + C_small) + 2 * ((2 + C_small) * (2 * Cmv + 1)) +
        (2 * Cv + 6) * (256 * (k + 2) * C_loc_fac + C_small) + 4) * Q := by
      rw [hu1_eq]
      exact u1_len_arith (hlenB.trans hb_Q) (hlenS.trans hσ_Q) hlenJI hlenJV hJtot_Q hQ1
    exact hsum_le.trans (Nat.mul_le_mul_right Q hcoef)
  exact ⟨hcore, ppst_wit_len_le_K hK hT_div_le hcore⟩

private lemma ppst_u3_len_bound {k Cv Cmv Ccore C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div b q cardA lenAI lenAV u3Len : ℕ}
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hA_b : cardA * (b + q.size + 1) ≤ 512 * (k + 2) * C_loc_fac * (T_div + 1) + C_small)
    (hlenAI : lenAI ≤ cardA * (2 * q.size + 1))
    (hlenAV : lenAV ≤ cardA * (2 * (Cv * (b + 1)) + 1))
    (hu3_eq : u3Len = 2 * lenAI + 1 + lenAV) :
    u3Len ≤ C_wit * (T_div + 1) ∧ u3Len ≤ K * (n + t_div) + K := by
  set Q := T_div + 1
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hAtot_Q := ppst_table_pair_len_bound (Cv := Cv) (M := 512 * (k + 2) * C_loc_fac) hQ1 hA_b
  have hcoef : (2 * Cv + 6) * (512 * (k + 2) * C_loc_fac + C_small) + 1 ≤ C_wit := by
    set B := (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
    have h2 : (2 * Cv + 6) * (512 * (k + 2) * C_loc_fac + C_small) ≤ 1024 * B :=
      ppst_table_coef_le (m := 512) (by decide)
    have hBpos : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hCwB : C_wit = 4096 * B := by rw [hC_wit]; dsimp only [B]; ring
    omega
  have hcore : u3Len ≤ C_wit * Q := by
    have hsum_le : u3Len ≤ ((2 * Cv + 6) * (512 * (k + 2) * C_loc_fac + C_small) + 1) * Q := by
      rw [hu3_eq]
      exact u3_len_arith hlenAI hlenAV hAtot_Q hQ1
    exact hsum_le.trans (Nat.mul_le_mul_right Q hcoef)
  exact ⟨hcore, ppst_wit_len_le_K hK hT_div_le hcore⟩

private lemma ppst_runtime_bound {Ccore C_loc_fac C_small cM' C_wit K : ℕ}
    {n t_div T_div lenU1 lenU3 lenW2 lenW4 lenU lenIn scan loc tcore : ℕ}
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hT_div_le : T_div ≤ cM' * t_div + 2 * cM')
    (hu1 : lenU1 ≤ C_wit * (T_div + 1)) (hu3 : lenU3 ≤ C_wit * (T_div + 1))
    (hscan : scan ≤ 8 * T_div + C_small) (hloc : loc ≤ C_loc_fac * (T_div + 1) + C_small)
    (hlenU : lenU ≤ 32 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hlenIn : lenIn ≤ 4 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1))
    (hcore : tcore ≤ Ccore * (lenU + scan + loc)) :
    lenIn + tcore ≤ K * (n + (n + t_div) + lenW2 + lenW4 + 1) := by
  set Z := n + (n + t_div) + lenW2 + lenW4 + 1
  set Q := T_div + 1
  have hQ1 : 1 ≤ Q := Nat.succ_pos _
  have hT_step : Q ≤ (3 * cM' + 4) * Z := by
    have hexp : (3 * cM' + 4) * Z =
        (3 * cM' + 4) * (n + n + lenW2 + lenW4) +
          3 * (cM' * t_div) + 4 * t_div + 3 * cM' + 4 := by dsimp only [Z]; ring
    dsimp only [Q]; omega
  have hscan_Q : scan ≤ (8 + C_small) * Q := by
    have h1 : 8 * T_div + C_small ≤ 8 * Q + C_small * Q :=
      Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.le_succ _)) (Nat.le_mul_of_pos_right _ hQ1)
    rw [← Nat.add_mul] at h1
    exact hscan.trans h1
  have hloc_Q : loc ≤ (C_loc_fac + C_small) * Q := by
    rw [Nat.add_mul]
    exact hloc.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hQ1) _)
  have hlen_U' : lenU ≤ 32 * Z + (64 * C_wit) * Q := by
    have h1 : 32 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1) =
        32 * (n + lenW2 + lenW4 + 1) + 32 * lenU1 + 32 * lenU3 := by ring
    have h2 : 32 * (n + lenW2 + lenW4 + 1) ≤ 32 * Z :=
      Nat.mul_le_mul_left 32 (by dsimp only [Z]; omega)
    have h3 : 32 * lenU1 + 32 * lenU3 ≤ (64 * C_wit) * Q := by
      have ha := Nat.mul_le_mul_left 32 hu1
      have hb := Nat.mul_le_mul_left 32 hu3
      have heq : 32 * (C_wit * Q) + 32 * (C_wit * Q) = (64 * C_wit) * Q := by ring
      dsimp only [Q] at ha hb heq ⊢; omega
    omega
  have hRHS_core : lenU + scan + loc ≤
      (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 128) * ((3 * cM' + 4) * Z) := by
    have hsum : lenU + scan + loc ≤ 32 * Z + (64 * C_wit + C_loc_fac + 2 * C_small + 8) * Q := by
      have heq : (64 * C_wit + C_loc_fac + 2 * C_small + 8) * Q =
          (64 * C_wit) * Q + (8 + C_small) * Q + (C_loc_fac + C_small) * Q := by ring
      omega
    have hstep1 : (64 * C_wit + C_loc_fac + 2 * C_small + 8) * Q ≤
        (64 * C_wit + C_loc_fac + 2 * C_small + 8) * ((3 * cM' + 4) * Z) :=
      Nat.mul_le_mul_left _ hT_step
    have h32Z : 32 * Z ≤ 32 * ((3 * cM' + 4) * Z) :=
      Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_left Z (by omega))
    have hcomb : 32 * ((3 * cM' + 4) * Z) +
        (64 * C_wit + C_loc_fac + 2 * C_small + 8) * ((3 * cM' + 4) * Z) ≤
        (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 128) * ((3 * cM' + 4) * Z) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlen_in' : lenIn ≤ (8 * C_wit + 4) * ((3 * cM' + 4) * Z) := by
    have h1 : 4 * (n + lenU1 + lenU3 + lenW2 + lenW4 + 1) =
        4 * (n + lenW2 + lenW4 + 1) + 4 * lenU1 + 4 * lenU3 := by ring
    have h2 : 4 * (n + lenW2 + lenW4 + 1) ≤ 4 * ((3 * cM' + 4) * Z) := by
      calc 4 * (n + lenW2 + lenW4 + 1) ≤ 4 * Z :=
            Nat.mul_le_mul_left 4 (by dsimp only [Z]; omega)
        _ ≤ 4 * ((3 * cM' + 4) * Z) :=
            Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left Z (by omega))
    have h3 : 4 * lenU1 + 4 * lenU3 ≤ (8 * C_wit) * ((3 * cM' + 4) * Z) := by
      have ha := Nat.mul_le_mul_left 4 hu1
      have hb := Nat.mul_le_mul_left 4 hu3
      have heq : 4 * (C_wit * Q) + 4 * (C_wit * Q) = (8 * C_wit) * Q := by ring
      have hq' := Nat.mul_le_mul_left (8 * C_wit) hT_step
      dsimp only [Q] at ha hb heq hq' ⊢; omega
    rw [Nat.add_mul]; omega
  have hcore' : tcore ≤
      Ccore * ((64 * C_wit + 64 * C_loc_fac + 64 * C_small + 128) * ((3 * cM' + 4) * Z)) :=
    hcore.trans (Nat.mul_le_mul_left Ccore hRHS_core)
  have h1 : (8 * C_wit + 4) * ((3 * cM' + 4) * Z) ≤
      (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * ((3 * cM' + 4) * Z) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : Ccore * ((64 * C_wit + 64 * C_loc_fac + 64 * C_small + 128) * ((3 * cM' + 4) * Z)) ≤
      Ccore * ((64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * ((3 * cM' + 4) * Z)) :=
    Nat.mul_le_mul_left Ccore (Nat.mul_le_mul_right _ (by omega))
  have h3 : (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * ((3 * cM' + 4) * Z) +
      Ccore * ((64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * ((3 * cM' + 4) * Z)) ≤
      ((Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
        (3 * cM' + 4)) * Z := by
    set B := (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) * ((3 * cM' + 4) * Z)
    have heq1 : B + Ccore * B = (Ccore + 1) * B := by ring
    have heq2 : ((Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
        (3 * cM' + 4)) * Z = (Ccore + 16) * B := by dsimp only [B]; ring
    rw [heq1, heq2]
    exact Nat.mul_le_mul_right B (by omega)
  have h4 : ((Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4)) * Z ≤ K * Z := Nat.mul_le_mul_right Z (by omega)
  omega

private lemma scan_encSchedule_eq {k q : ℕ} (σ : Schedule k q) (u : Fin q) :
    let σFrames := (List.ofFn σ).map (encFinite (MoveVec k))
    (scanPosAt k u.val σFrames).savedPos = scheduleBlock σ u.val ∧
    (scanPosAt k u.val σFrames).savedMove = σ u ∧
    ∀ h d, scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σFrames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σFrames
  have hσ_len : σFrames.length = q := by simp [σFrames]
  have hsched_eq (i : Fin q) :
      scheduleOfFrames k σFrames (i.cast hσ_len.symm) = σ i := by
    simp only [scheduleOfFrames, σFrames, Fin.val_cast, List.getElem_map, List.getElem_ofFn,
      decodeMoveVec_enc]
  have hblk_sched (j : ℕ) (hj : j ≤ q) :
      scheduleBlock (scheduleOfFrames k σFrames) j = scheduleBlock σ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext head
      rw [scheduleBlock_succ _ (by rw [hσ_len]; omega), scheduleBlock_succ _ (by omega),
        ih (by omega), show scheduleOfFrames k σFrames ⟨j, by rw [hσ_len]; omega⟩ =
          σ ⟨j, by omega⟩ from hsched_eq ⟨j, by omega⟩]
  have hsp_inv := scanPos_foldl_inv k σFrames u.val q (by rw [hσ_len])
  have htake : σFrames.take q = σFrames := by
    rw [← hσ_len, List.take_length]
  rw [htake] at hsp_inv
  obtain ⟨hJu', hδu'⟩ := hsp_inv.2.2.2.2.2 u.isLt
  refine ⟨hJu'.trans (hblk_sched u.val u.isLt.le), hδu'.trans (hsched_eq u), fun h d => ?_⟩
  have h1 := scanPrevAt_eq_prevSlot k σFrames (u.cast hσ_len.symm) h d
  have hfun : (fun h' => scheduleBlock (scheduleOfFrames k σFrames) u.val (some h')) =
      fun h' => scheduleBlock σ u.val (some h') :=
    funext fun h' => congrFun (hblk_sched u.val u.isLt.le) (some h')
  dsimp only [Fin.val_cast] at h1
  rw [hfun] at h1
  rw [h1]
  have hpb_eq (i : Fin q) (d' : Fin 3) :
      portBlock (scheduleOfFrames k σFrames) (i.cast hσ_len.symm) h d' = portBlock σ i h d' := by
    simp only [portBlock, Fin.val_cast, congrFun (hblk_sched i.val i.isLt.le) (some h)]
  have hin_eq (i j : Fin q) (d' : Fin 3) :
      InWindow (scheduleOfFrames k σFrames) h
        (portBlock (scheduleOfFrames k σFrames) (i.cast hσ_len.symm) h d') (j.cast hσ_len.symm) ↔
      InWindow σ h (portBlock σ i h d') j := by
    simp only [InWindow, hpb_eq, Fin.val_cast, congrFun (hblk_sched j.val j.isLt.le) (some h)]
  cases hleft : prevSlot σ u h d with
  | none =>
    rw [Option.map_none, Option.map_eq_none_iff, prevSlot_eq_none_iff]
    intro j hj
    have hj_cast : (j.cast hσ_len).cast hσ_len.symm = j := Fin.ext rfl
    rw [← hj_cast]
    exact (hin_eq u (j.cast hσ_len) d).not.mpr (prevSlot_eq_none_iff.mp hleft (j.cast hσ_len) hj)
  | some p' =>
    obtain ⟨u', d'⟩ := p'
    obtain ⟨hu'u, hpb', hbet'⟩ := prevSlot_eq_some_iff.mp hleft
    have hres : prevSlot (scheduleOfFrames k σFrames) (u.cast hσ_len.symm) h d =
        some (u'.cast hσ_len.symm, d') := by
      refine prevSlot_eq_some_iff.mpr ⟨Fin.lt_def.mpr hu'u, ?_, fun m hm1 hm2 => ?_⟩
      · rw [hpb_eq u' d', hpb_eq u d, hpb']
      · have hm_cast : (m.cast hσ_len).cast hσ_len.symm = m := Fin.ext rfl
        rw [← hm_cast]
        exact (hin_eq u (m.cast hσ_len) d).not.mpr (hbet' (m.cast hσ_len) hm1 hm2)
    rw [hres, Option.map_some, Option.map_some]
    rfl

private lemma lookupInTable_finset_mem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∈ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = some (encEpochView (f w)) := by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hw)
  have hex : ∃ p, findPosByVal w.val ((S.toList.map Fin.val).map encNat) = some p := by
    refine findPosByVal_eq_some_of_mem ⟨⟨j, by simpa only [List.length_map] using hj⟩, ?_⟩
    simp only [List.getElem_map, hjeq]
    exact Decoder.nat.decode_enc w.val
  obtain ⟨p, hp⟩ := hex
  obtain ⟨hplt, hval, -⟩ := findPosByVal_eq_some_iff.mp hp
  simp only [List.length_map, List.getElem_map] at hplt hval
  rw [show ofBits (encNat (S.toList[p]).val) = (S.toList[p]).val from
    Decoder.nat.decode_enc _] at hval
  have hplt' : p < ((S.toList.map f).map encEpochView).length := by
    simpa only [List.length_map] using hplt
  rw [lookupInTable, hp, Option.map_some, fetchAt_eq_getElem hplt', List.getElem_map,
    List.getElem_map, Fin.ext hval]

private lemma lookupInTable_finset_notMem {k q : ℕ} {State : Type} [Finite State]
    (S : Finset (Fin q)) (f : Fin q → EpochView k State) {w : Fin q} (hw : w ∉ S) :
    lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) = none := by
  cases hJ : lookupInTable w.val ((S.toList.map Fin.val).map encNat)
      ((S.toList.map f).map encEpochView) with
  | none => rfl
  | some _ =>
    exfalso
    unfold lookupInTable at hJ
    rw [Option.map_eq_some_iff] at hJ
    obtain ⟨p, hp, -⟩ := hJ
    obtain ⟨hplt, hval, -⟩ := findPosByVal_eq_some_iff.mp hp
    simp only [List.length_map, List.getElem_map] at hplt hval
    rw [show ofBits (encNat (S.toList[p]).val) = (S.toList[p]).val from
      Decoder.nat.decode_enc _] at hval
    exact hw (Finset.mem_toList.mp (Fin.ext hval ▸ List.getElem_mem hplt))

private lemma ppst_complete_honest_and_len {k b q Cv : ℕ} {State : Type} [Finite State]
    (x : List Bool) (σ : Schedule k q) (J ASet : Finset (Fin q))
    (trueView : Fin q → EpochView k State)
    (hview_len : ∀ i : Fin q, (encEpochView (trueView i)).length ≤ Cv * (b + 1))
    (w₂ w₄ : List Bool) :
    let σList := List.ofFn σ
    let JIdxList := J.toList.map Fin.val
    let JViewList := J.toList.map trueView
    let AIdxList := ASet.toList.map Fin.val
    let AViewList := ASet.toList.map trueView
    let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
      (b, encList (encFinite (MoveVec k)) σList, encList encNat JIdxList,
        encList encEpochView JViewList)
    let u₃ := encProd encBits encBits (encList encNat AIdxList, encList encEpochView AViewList)
    let U := unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)
    U = ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
        JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
        ofBits w₂, ofBits w₄⟩ ∧
    U.Honest k Cv ∧
    (encPPSTUnpacked U).length ≤
      32 * (x.length + u₁.length + u₃.length + w₂.length + w₄.length + 1) := by
  intro σList JIdxList JViewList AIdxList AViewList u₁ u₃ U
  have hunpack : U = ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
      JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
      ofBits w₂, ofBits w₄⟩ := by
    simp only [U, unpackPPST, u₁, u₃, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, frames_encList,
      show ofBits (encNat b) = b from Decoder.nat.decode_enc b]
  have hσ_len : (σList.map (encFinite (MoveVec k))).length = q := by simp [σList]
  have hidx_max (S : Finset (Fin q)) :
      maxWordLen ((S.toList.map Fin.val).map encNat) ≤ q.size := by
    refine maxWordLen_le_of_forall fun w hw => ?_
    rw [List.mem_map] at hw
    obtain ⟨m, hm, rfl⟩ := hw
    rw [List.mem_map] at hm
    obtain ⟨i, -, rfl⟩ := hm
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size i.isLt.le
  have hview_all (S : Finset (Fin q)) :
      ∀ w ∈ (S.toList.map trueView).map encEpochView, w.length ≤ Cv * (b + 1) := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [List.mem_map] at hv
    obtain ⟨i, -, rfl⟩ := hv
    exact hview_len i
  have hidx_lt (S : Finset (Fin q)) :
      ∀ w ∈ (S.toList.map Fin.val).map encNat, ofBits w < q := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨m, hm, rfl⟩ := hw
    rw [List.mem_map] at hm
    obtain ⟨i, -, rfl⟩ := hm
    rw [show ofBits (encNat i.val) = i.val from Decoder.nat.decode_enc i.val]
    exact i.isLt
  refine ⟨hunpack, ?_, ?_⟩
  · rw [hunpack]
    refine ⟨?_, ?_, hσ_len.symm ▸ hidx_max J, hσ_len.symm ▸ hidx_max ASet, ?_,
      hview_all J, hview_all ASet, hσ_len.symm ▸ hidx_lt J, hσ_len.symm ▸ hidx_lt ASet⟩
    · rw [hσ_len, List.length_map, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ J).trans_eq (Fintype.card_fin q)
    · rw [hσ_len, List.length_map, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ ASet).trans_eq (Fintype.card_fin q)
    · refine maxWordLen_le_of_forall fun w hw => ?_
      rw [List.mem_map] at hw
      obtain ⟨m, -, rfl⟩ := hw
      exact (length_encFinite_lt m).le
  · rw [hunpack]
    have h1 : (encList encBits (σList.map (encFinite (MoveVec k)))).length =
        (encList (encFinite (MoveVec k)) σList).length := by rw [← encList_eq_encList_bits_map]
    have h2 : (encList encBits (JIdxList.map encNat)).length =
        (encList encNat JIdxList).length := by rw [← encList_eq_encList_bits_map]
    have h3 : (encList encBits (JViewList.map encEpochView)).length =
        (encList encEpochView JViewList).length := by rw [← encList_eq_encList_bits_map]
    have h4 : (encList encBits (AIdxList.map encNat)).length =
        (encList encNat AIdxList).length := by rw [← encList_eq_encList_bits_map]
    have h5 : (encList encBits (AViewList.map encEpochView)).length =
        (encList encEpochView AViewList).length := by rw [← encList_eq_encList_bits_map]
    have hu₁_d : u₁.length = 2 * (encNat b).length + 1 +
        (2 * (encList (encFinite (MoveVec k)) σList).length + 1 +
          (2 * (encList encNat JIdxList).length + 1 +
            (encList encEpochView JViewList).length)) := by
      simp only [u₁, length_encProd, encBits_apply]
    have hu₃_d : u₃.length = 2 * (encList encNat AIdxList).length + 1 +
        (encList encEpochView AViewList).length := by
      simp only [u₃, length_encProd, encBits_apply]
    have hw₂_sz := length_encNat_ofBits_le w₂
    have hw₄_sz := length_encNat_ofBits_le w₄
    simp only [encPPSTUnpacked_apply, length_encProd, encBits_apply, h1, h2, h3, h4, h5]
    omega

private lemma ppstVerifier_complete_eval {k b q T : ℕ} {State : Type}
    [Finite State] [DecidableEq State] (M : MultiTapeTM k Bool State) (x : List Bool)
    (hb_pos : 1 ≤ b) (hq_pos : 1 ≤ q) (hT_le_qb : T ≤ q * b)
    (hM_x : M.ComputesInTimeAndSpace x (encBool true) T T)
    (J : Finset (Fin q)) (hlast_mem : ⟨q - 1, by omega⟩ ∈ J) (w₂ w₄ : List Bool) :
    let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
    let coinsAll := List.replicate (q * b) false
    let σ : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
    let G := scheduleMultiPushdownGraph σ
    let trueRun (i : ℕ) := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
    let trueView (i : Fin q) : EpochView k State :=
      ⟨controlData ((trueRun (i.val + 1)).blockControl b),
       fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
    let JList := J.toList
    let v_fin : Fin q :=
      if h : ofBits w₂ < JList.length then JList[ofBits w₂] else ⟨q - 1, by omega⟩
    let ASet : Finset (Fin q) := ancestorsAvoiding G J v_fin
    let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
      (b, encList (encFinite (MoveVec k)) (List.ofFn σ), encList encNat (JList.map Fin.val),
        encList encEpochView (JList.map trueView))
    let u₃ := encProd encBits encBits
      (encList encNat (ASet.toList.map Fin.val), encList encEpochView (ASet.toList.map trueView))
    ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true := by
  intro P coinsAll σ G trueRun trueView JList v_fin ASet u₁ u₃
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  let σList := List.ofFn σ
  let JIdxList := JList.map Fin.val
  let JViewList := JList.map trueView
  let AList := ASet.toList
  let AIdxList := AList.map Fin.val
  let AViewList := AList.map trueView
  have hunpack : unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩) =
      ⟨x, b, σList.map (encFinite (MoveVec k)), JIdxList.map encNat,
        JViewList.map encEpochView, AIdxList.map encNat, AViewList.map encEpochView,
        ofBits w₂, ofBits w₄⟩ := by
    simp only [unpackPPST, u₁, u₃, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, frames_encList,
      show ofBits (encNat b) = b from Decoder.nat.decode_enc b]
    rfl
  have hlookup_prov (w : Fin q) (hw : w ∈ J ∨ w ∈ ASet) :
      lookupProvider w.val (JIdxList.map encNat) (JViewList.map encEpochView)
        (AIdxList.map encNat) (AViewList.map encEpochView) = some (encEpochView (trueView w)) := by
    unfold lookupProvider
    by_cases hwJ : w ∈ J
    · rw [lookupInTable_finset_mem J trueView hwJ]
    · rw [lookupInTable_finset_notMem J trueView hwJ,
        lookupInTable_finset_mem ASet trueView (hw.resolve_left hwJ)]
  rw [ppstVerifier, hunpack]
  dsimp only [ppstCore]
  have hσ_len : (σList.map (encFinite (MoveVec k))).length = q := by simp [σList]
  have hacc_last : checkAcceptRaw k State (encEpochView (trueView ⟨q - 1, by omega⟩)) = true := by
    rw [checkAcceptRaw, decide_eq_true_eq, (decoderEpochView k State).decode_enc]
    simp only [trueView, controlData, Cfg.blockControl, show q - 1 + 1 = q by omega]
    have hrun : trueRun q = M.runFrom (Cfg.init M.q₀ x) (q * b) :=
      BlockComputation.boundary_ofDeterministic (input := x) (b := b) (q := q) M le_rfl
    rw [OutputSummary.ofList_eq_accept_iff, hrun]
    exact (hM_x.runFrom_of_le hT_le_qb).2
  rw [hσ_len, ite_eq_right (Nat.ne_of_gt hb_pos), ite_eq_right (Nat.ne_of_gt hq_pos),
    lookupInTable_finset_mem J trueView hlast_mem]
  simp only [hacc_last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hiJ : ofBits w₂ < (JIdxList.map encNat).length
  · have hiJ_lt : ofBits w₂ < JList.length := by simpa only [JIdxList, List.length_map] using hiJ
    have hv_eq : ofBits (fetchAt (JIdxList.map encNat) (ofBits w₂)) = v_fin.val := by
      rw [fetchAt_eq_getElem hiJ]
      simp only [JIdxList, List.getElem_map, v_fin, dite_eq_left hiJ_lt]
      exact Decoder.nat.decode_enc _
    have hvJ_eq : fetchAt (JViewList.map encEpochView) (ofBits w₂) =
        encEpochView (trueView v_fin) := by
      rw [fetchAt_eq_getElem (by simpa only [JViewList, JIdxList, List.length_map] using hiJ)]
      simp only [JViewList, List.getElem_map, v_fin, dite_eq_left hiJ_lt]
    rw [show (!decide (ofBits w₂ < (JIdxList.map encNat).length)) = false by
        simp only [hiJ, decide_true, Bool.not_true],
      ite_eq_right Bool.false_ne_true, hv_eq, hvJ_eq,
      show (!decide (v_fin.val < q)) = false by simp only [v_fin.isLt, decide_true, Bool.not_true],
      ite_eq_right Bool.false_ne_true,
      lookupInTable_finset_mem ASet trueView (self_mem_ancestorsAvoiding G J v_fin)]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hiA : ofBits w₄ < (AIdxList.map encNat).length
    · have hiA_lt : ofBits w₄ < AList.length := by simpa only [AIdxList, List.length_map] using hiA
      let u_fin : Fin q := AList[ofBits w₄]
      have hu_mem : u_fin ∈ ASet := Finset.mem_toList.mp (List.getElem_mem hiA_lt)
      have hu_eq : ofBits (fetchAt (AIdxList.map encNat) (ofBits w₄)) = u_fin.val := by
        rw [fetchAt_eq_getElem hiA]
        simp only [AIdxList, List.getElem_map, u_fin]
        exact Decoder.nat.decode_enc _
      have huRaw_eq : fetchAt (AViewList.map encEpochView) (ofBits w₄) =
          encEpochView (trueView u_fin) := by
        rw [fetchAt_eq_getElem (by simpa only [AViewList, AIdxList, List.length_map] using hiA)]
        simp only [AViewList, List.getElem_map, u_fin]
      have hle_uv : u_fin.val ≤ v_fin.val := le_of_mem_ancestorsAvoiding G J hu_mem
      rw [show (!decide (ofBits w₄ < (AIdxList.map encNat).length)) = false by
          simp only [hiA, decide_true, Bool.not_true],
        ite_eq_right Bool.false_ne_true, hu_eq, huRaw_eq,
        show (!decide (u_fin.val ≤ v_fin.val)) = false by
          simp only [hle_uv, decide_true, Bool.not_true],
        ite_eq_right Bool.false_ne_true]
      obtain ⟨hJu_eq, hδu_eq, hprev_eq⟩ := scan_encSchedule_eq σ u_fin
      rw [hJu_eq, hδu_eq]
      refine checkLocalEpoch_complete M hb_pos x u_fin _ _ _ hprev_eq ?_
        (fun h d u' d' hpv => ?_) (fun h d hpv => ?_)
      · split_ifs with hu0
        · rfl
        · exact hlookup_prov ⟨u_fin.val - 1, by omega⟩
            (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
              (scheduleMultiPushdownGraph_adj_of_succ σ (by dsimp only; omega)))
      · rw [hprev_eq h d, hpv, Option.map_some]
        exact hlookup_prov u' (mem_or_mem_ancestorsAvoiding_of_adj G J hu_mem
          (scheduleMultiPushdownGraph_adj_of_prevSlot σ hpv))
      · rw [hprev_eq h d, hpv, Option.map_none]
    · simp only [hiA, decide_false, Bool.not_false, ↓reduceIte]
  · simp only [hiJ, decide_false, Bool.not_false, ↓reduceIte]

/-- Completeness of `ppstVerifier M` for an accepting input `x ∈ A`, parameterized over abstract
constants so arithmetic tactics stay lightweight and fast. -/
private theorem ppstVerifier_complete {k : ℕ} {State : Type} [Finite State] [DecidableEq State]
    {t : ℕ → ℕ} (M : MultiTapeTM k Bool State)
    {Tcore : PPSTUnpacked → ℕ}
    {Cv Cmv Ccore dScan dLoc C_loc_fac C_small cM' C_wit K : ℕ}
    (hCv : Cv = 4 * Nat.card (Option State) + 40 * (k + 1) + 20)
    (hCmv : Cmv = Nat.card (MoveVec k) + 8)
    (hdLoc : 1 ≤ dLoc)
    (hcM' : 1 ≤ cM')
    (hC_wit : C_wit = 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64))
    (hK : K = (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
      (3 * cM' + 4) + 256)
    (hCore_honest' : ∀ U : PPSTUnpacked, U.Honest k Cv →
      Tcore U ≤ Ccore * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
        (U.b + U.σFrames.length.size + 1) ^ dLoc))
    (x : List Bool)
    (hM_x : M.ComputesInTimeAndSpace x (encBool true) (cM' * (t x.length + 1))
      (cM' * (t x.length + 1)))
    (b q : ℕ) (hb_pos : 1 ≤ b) (hq_pos : 1 ≤ q)
    (hT_le_qb : cM' * (t x.length + 1) ≤ q * b)
    (hq_b : q ≤ 2 * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1)) + C_small)
    (hscan_b : (q + 1) * (q.size + 1) ^ dScan ≤
      8 * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1)) + C_small)
    (hloc_b : (b + q.size + 1) ^ dLoc ≤
      C_loc_fac * (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) +
        C_small)
    (J : Finset (Fin q)) (hlast_mem : ⟨q - 1, by omega⟩ ∈ J)
    (hJ_b : #J * (b + q.size + 1) ≤
      256 * (k + 2) * C_loc_fac *
        (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) + C_small)
    (hanc_b : ∀ v : Fin q,
      #(ancestorsAvoiding (scheduleMultiPushdownGraph
        ((MultiTapePTM.ofDeterministic M).schedule b q (List.replicate (q * b) false)
          (Cfg.init M.q₀ x))) J v) * (b + q.size + 1) ≤
        512 * (k + 2) * C_loc_fac *
          (cM' * (t x.length + 1) / (Nat.logStar (cM' * (t x.length + 1)) + 1) + 1) + C_small) :
    ∃ u₁ : List Bool,
      u₁.length ≤ K * ((encBits x).length + t (encBits x).length /
          (Nat.logStar (t (encBits x).length) + 1)) + K ∧
      ∀ w₂ : List Bool, ∃ u₃ : List Bool,
        u₃.length ≤ K * ((encBits x).length + t (encBits x).length /
            (Nat.logStar (t (encBits x).length) + 1)) + K ∧
        (∀ w₄ : List Bool, ppstVerifier M (x, ⟨u₁, w₂, u₃, w₄⟩) = true) ∧
        ∀ w₄ : List Bool,
          (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length +
              Tcore (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) ≤
            K * ((encBits x).length + ((encBits x).length + t (encBits x).length /
                (Nat.logStar (t (encBits x).length) + 1)) + w₂.length + w₄.length + 1) := by
  set n := x.length
  set T := cM' * (t n + 1)
  let P : MultiTapePTM k Bool State := MultiTapePTM.ofDeterministic M
  have : NeZero b := ⟨Nat.ne_of_gt hb_pos⟩
  let coinsAll := List.replicate (q * b) false
  let σ : Schedule k q := P.schedule b q coinsAll (Cfg.init M.q₀ x)
  let G := scheduleMultiPushdownGraph σ
  let trueRun (i : ℕ) : Cfg k Bool State x := P.intervalStart b coinsAll (Cfg.init M.q₀ x) i
  let trueView (i : Fin q) : EpochView k State :=
    ⟨controlData ((trueRun (i.val + 1)).blockControl b),
     fun h => windowCells b ((trueRun (i.val + 1)).windowContents b (scheduleBlock σ i.val) h)⟩
  have hview_len (i : Fin q) : (encEpochView (trueView i)).length ≤ Cv * (b + 1) := by
    rw [hCv]
    exact length_encEpochView_le b (trueView i) (fun _ => (ZMod.val_lt _).le)
      (fun h => by simp [trueView, windowCells])
  let σList := List.ofFn σ
  let JList := J.toList
  let JIdxList := JList.map Fin.val
  let JViewList := JList.map trueView
  let u₁ := encProd encNat (encProd encBits (encProd encBits encBits))
    (b, encList (encFinite (MoveVec k)) σList, encList encNat JIdxList,
      encList encEpochView JViewList)
  have hT_div_le : T / (Nat.logStar T + 1) ≤ cM' * (t n / (Nat.logStar (t n) + 1)) + 2 * cM' := by
    have htn_le : t n ≤ T := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcM')
    have h1 := Nat.div_le_div_left (a := T)
      (Nat.add_le_add_right (Nat.logStar_mono htn_le) 1) (Nat.succ_pos _)
    have hdm := Nat.div_add_mod (t n) (Nat.logStar (t n) + 1)
    have hml := Nat.mod_lt (t n) (Nat.succ_pos (Nat.logStar (t n)))
    have h2 : T ≤ (cM' * (t n / (Nat.logStar (t n) + 1)) + 2 * cM') * (Nat.logStar (t n) + 1) := by
      dsimp only [T]
      nlinarith
    exact h1.trans (Nat.div_le_of_le_mul (by rw [mul_comm]; exact h2))
  have hidx_enc_len (S : Finset (Fin q)) :
      (encList encNat (S.toList.map Fin.val)).length ≤ #S * (2 * q.size + 1) := by
    have h := length_encList_le encNat (S.toList.map Fin.val) (b := q.size) fun m hm => by
      rw [List.mem_map] at hm
      obtain ⟨i, -, rfl⟩ := hm
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size i.isLt.le
    simpa only [List.length_map, Finset.length_toList] using h
  have hview_enc_len (S : Finset (Fin q)) :
      (encList encEpochView (S.toList.map trueView)).length ≤ #S * (2 * (Cv * (b + 1)) + 1) := by
    have h := length_encList_le encEpochView (S.toList.map trueView) (b := Cv * (b + 1))
      fun v hv => by
      rw [List.mem_map] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact hview_len i
    simpa only [List.length_map, Finset.length_toList] using h
  have hσ_enc_len : (encList (encFinite (MoveVec k)) σList).length ≤ q * (2 * Cmv + 1) := by
    have h := length_encList_le (encFinite (MoveVec k)) σList (b := Cmv) fun m _ =>
      (length_encFinite_lt m).le.trans (by omega)
    simpa only [σList, List.length_ofFn] using h
  have hb_enc_len : (encNat b).length ≤ b := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨hu₁_len_core, hu₁_len_n⟩ := ppst_u1_len_bound (u1Len := u₁.length) hdLoc hC_wit hK
    hT_div_le hq_b hloc_b hJ_b hb_enc_len hσ_enc_len (hidx_enc_len J) (hview_enc_len J)
    (by
      simp only [u₁, length_encProd, encBits_apply]
      rfl)
  refine ⟨u₁, by simpa only [encBits_apply] using hu₁_len_n, fun w₂ => ?_⟩
  let v_fin : Fin q := if h : ofBits w₂ < JList.length then JList[ofBits w₂] else ⟨q - 1, by omega⟩
  let ASet : Finset (Fin q) := ancestorsAvoiding G J v_fin
  let u₃ := encProd encBits encBits
    (encList encNat (ASet.toList.map Fin.val), encList encEpochView (ASet.toList.map trueView))
  obtain ⟨hu₃_len_core, hu₃_len_n⟩ := ppst_u3_len_bound (u3Len := u₃.length) hC_wit hK hT_div_le
    (hanc_b v_fin) (hidx_enc_len ASet) (hview_enc_len ASet)
    (by simp only [u₃, length_encProd, encBits_apply])
  refine ⟨u₃, by simpa only [encBits_apply] using hu₃_len_n,
    fun w₄ => ppstVerifier_complete_eval M x hb_pos hq_pos hT_le_qb hM_x J hlast_mem w₂ w₄,
    fun w₄ => ?_⟩
  obtain ⟨hunpack, hHonest, hlen_U⟩ :=
    ppst_complete_honest_and_len x σ J ASet trueView hview_len w₂ w₄
  have hcore := hCore_honest' (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)) hHonest
  rw [show (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).σFrames.length = q by rw [hunpack]; simp,
    show (unpackPPST (x, ⟨u₁, w₂, u₃, w₄⟩)).b = b by rw [hunpack]] at hcore
  have hlen_in : (encProd encBits encSigmaFourWitness (x, ⟨u₁, w₂, u₃, w₄⟩)).length ≤
      4 * (n + u₁.length + u₃.length + w₂.length + w₄.length + 1) := by
    simp only [length_encProd, encBits_apply, length_encSigmaFourWitness]
    omega
  simpa only [encBits_apply] using ppst_runtime_bound hK hT_div_le hu₁_len_core hu₃_len_core
    hscan_b hloc_b hlen_U hlen_in hcore

/-- **PPST (1983) `Σ₄TIME` speedup:** every language decided by a deterministic multitape Turing
machine in time `t(n)` belongs to `SigmaKTIME 4` in time
`O(n + t(n) / (Nat.logStar (t n) + 1))`
[Paul, Pippenger, Szemerédi, and Trotter, FOCS 1983][PaulPippengerSzemerediTrotter1983].

Compared with the paper's `DTIME(t(n) log* t(n)) ⊆ Σ₄TIME(t(n))` (equivalently
`DTIME(t(n)) ⊆ Σ₄TIME(t(n) / log* t(n))`) for time-constructible `t(n) ≥ n`, this statement
requires no time-constructibility hypothesis on `t` (the existential witness supplies the block
parameters `b` and `q` directly and the verifier is clocked linearly on the encoded input via
`mem_SigmaKTIME_of_honest_time_le`), and includes the explicit `n +` term so the bound holds without
assuming `t(n) ≥ n` (absorbing linear input-reading time). -/
theorem DTIME_subset_SigmaFourTIME_div_logStar {t : ℕ → ℕ} :
    DTIME encBits t ⊆ SigmaKTIME 4 encBits (fun n => n + t n / (Nat.logStar (t n) + 1)) := by
  intro A hA
  obtain ⟨cM, ⟨k, State, hfin, M, hM⟩, -⟩ := computableInO_indicator_of_mem_DTIME hA
  let _ : Finite State := hfin
  let _ : DecidableEq State := Classical.decEq State
  let Cv : ℕ := 4 * Nat.card (Option State) + 40 * (k + 1) + 20
  obtain ⟨Tcore, Score, hCore, Ccore, dScan, dLoc0, hCore_honest⟩ := ppstCore_inO M Cv
  let dLoc := max dLoc0 1
  have hCore_honest' : ∀ U : PPSTUnpacked, U.Honest k Cv →
      Tcore U ≤ Ccore * ((encPPSTUnpacked U).length +
        (U.σFrames.length + 1) * (U.σFrames.length.size + 1) ^ dScan +
        (U.b + U.σFrames.length.size + 1) ^ dLoc) := fun U hU =>
    (hCore_honest U hU).trans (Nat.mul_le_mul_left Ccore (Nat.add_le_add_left
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dLoc0 1)) _))
  have hVer : ComputableInO (ppstVerifier M) (encProd encBits encSigmaFourWitness) encBool
      (fun q => (encProd encBits encSigmaFourWitness q).length + Tcore (unpackPPST q))
      (fun q => (encProd encBits encSigmaFourWitness q).length + Score (unpackPPST q)) :=
    hCore.comp unpackPPST_inO
  obtain ⟨C_loc_fac, C_small, -, hchoose_all⟩ :=
    choose_ppst_params M dScan dLoc (le_max_right dLoc0 1)
  let cM' : ℕ := max cM 1
  let Cmv := Nat.card (MoveVec k) + 8
  let C_wit : ℕ := 4096 * (k + 2) * (Cv + Cmv + 16) * (C_loc_fac + C_small + 64)
  let K : ℕ := (Ccore + 16) * (64 * C_wit + 64 * C_loc_fac + 64 * C_small + 256) *
    (3 * cM' + 4) + 256
  refine mem_SigmaFourTIME_of_honest_time_le (K := K) hVer (fun x hxA => ?_)
    (fun x L u₁ _ hu₁ hall => ppstVerifier_sound M hM x L u₁ hu₁ hall)
  have hT_ge : cM * (t x.length + 1) ≤ cM' * (t x.length + 1) :=
    Nat.mul_le_mul_right _ (le_max_left cM 1)
  have hT_pos : 1 ≤ cM' * (t x.length + 1) :=
    Nat.mul_pos (le_max_right cM 1) (Nat.succ_pos _)
  have hM_x : M.ComputesInTimeAndSpace x (encBool true) (cM' * (t x.length + 1))
      (cM' * (t x.length + 1)) := by
    have hind : indicator A x = true := by simp [indicator, hxA]
    have h := hM x
    rw [hind] at h
    exact ⟨h.1, h.2.1.mono hT_ge, h.2.2.mono hT_ge⟩
  obtain ⟨b, q, hb_pos, hq_pos, hT_le_qb, hq_b, hscan_b, hloc_b, J, hlast_mem, hJ_b, hanc_b⟩ :=
    hchoose_all x (cM' * (t x.length + 1)) hT_pos
  exact ppstVerifier_complete M rfl rfl (le_max_right dLoc0 1) (le_max_right cM 1) rfl rfl
    hCore_honest' x hM_x b q hb_pos hq_pos hT_le_qb hq_b hscan_b hloc_b J hlast_mem hJ_b hanc_b

/-- **PPST (1983) linear-log-star corollary:** `DTIME(n · (Nat.logStar n + 1)) ⊆ Σ₄TIME(n)`. -/
theorem DTIME_mul_logStar_subset_SigmaFourTIME_id :
    DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ SigmaKTIME 4 encBits id := by
  refine (DTIME_subset_SigmaFourTIME_div_logStar).trans ?_
  refine SigmaKTIME_mono_of_le_mul_add (C := 2) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.logStar_of_le_one]
  · have hle : n ≤ n * (Nat.logStar n + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos _)
    have hls : Nat.logStar n + 1 ≤ Nat.logStar (n * (Nat.logStar n + 1)) + 1 :=
      Nat.add_le_add_right (Nat.logStar_mono hle) 1
    have hdiv : n * (Nat.logStar n + 1) / (Nat.logStar (n * (Nat.logStar n + 1)) + 1) ≤ n := by
      have h1 := Nat.div_le_div_left (a := n * (Nat.logStar n + 1)) hls (Nat.succ_pos _)
      rw [Nat.mul_div_cancel _ (Nat.succ_pos _)] at h1
      exact h1
    simp only [id_eq]
    omega

end Cslib.Complexity.PPST


