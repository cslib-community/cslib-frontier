/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaOnesInsertion
public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization
public import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationLeOmega
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaOnesInsertionPChannel

/-!
# Remark 4.1 fails over P-channels in the sense of Definition 3.3

[JurgensenKonstantinidis1997, Remark 4.1, p. 538] states, without proof, that under the
hypotheses of Definition 4.4 (`η ∈ {*, ≤ω}`), if `K` is right `(γ, η)`-decodable then the
factorization `(x)(w')` is `γ`-admissible for `(u)(w)`; the source assumes P-channels throughout
§4 (Definition 3.3, p. 524). Admissibility (Definition 3.2, p. 523) asks the relation for every
block of factors at all times `(n, n')` at which `x w'` is received for `u w`. Module
ChannelSynchronizationPChannel refutes the remark for the P-channels of the channel model on
finite and right-infinite word schemata (`Channel.IsPChannel`), with a channel that has no
extension to a P-channel on all word schemata. This file refutes it for P-channels in the sense
of Definition 3.3, which act on the instances of all word schemata (`FullChannel.IsPChannel`).
The counterexample is original.

The channel is `FullChannel.insertOnesEvenTail` (module ChannelsAnySchemaOnesInsertion), a
P-channel by `FullChannel.isPChannel_insertOnesEvenTail`. It inserts `1`s; if the input ends
with `0` and the output thus with `0 1^k`, the output is received at the time of sending, at
any time if `k = 0`, or one time unit late if `k` is even. Definition 4.4 concerns finite
(`η = *`) or finite and right-infinite (`η = ≤ω`) messages, so the decodability notions are those
of the part of the channel on finite and right-infinite word schemata (`FullChannel.toChannel`).
For the code `{0}`, with `u = u' = 0`, `x = 01`, `v = 0^d`, `y = 0^d 1`, `w = 0^d` and
`w' = 0^d 11`, all hypotheses of Definition 4.4 hold, but `x w' = 0 1 0^d 11` is received one
time unit late (it ends with two `1`s), while `01` is never received one time unit late for `0`
(it ends with one `1`). The hypothesis that `(x)(y)` is admissible for `(u)(v)` holds, as
`x y = 0 1 0^d 1` ends with one `1` and is therefore only received at the time of sending.

The same data refute the remark for `η = ≤ω`. Right `(γ, ≤ω)`-decodability adds the
right-infinite message `w = 0^ω`: the timing condition does not constrain inputs without a last
letter, so the outputs on `0^ω` are the right-infinite words that are `0` from some position
on, and every suffix of such a word is again one.

## Main results

* `FullChannel.isCorrecting_insertOnesEvenTail`,
  `FullChannel.isRightDecodable_insertOnesEvenTail`: the code `{0}` is `(γ, *)`-correcting and
  right `(γ, *)`-decodable with every positive delay.
* `FullChannel.exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable`: Remark 4.1 fails for
  `η = *` over P-channels in the sense of Definition 3.3.
* `FullChannel.isCorrectingLeOmega_insertOnesEvenTail`,
  `FullChannel.isRightDecodableLeOmega_insertOnesEvenTail`: the code `{0}` is
  `(γ, ≤ω)`-correcting and right `(γ, ≤ω)`-decodable with every positive delay.
* `FullChannel.exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega`: Remark 4.1
  fails for `η = ≤ω` over P-channels in the sense of Definition 3.3, with the same data.

Definition 4.4 takes `d ∈ ℕ`, the positive integers (p. 516); the counterexample is stated for
`d ≥ 1`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §§3–4.
-/

public section

namespace Cslib.Language

namespace FullChannel

open AnySchema

/-! ### Insertions into finite words -/

private theorem ncard_getElem?_eq (l : List Bool) (a : Bool) :
    {i : ℕ | l[i]? = some a}.ncard = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hfin : (Nat.succ '' {i : ℕ | l[i]? = some a}).Finite :=
      ((Set.finite_Iio l.length).subset (t := {i : ℕ | l[i]? = some a}) fun i hi =>
        Set.mem_Iio.mpr (List.getElem?_eq_some_iff.mp hi).1).image _
    have h0 : 0 ∉ Nat.succ '' {i : ℕ | l[i]? = some a} := fun ⟨_, _, h⟩ => Nat.succ_ne_zero _ h
    by_cases hb : b = a
    · have hs : {i : ℕ | (b :: l)[i]? = some a} = insert 0 (Nat.succ '' {i | l[i]? = some a}) := by
        ext i
        rcases i with _ | i <;> simp [hb]
      rw [hs, Set.ncard_insert_of_notMem h0 hfin, Set.ncard_image_of_injective _ Nat.succ_injective,
        ih, List.count_cons, hb]
      simp
    · have hs : {i : ℕ | (b :: l)[i]? = some a} = Nat.succ '' {i | l[i]? = some a} := by
        ext i
        rcases i with _ | i <;> simp [hb]
      rw [hs, Set.ncard_image_of_injective _ Nat.succ_injective, ih, List.count_cons]
      simp [hb]

private theorem ncard_toInst_fin (l : List Bool) (a : Bool) :
    {j | (ofSchema (.fin l)).toInst 0 j = some a}.ncard = l.count a := by
  have hs : {j | (ofSchema (.fin l)).toInst 0 j = some a} =
      Nat.cast '' {i : ℕ | l[i]? = some a} := by
    ext j
    simp only [toInst, sub_zero, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      split_ifs at h with hj
      exact ⟨j.toNat, h, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      simpa using hi
  rw [hs, Set.ncard_image_of_injective _ Nat.cast_injective, ncard_getElem?_eq]

/-- Inserting `1`s keeps the number of `0`s. -/
private theorem InsertsOnes.count_false {w z : List Bool}
    (h : InsertsOnes ((ofSchema (.fin w)).toInst 0) ((ofSchema (.fin z)).toInst 0)) :
    z.count false = w.count false := by
  obtain ⟨D, -, hDo, g, hg⟩ := h
  rw [← ncard_toInst_fin, ← ncard_toInst_fin]
  have hs : {j | (ofSchema (.fin z)).toInst 0 j = some false} =
      g '' {i | (ofSchema (.fin w)).toInst 0 i = some false} := by
    ext j
    refine ⟨fun hj => ?_, fun ⟨i, hi, hij⟩ => ?_⟩
    · have hjs : ((ofSchema (.fin z)).toInst 0 j).isSome := by
        rw [show (ofSchema (.fin z)).toInst 0 j = some false from hj]
        rfl
      obtain ⟨i, hi, rfl⟩ := hg.2.2 j hjs fun hjD => hDo j hjD hj
      exact ⟨i, ((hg.2.1 i hi).1.trans hj), rfl⟩
    · have his : ((ofSchema (.fin w)).toInst 0 i).isSome := by
        rw [show (ofSchema (.fin w)).toInst 0 i = some false from hi]
        rfl
      rw [← hij]
      exact (hg.2.1 i his).1.symm.trans hi
  refine hs ▸ Set.InjOn.ncard_image (Set.InjOn.mono
    (s₁ := {i | (ofSchema (.fin w)).toInst 0 i = some false}) (fun i hi => ?_) hg.1.injOn)
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rw [hi]
  rfl

private theorem insertsOnes_nil_one :
    InsertsOnes (nil.toInst 0) ((ofSchema (.fin [true])).toInst 0) :=
  ⟨{0}, Set.finite_singleton 0, fun j hj => by rw [hj]; simp [toInst], id,
    fun i hi => by simp [toInst] at hi, fun i hi => by simp [toInst] at hi,
    fun j hj hj0 => absurd (show j = 0 by
      simp only [toInst, sub_zero] at hj
      split_ifs at hj with h
      · simp at hj
        omega
      · simp at hj) hj0⟩

/-- Deleting the `1`s of a word is the inverse of an insertion of `1`s. -/
private theorem insertsOnes_filter (z : List Bool) :
    InsertsOnes ((ofSchema (.fin (z.filter (· == false)))).toInst 0)
      ((ofSchema (.fin z)).toInst 0) := by
  induction z with
  | nil => exact InsertsOnes.refl _
  | cons b z ih =>
    have hz : (ofSchema (.fin [b])).append (ofSchema (.fin z)) =
        some (ofSchema (.fin (b :: z))) := by
      simp [append]
    cases b
    · exact (InsertsOnes.refl _).append ih (by simp [append]) hz
    · exact insertsOnes_nil_one.append ih (by simp [append]) hz

/-! ### The code `{0}` over `insertOnesEvenTail` -/

/-- Every word with `k ≥ 1` zeros is received for `0^k` at the time of sending. -/
private theorem toChannel_insertOnesEvenTail_of_count {w z : List Bool} (hw : ∀ c ∈ w, c = false)
    (hw0 : w ≠ []) (hz : z.count false = w.length) (n : ℤ) :
    insertOnesEvenTail.toChannel ((WordSchema.fin z).atTime n) ((WordSchema.fin w).atTime n) := by
  rw [toChannel_atTime, insertOnesEvenTail_atTime_iff]
  refine ⟨?_, fun h => absurd (by simpa [nil] using h) hw0, .inl (sub_self n)⟩
  have := insertsOnes_filter z
  rwa [List.filter_beq, hz, ← List.eq_replicate_iff.mpr ⟨rfl, hw⟩] at this

/-- The channel keeps the number of `0`s. -/
private theorem count_false_of_mem_outputs_insertOnesEvenTail {w z : List Bool}
    (h : WordSchema.fin z ∈ insertOnesEvenTail.toChannel.outputs (.fin w)) :
    z.count false = w.count false := by
  rw [outputs_toChannel] at h
  obtain ⟨n, n', h⟩ := h
  exact (insertOnesEvenTail_atTime_iff.mp h).1.count_false

private theorem exists_fin_of_mem_outputs {w : List Bool} {y : WordSchema Bool}
    (h : y ∈ insertOnesEvenTail.toChannel.outputs (.fin w)) : ∃ z, y = .fin z := by
  have := preservesFiniteness_insertOnesEvenTail.toChannel _ _ h
  rcases y with (z | t)
  · exact ⟨z, rfl⟩
  · simp [WordSchema.IsFin] at this

open Cslib.ForMathlib.List (flatten_eq_replicate_of_forall_eq_singleton)

/-- The code `{0}` is `(γ, *)`-correcting for `γ = insertOnesEvenTail`. -/
theorem isCorrecting_insertOnesEvenTail : insertOnesEvenTail.toChannel.IsCorrecting {[false]} := by
  refine ⟨InformationTheory.IsUniquelyDecodable.singleton (by decide), ?_⟩
  rintro _ ⟨W, hW, rfl⟩ _ ⟨W', hW', rfl⟩ hne
  refine Set.disjoint_left.mpr fun y h h' => hne ?_
  obtain ⟨z, rfl⟩ := exists_fin_of_mem_outputs h
  have h₁ := count_false_of_mem_outputs_insertOnesEvenTail h
  have h₂ := count_false_of_mem_outputs_insertOnesEvenTail h'
  rw [flatten_eq_replicate_of_forall_eq_singleton hW, List.count_replicate_self] at h₁
  rw [flatten_eq_replicate_of_forall_eq_singleton hW', List.count_replicate_self] at h₂
  rw [flatten_eq_replicate_of_forall_eq_singleton hW,
    flatten_eq_replicate_of_forall_eq_singleton hW', ← h₁, ← h₂]

/-- The code `{0}` is right `(γ, *)`-decodable with every positive delay for
`γ = insertOnesEvenTail`: the output of `d ≥ 1` codewords contains a `0`, so `w ≠ λ`, and every
word with as many `0`s as `w` is an output on `w`. -/
theorem isRightDecodable_insertOnesEvenTail {d : ℕ} (hd : 0 < d) :
    insertOnesEvenTail.toChannel.IsRightDecodable {[false]} d := by
  rintro _ ⟨W, hW, hwW⟩ w' x y u rfl u' rfl v hv hvK hxw hy hA
  obtain rfl := WordSchema.fin.inj hwW
  refine ⟨rfl, ?_⟩
  have hxw' := count_false_of_mem_outputs_insertOnesEvenTail hxw
  have hx := count_false_of_mem_outputs_insertOnesEvenTail (by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp))
  have hyv := count_false_of_mem_outputs_insertOnesEvenTail (by
    simpa using hA.mem_outputs_segment (s := 1) Nat.one_pos (by simp))
  rw [flatten_eq_replicate_of_forall_eq_singleton hvK, hv, List.count_replicate_self] at hyv
  rw [flatten_eq_replicate_of_forall_eq_singleton hW] at hxw' ⊢
  have hyw := hy.sublist.count_le false
  simp only [List.count_append, List.count_singleton, List.count_replicate_self] at hxw' hx
  have hW0 : W.length ≠ 0 := by omega
  exact ⟨0, 0, toChannel_insertOnesEvenTail_of_count (fun c hc => List.eq_of_mem_replicate hc)
    (by simpa using hW0) (by simp; omega) 0⟩

/-! ### Right-infinite messages -/

open Cslib.ωSequence

private theorem replicate_append_const (c : ℕ) (a : Bool) :
    List.replicate c a ++ω const a = const a := by
  induction c with
  | zero => rfl
  | succ c ih => rw [List.replicate_succ, cons_append_ωSequence, ih, ← const_eq]

/-- The outputs on `0^ω` are the right-infinite words that are `0` from some position on: the
timing condition does not constrain inputs without a last letter. -/
private theorem mem_outputs_const_false_iff {z : WordSchema Bool} :
    z ∈ insertOnesEvenTail.toChannel.outputs (.inf (const false)) ↔
      ∃ s N, z = .inf s ∧ ∀ k, N ≤ k → s k = false := by
  rw [outputs_toChannel]
  constructor
  · rintro ⟨n, n', h⟩
    have h₁ := (insertOnesEvenTail_atTime_iff.mp h).1
    obtain ⟨s, rfl⟩ : ∃ s, z = .inf s := by
      have := h₁.sameIndex
      rcases z with z | s
      · simp [SameIndex] at this
      · exact ⟨s, rfl⟩
    obtain ⟨D, hD, -, g, hg⟩ := h₁
    obtain ⟨M, hM⟩ := hD.bddAbove
    refine ⟨s, M.toNat + 1, rfl, fun k hk => ?_⟩
    have hkD : (k : ℤ) ∉ D := fun h => by have := hM h; omega
    obtain ⟨i, hi, hgi⟩ := hg.2.2 k (by simp [toInst]) hkD
    have h₂ := (hg.2.1 i hi).1
    rw [hgi] at h₂
    simp only [toInst, sub_zero] at hi h₂
    split_ifs at hi h₂ with h0
    · simpa [get_const] using h₂.symm
    · simp at hi
  · rintro ⟨s, N, rfl, hs⟩
    have hd : drop N s = const false := ωSequence.ext fun k => by
      rw [get_drop, get_const, hs _ (by omega)]
    refine ⟨0, 0, ?_⟩
    rw [insertOnesEvenTail_atTime_iff]
    refine ⟨?_, fun h => (by cases h), .inl rfl⟩
    have hf := insertsOnes_filter (take N s)
    rw [List.filter_beq] at hf
    refine hf.append (InsertsOnes.refl ((ofSchema (.inf (const false))).toInst 0)) ?_ ?_
    · change some (ofSchema (.inf (_ ++ω const false))) = _
      rw [replicate_append_const]
    · change some (ofSchema (.inf (_ ++ω const false))) = _
      rw [← hd, append_take_drop]

/-- The code `{0}` is `(γ, ≤ω)`-correcting for `γ = insertOnesEvenTail`. -/
theorem isCorrectingLeOmega_insertOnesEvenTail :
    insertOnesEvenTail.toChannel.IsCorrectingLeOmega {[false]} := by
  have hfin : ∀ {u w : WordSchema Bool}, u ∈ finMessages {[false]} →
      w ∈ omegaMessages {[false]} → Disjoint (insertOnesEvenTail.toChannel.outputs u)
        (insertOnesEvenTail.toChannel.outputs w) := fun {u w} hu hw => by
    obtain ⟨L, -, rfl⟩ := hu
    refine Set.disjoint_left.mpr fun y h h' => ?_
    obtain ⟨z, rfl⟩ := exists_fin_of_mem_outputs h
    rw [eq_inf_const_of_mem_omegaMessages_singleton hw, mem_outputs_const_false_iff] at h'
    obtain ⟨s, N, h, -⟩ := h'
    cases h
  refine ⟨isOmegaCode_of_forall_length_eq Nat.one_pos fun w hw => by simp_all, ?_⟩
  rintro u (hu | hu) w (hw | hw) hne
  · exact isCorrecting_insertOnesEvenTail.2 u hu w hw hne
  · exact hfin hu hw
  · exact (hfin hw hu).symm
  · exact absurd ((eq_inf_const_of_mem_omegaMessages_singleton hu).trans
      (eq_inf_const_of_mem_omegaMessages_singleton hw).symm) hne

/-- The code `{0}` is right `(γ, ≤ω)`-decodable with every positive delay for
`γ = insertOnesEvenTail`. For a finite message `w` this is
`isRightDecodable_insertOnesEvenTail`; for `w = 0^ω`, every output on `0^ω` is `0` from some
position on, and so is every suffix of it. -/
theorem isRightDecodableLeOmega_insertOnesEvenTail {d : ℕ} (hd : 0 < d) :
    insertOnesEvenTail.toChannel.IsRightDecodableLeOmega {[false]} d := by
  rintro w (hw | hw) w' x y u rfl u' rfl v hv hvK hxw hy hA
  · obtain ⟨W, hW, rfl⟩ := hw
    obtain ⟨t, rfl⟩ := hy
    obtain ⟨z, hz⟩ := exists_fin_of_mem_outputs hxw
    obtain ⟨t, rfl⟩ : ∃ t', t = .fin t' := by
      rcases t with (t | t)
      · exact ⟨t, rfl⟩
      · simp [WordSchema.fin_append_inf] at hz
    obtain ⟨-, h⟩ := isRightDecodable_insertOnesEvenTail hd W.flatten ⟨W, hW, rfl⟩ (y ++ t) x y
      [false] rfl [false] rfl v hv hvK (by simpa using hxw) (List.prefix_append _ _) hA
    exact ⟨rfl, by simpa using h⟩
  · rw [eq_inf_const_of_mem_omegaMessages_singleton hw] at hxw ⊢
    refine ⟨rfl, ?_⟩
    rw [WordSchema.fin_append_inf, show [false] ++ω const false = const false from
      replicate_append_const 1 false, mem_outputs_const_false_iff] at hxw
    obtain ⟨s, N, hs, hN⟩ := hxw
    rcases w' with w' | s'
    · cases hs
    · rw [WordSchema.fin_append_inf, WordSchema.inf.injEq] at hs
      refine mem_outputs_const_false_iff.mpr ⟨s', N, rfl, fun k hk => ?_⟩
      rw [← hN (x.length + k) (by omega), ← hs, get_append_right]

/-! ### The counterexample -/

private theorem endsWithZeroOnes_fin (l : List Bool) (k : ℕ) :
    EndsWithZeroOnes ((ofSchema (.fin (l ++ false :: List.replicate k true))).toInst 0) k := by
  refine ⟨l.length, by simp [toInst], fun t ht => ?_, fun r hr => ?_⟩
  · simp only [toInst, sub_zero, show (0 : ℤ) ≤ l.length + 1 + t by omega, ite_true]
    rw [show ((l.length : ℤ) + 1 + t).toNat = l.length + (t + 1) by omega,
      List.getElem?_append_right (by omega)]
    simp [ht]
  · simp only [toInst, sub_zero]
    split_ifs
    · exact List.getElem?_eq_none (by simp; omega)
    · rfl

private theorem lastLetterAt_replicate (m : ℕ) (a : Bool) :
    LastLetterAt ((ofSchema (.fin (List.replicate (m + 1) a))).toInst 0) m a := by
  refine ⟨by simp [toInst], fun q hq => ?_⟩
  simp only [toInst, sub_zero, show (0 : ℤ) ≤ q by omega, ite_true]
  exact List.getElem?_eq_none (by simp; omega)

/-- One time unit late, `0 0^{c+1}` can become `0 1 0^{c+1} 11`. -/
private theorem witness_late (c : ℕ) :
    insertOnesEvenTail.toChannel
      ((WordSchema.fin ([false, true] ++ (List.replicate (c + 1) false ++ [true, true]))).atTime 1)
      ((WordSchema.fin ([false] ++ List.replicate (c + 1) false)).atTime 0) := by
  have h0 := toChannel_insertOnesEvenTail_of_count (w := [false] ++ List.replicate (c + 1) false)
    (z := [false, true] ++ (List.replicate (c + 1) false ++ [true, true]))
    (by simp) (by simp)
    (by simp) 0
  rw [toChannel_atTime, insertOnesEvenTail_atTime_iff] at h0 ⊢
  refine ⟨h0.1, h0.2.1, .inr fun p _ => ⟨2, ?_, .inr ⟨by simp, even_two⟩⟩⟩
  rw [show [false, true] ++ (List.replicate (c + 1) false ++ [true, true]) =
    ([false, true] ++ List.replicate c false) ++ false :: List.replicate 2 true by
    simp [List.replicate_succ']]
  exact endsWithZeroOnes_fin _ 2

/-- `01` is never received one time unit late for `0`. -/
private theorem not_late_zeroOne :
    ¬insertOnesEvenTail.toChannel ((WordSchema.fin [false, true]).atTime 1)
      ((WordSchema.fin [false]).atTime 0) := by
  rw [toChannel_atTime, insertOnesEvenTail_atTime_iff]
  rintro ⟨-, -, h | h⟩
  · simp at h
  · obtain ⟨k, hk, hc⟩ := h 0 (by simpa using lastLetterAt_replicate 0 false)
    obtain rfl := hk.unique (by simpa using endsWithZeroOnes_fin [] 1)
    simp at hc

private theorem witness_admissible (c : ℕ) :
    insertOnesEvenTail.toChannel.IsAdmissibleFor
      [[false, true], List.replicate (c + 1) false ++ [true]]
      [[false], (List.replicate (c + 1) [false]).flatten] := by
  refine ⟨⟨0, 0, toChannel_insertOnesEvenTail_of_count (by simp) (by simp)
    (by simp) 0⟩, rfl,
    fun n n' hnn s p hb => ?_⟩
  have hn : n' = n := by
    rw [show [[false], (List.replicate (c + 1) [false]).flatten].flatten =
      List.replicate (c + 2) false by simp [List.replicate_succ],
      show [[false, true], List.replicate (c + 1) false ++ [true]].flatten =
      ([false, true] ++ List.replicate c false) ++ false :: List.replicate 1 true by
      simp [List.replicate_succ'], toChannel_atTime, insertOnesEvenTail_atTime_iff] at hnn
    rcases hnn.2.2 with h | h
    · omega
    · obtain ⟨k, hk, hc⟩ := h _ (lastLetterAt_replicate (c + 1) false)
      obtain rfl := hk.unique (endsWithZeroOnes_fin _ 1)
      simp at hc
  subst hn
  cases p with
  | none => exact hb.elim
  | some p =>
    obtain ⟨hp, hsp⟩ := hb
    simp only [List.length_cons, List.length_nil] at hsp
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨
        (s = 0 ∧ p = 2) := by omega
    all_goals
      refine toChannel_insertOnesEvenTail_of_count ?_ ?_ ?_ _
      all_goals simp [List.replicate_succ']

/-- **[JurgensenKonstantinidis1997, Remark 4.1] fails for P-channels in the sense of
Definition 3.3** (original counterexample). For every delay `d ≥ 1` there are a P-channel `γ`
over `Bool` on the instances of all word schemata (`FullChannel.IsPChannel`), a code `K` that
is `(γ, *)`-correcting and right `(γ, *)`-decodable with every positive delay, and data
satisfying all hypotheses of Definition 4.4 with delay `d` for which `(x)(w')` is not
`γ`-admissible for `(u)(w)`. Definitions 4.1, 4.4 and 3.2 for finite messages are those of the
part `γ.toChannel` of `γ` on finite and right-infinite word schemata.

The channel is `insertOnesEvenTail`, the code is `{0}`, and the data are `u = u' = 0`,
`x = 01`, `v = 0^d` (as `d` codewords), `y = 0^d 1`, `w = 0^d` and `w' = 0^d 11`. The output
`x w' = 0 1 0^d 11` arises from `u w = 0^{d+1}` one time unit late, as it ends with an even
number of `1`s, but `x = 01` never arises from `0` one time unit late. The hypothesis that
`(x)(y)` is admissible for `(u)(v)` holds, as `x y = 0 1 0^d 1` ends with one `1` and is
therefore only received at the time of sending.

The counterexample is relative to the time convention of Definition 3.2 as printed (p. 523):
every block of factors is checked at the times `(n, n')` of the whole words. The source warns
that time is not physical time (p. 524); if the times of a block were shifted by its position,
the hypothesis that `(x)(y)` is admissible for `(u)(v)` would already fail. -/
theorem exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable {d : ℕ} (hd : 0 < d) :
    ∃ γ : FullChannel Bool, γ.IsPChannel ∧ ∃ K : Set (List Bool), γ.toChannel.IsCorrecting K ∧
      (∀ d', 0 < d' → γ.toChannel.IsRightDecodable K d') ∧
        ∃ (w w' x y u u' : List Bool) (v : List (List Bool)), .fin w ∈ finMessages K ∧
          u ∈ K ∧ u' ∈ K ∧ u = u' ∧ v.length = d ∧ (∀ z ∈ v, z ∈ K) ∧
            .fin (x ++ w') ∈ γ.toChannel.outputs (.fin (u' ++ w)) ∧ y <+: w' ∧
              γ.toChannel.IsAdmissibleFor [x, y] [u, v.flatten] ∧
                ¬γ.toChannel.IsAdmissibleFor [x, w'] [u, w] := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  refine ⟨insertOnesEvenTail, isPChannel_insertOnesEvenTail, {[false]},
    isCorrecting_insertOnesEvenTail, fun d' hd' => isRightDecodable_insertOnesEvenTail hd',
    List.replicate (c + 1) false, List.replicate (c + 1) false ++ [true, true], [false, true],
    List.replicate (c + 1) false ++ [true], [false], [false], List.replicate (c + 1) [false],
    ⟨List.replicate (c + 1) [false], by simp, by simp⟩, rfl, rfl, rfl, by simp,
    fun z hz => List.eq_of_mem_replicate hz, ⟨0, 1, witness_late c⟩, ⟨[true], by simp⟩,
    witness_admissible c, fun hA => not_late_zeroOne ?_⟩
  simpa [WordSchema.segment, WordSchema.flatten] using
    hA.2.2 0 1 (by simpa using witness_late c) 0 (some 1) ⟨Nat.one_pos, by simp⟩

/-- **[JurgensenKonstantinidis1997, Remark 4.1] fails for P-channels in the sense of
Definition 3.3, `η = ≤ω`** (original counterexample): the data of
`exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable` also refute the remark for
`η = ≤ω`, as `{0}` is `(γ, ≤ω)`-correcting and right `(γ, ≤ω)`-decodable with every positive
delay. Definitions 4.1, 4.4 and 3.2 for finite and right-infinite messages are those of the
part `γ.toChannel` of `γ` on finite and right-infinite word schemata. -/
theorem exists_isPChannel_not_isAdmissibleForTail_of_isRightDecodableLeOmega {d : ℕ}
    (hd : 0 < d) :
    ∃ γ : FullChannel Bool, γ.IsPChannel ∧ ∃ K : Set (List Bool),
      γ.toChannel.IsCorrectingLeOmega K ∧
        (∀ d', 0 < d' → γ.toChannel.IsRightDecodableLeOmega K d') ∧
        ∃ (w w' : WordSchema Bool) (x y u u' : List Bool) (v : List (List Bool)),
          w ∈ finMessages K ∪ omegaMessages K ∧ u ∈ K ∧ u' ∈ K ∧ v.length = d ∧
            u = u' ∧ (∀ z ∈ v, z ∈ K) ∧ .fin x ++ w' ∈ γ.toChannel.outputs (.fin u' ++ w) ∧
              (∃ t, w' = .fin y ++ t) ∧ γ.toChannel.IsAdmissibleFor [x, y] [u, v.flatten] ∧
                ¬γ.toChannel.IsAdmissibleForTail [x] w' [u] w := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  refine ⟨insertOnesEvenTail, isPChannel_insertOnesEvenTail, {[false]},
    isCorrectingLeOmega_insertOnesEvenTail,
    fun d' hd' => isRightDecodableLeOmega_insertOnesEvenTail hd',
    .fin (List.replicate (c + 1) false), .fin (List.replicate (c + 1) false ++ [true, true]),
    [false, true], List.replicate (c + 1) false ++ [true], [false], [false],
    List.replicate (c + 1) [false], .inl ⟨List.replicate (c + 1) [false], by simp, by simp⟩,
    rfl, rfl, by simp, rfl, fun z hz => List.eq_of_mem_replicate hz, ⟨0, 1, witness_late c⟩,
    ⟨.fin [true], by simp⟩, witness_admissible c, fun hA => not_late_zeroOne ?_⟩
  simpa using (hA.2.2 0 1 (by simpa using witness_late c)).1 0 1 Nat.one_pos (by simp)

end FullChannel

end Cslib.Language
