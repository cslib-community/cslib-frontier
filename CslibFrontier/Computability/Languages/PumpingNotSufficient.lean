/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextPumping
public import CslibFrontier.Computability.Languages.RegularityConditions
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# The classical pumping condition does not imply regularity

Yu's Example 4.1 [Yu1997, §4.1]: for an arbitrary language `L ⊆ Σ*` and a fresh letter `#`,
the language `L# = #⁺ L ∪ Σ*` satisfies the pumping condition of Lemma 4.1 with constant `1`,
yet `L#` is regular only if `L` is. Taking `L` nonregular gives nonregular languages that
satisfy the classical pumping lemma. Example 4.2 gives two such languages without a fresh letter,
for `L ⊆ b*`: `a⁺ L ∪ b*` and `b* ∪ a L ∪ a a⁺ {a, b}*`.

## Main definitions

* `Language.hashPad L`: the language `L# = #⁺ L ∪ Σ*` over `Option α`, with `none` as `#`.
* `Language.aPlusPad a b L`, `Language.aaPad a b L`: Yu's languages `a⁺ L ∪ b*` and
  `b* ∪ a L ∪ a a⁺ {a, b}*` of Example 4.2.

## Main results

* `Language.hasPumpingProperty_hashPad` [Yu1997, §4.1, Example 4.1]: `L#` has the classical
  pumping property `Cslib.Language.HasPumpingProperty` (Lemma 4.1's condition) with length `1`.
* `Language.IsRegular.of_hashPad` [Yu1997, §4.1, Example 4.1]: if `L#` is regular, so is `L`.
* `Language.hasPumpingProperty_aPlusPad`, `Language.IsRegular.of_aPlusPad`,
  `Language.hasPumpingProperty_aaPad`, `Language.IsRegular.of_aaPad` [Yu1997, §4.1,
  Example 4.2]: for `L ⊆ b*`, both languages of Example 4.2 have the pumping property and are
  regular only if `L` is.
* `Language.not_pumping_in_context_hashPad_anbn` [Yu1997, §4.1, p. 85]: for `L = {aⁿ bⁿ}`,
  `L#` violates the pumping-in-context condition of Lemma 4.2, so Lemma 4.2 is strictly stronger.

## Implementation notes

Lemma 4.1's condition is `Cslib.Language.HasPumpingProperty` from `RegularityConditions.lean`,
which already connects it to Mathlib's `DFA.pumping_lemma`.

Yu shows `L = h(L# ∩ #⁺Σ*)` for the morphism erasing `#`. We instead read `L` off a DFA for
`L#` directly: start in the state reached after one `#` and feed `some a` for each letter `a`,
so `u ∈ L ↔ # u ∈ L#`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §4.1][Yu1997]
-/

@[expose] public section

namespace Language

variable {α : Type*}

/-- Yu's `L# = #⁺ L ∪ Σ*` [Yu1997, §4.1, Example 4.1], over `Option α` with `none` as `#`. -/
def hashPad (L : Language α) : Language (Option α) :=
  {w | (∃ n : ℕ, ∃ u ∈ L, w = List.replicate (n + 1) none ++ u.map some) ∨ none ∉ w}

/-- Yu's first language in Example 4.2 [Yu1997, §4.1], `a⁺ L ∪ b*`. -/
def aPlusPad (a b : α) (L : Language α) : Language α :=
  {w | (∃ n : ℕ, ∃ u ∈ L, w = List.replicate (n + 1) a ++ u) ∨ ∀ c ∈ w, c = b}

/-- Yu's second language in Example 4.2 [Yu1997, §4.1], `b* ∪ a L ∪ a a⁺ {a, b}*`, written with
`a a⁺ {a, b}* = a a {a, b}*`. -/
def aaPad (a b : α) (L : Language α) : Language α :=
  {w | (∀ c ∈ w, c = b) ∨ (∃ u ∈ L, w = a :: u) ∨
    ∃ v, (∀ c ∈ v, c = a ∨ c = b) ∧ w = a :: a :: v}

end Language

end

public section

namespace Language

variable {α : Type*}

/-- `L#` has the classical pumping property (Lemma 4.1) with pumping length `1`
[Yu1997, §4.1, Example 4.1]. -/
theorem hasPumpingProperty_hashPad (L : Language α) :
    Cslib.Language.HasPumpingProperty L.hashPad := by
  refine ⟨1, le_rfl, ?_⟩
  rintro w (⟨n, u, hu, rfl⟩ | hw) hlen
  · refine ⟨[], [none], List.replicate n none ++ u.map some, ?_, by simp, by simp, fun v hv => ?_⟩
    · simp [List.replicate_succ]
    · obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hv
      rw [List.flatten_replicate_singleton]
      cases t with
      | zero =>
        cases n with
        | zero => exact Or.inr (by simp)
        | succ n => exact Or.inl ⟨n, u, hu, by simp⟩
      | succ t =>
        refine Or.inl ⟨t + n, u, hu, ?_⟩
        rw [Nat.add_right_comm]
        simp only [List.nil_append, ← List.append_assoc, List.replicate_append_replicate]
  · obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
    refine ⟨[], [c], w', by simp, by simp, by simp, fun v hv => ?_⟩
    obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hv
    refine Or.inr ?_
    have hc : c ≠ none := fun h => hw (h ▸ List.mem_cons_self ..)
    have hw' : none ∉ w' := fun h => hw (List.mem_cons_of_mem _ h)
    rw [List.flatten_replicate_singleton]
    simp only [List.nil_append, List.mem_append, List.mem_replicate, not_or]
    exact ⟨fun h => hc h.2.symm, hw'⟩

private theorem cons_none_map_mem_hashPad {L : Language α} {u : List α} :
    none :: u.map some ∈ L.hashPad ↔ u ∈ L := by
  constructor
  · rintro (⟨n, v, hv, h⟩ | h)
    · cases n with
      | zero =>
        obtain rfl : u = v :=
          List.map_injective_iff.mpr (Option.some_injective α) (by simpa using h)
        exact hv
      | succ n =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
        cases u with
        | nil => simp at h
        | cons a u => simp at h
    · exact absurd (List.mem_cons_self ..) h
  · exact fun hu => Or.inl ⟨0, u, hu, by simp⟩

/-- If `L#` is regular then so is `L` [Yu1997, §4.1, Example 4.1]. -/
theorem IsRegular.of_hashPad {L : Language α} (h : L.hashPad.IsRegular) : L.IsRegular := by
  obtain ⟨σ, _, M, hM⟩ := h
  refine ⟨σ, inferInstance, ⟨fun s a => M.step s (some a), M.step M.start none, M.accept⟩, ?_⟩
  ext u
  have key : ∀ s, (⟨fun s a => M.step s (some a), M.step M.start none, M.accept⟩ :
      DFA α σ).evalFrom s u = M.evalFrom s (u.map some) := by
    induction u with
    | nil => simp
    | cons a u ih => intro s; simp [DFA.evalFrom_cons, ih]
  change (DFA.evalFrom _ _ u) ∈ M.accept ↔ u ∈ L
  rw [key, ← cons_none_map_mem_hashPad, ← hM]
  rfl

/-- `L#` for `L = {aⁿ bⁿ}` violates the pumping-in-context condition of Lemma 4.2
[Yu1997, §4.1, p. 85]: take the context `#` before and `bᵏ` after the factor `aᵏ`. -/
theorem not_pumping_in_context_hashPad_anbn {a b : α} (hab : a ≠ b) :
    ¬ HasContextPumpingProperty
      (hashPad {w | ∃ n, w = List.replicate n a ++ List.replicate n b}) := by
  classical
  rintro ⟨k, hk⟩
  obtain ⟨x, y, z, hw, hy, ht⟩ := hk [none] ((List.replicate k b).map some)
    ((List.replicate k a).map some) (by simp)
  rw [List.map_replicate] at hw
  have hxz : x ++ z = List.replicate (x ++ z).length (some a) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc => by
      have : c ∈ List.replicate k (some a) := by
        rw [hw]; simp only [List.mem_append] at hc ⊢; tauto
      exact List.eq_of_mem_replicate this⟩
  have hlen := congrArg List.length hw
  simp only [List.length_replicate, List.length_append] at hlen
  have hy0 := List.length_pos_of_ne_nil hy
  have h0 := ht 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.append_assoc] at h0
  rw [← List.append_assoc x z, hxz, ← List.map_replicate, ← List.map_append,
    List.singleton_append] at h0
  obtain ⟨n, hn⟩ := cons_none_map_mem_hashPad.mp
    (h0.mpr (Or.inl ⟨0, List.replicate k a ++ List.replicate k b, ⟨k, rfl⟩, by simp⟩))
  have hb := congrArg (List.count b) hn
  have ha := congrArg (List.count a) hn
  simp only [List.count_append, List.count_replicate, beq_iff_eq, hab, Ne.symm hab,
    ite_true, ite_false, add_zero, zero_add] at ha hb
  simp only [List.length_append] at ha
  omega

open scoped Computability in
/-- Every word of `b*` pumps at its first letter within `b*`. -/
private theorem pump_bStar {b : α} {K : Language α} (hK : ∀ w, (∀ c ∈ w, c = b) → w ∈ K)
    {w : List α} (hw : ∀ c ∈ w, c = b) (hlen : 1 ≤ w.length) :
    ∃ x y z : List α, w = x ++ y ++ z ∧ x.length + y.length ≤ 1 ∧ y ≠ [] ∧
      ({x} * {y}∗ * {z} : Language α) ≤ K := by
  obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen)
  refine ⟨[], [c], w', by simp, by simp, by simp, fun v hv => hK _ fun d hd => ?_⟩
  obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hv
  rw [List.flatten_replicate_singleton] at hd
  simp only [List.nil_append, List.mem_append, List.mem_replicate] at hd
  rcases hd with ⟨-, rfl⟩ | hd
  · exact hw _ List.mem_cons_self
  · exact hw _ (List.mem_cons_of_mem _ hd)

/-- `a⁺ L ∪ b*` has the classical pumping property (Lemma 4.1) with pumping length `1`, for every
`L ⊆ b*` [Yu1997, §4.1, Example 4.2 (1)]. -/
theorem hasPumpingProperty_aPlusPad {a b : α} {L : Language α} (hL : ∀ u ∈ L, ∀ c ∈ u, c = b) :
    Cslib.Language.HasPumpingProperty (aPlusPad a b L) := by
  refine ⟨1, le_rfl, ?_⟩
  rintro w (⟨n, u, hu, rfl⟩ | hw) hlen
  · refine ⟨[], [a], List.replicate n a ++ u, by simp [List.replicate_succ], by simp, by simp,
      fun v hv => ?_⟩
    obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hv
    rw [List.flatten_replicate_singleton, List.nil_append, ← List.append_assoc,
      List.replicate_append_replicate]
    rcases Nat.eq_zero_or_eq_succ_pred (t + n) with h | h
    · rw [h]
      exact Or.inr (hL u hu)
    · exact Or.inl ⟨(t + n).pred, u, hu, by congr 2⟩
  · exact pump_bStar (fun w hw => Or.inr hw) hw hlen

/-- `b* ∪ a L ∪ a a⁺ {a, b}*` has the classical pumping property (Lemma 4.1) with pumping length
`3`, for every `L ⊆ b*` [Yu1997, §4.1, Example 4.2 (2)]. -/
theorem hasPumpingProperty_aaPad {a b : α} {L : Language α} (hL : ∀ u ∈ L, ∀ c ∈ u, c = b) :
    Cslib.Language.HasPumpingProperty (aaPad a b L) := by
  refine ⟨3, by norm_num, ?_⟩
  rintro w (hw | ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) hlen
  · obtain ⟨x, y, z, h, hxy, hy, hK⟩ := pump_bStar (K := aaPad a b L) (fun w hw => Or.inl hw) hw
      (by omega)
    exact ⟨x, y, z, h, by omega, hy, hK⟩
  · refine ⟨[], [a], u, by simp, by simp, by simp, fun v hv => ?_⟩
    obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hv
    rw [List.flatten_replicate_singleton, List.nil_append]
    match t with
    | 0 => exact Or.inl (hL u hu)
    | 1 => exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
    | t + 2 =>
      refine Or.inr (Or.inr ⟨List.replicate t a ++ u, fun c hc => ?_, by
        simp [List.replicate_succ]⟩)
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨-, rfl⟩ | hc
      · exact Or.inl rfl
      · exact Or.inr (hL u hu c hc)
  · obtain ⟨c, v', rfl⟩ := List.exists_cons_of_ne_nil (l := v) (by
      rintro rfl
      simp at hlen)
    refine ⟨[a, a], [c], v', by simp, by simp, by simp, fun w hw => ?_⟩
    obtain ⟨t, rfl⟩ := Cslib.Language.mem_pumpSet_iff.mp hw
    refine Or.inr (Or.inr ⟨List.replicate t c ++ v', fun d hd => ?_, by
      simp [List.flatten_replicate_singleton]⟩)
    simp only [List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨-, rfl⟩ | hd
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ hd)

/-- A language `L ⊆ b*` is the left quotient of `K` by `a`, intersected with `b*`, whenever
`a u ∈ K ↔ u ∈ L` on `b*`; so `L` is regular when `K` is. -/
private theorem isRegular_of_cons_mem {a b : α} {L K : Language α}
    (hL : ∀ u ∈ L, ∀ c ∈ u, c = b) (hK : ∀ u, (∀ c ∈ u, c = b) → (a :: u ∈ K ↔ u ∈ L))
    (h : K.IsRegular) : L.IsRegular := by
  have : L = {u | ∃ x ∈ ({[a]} : Language α), x ++ u ∈ K} ⊓ {u | ∀ c ∈ u, c = b} := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨[a], rfl, (hK u (hL u hu)).mpr hu⟩, hL u hu⟩
    · rintro ⟨⟨x, rfl, hx⟩, hb⟩
      exact (hK u hb).mp hx
  rw [this]
  exact (Cslib.Language.IsRegular.leftQuotient _ h).inf
    (Cslib.Language.IsRegular.setOf_forall_mem _)

/-- If `a⁺ L ∪ b*` is regular, so is `L ⊆ b*` [Yu1997, §4.1, Example 4.2 (1)]. -/
theorem IsRegular.of_aPlusPad {a b : α} (hab : a ≠ b) {L : Language α}
    (hL : ∀ u ∈ L, ∀ c ∈ u, c = b) (h : (aPlusPad a b L).IsRegular) : L.IsRegular := by
  refine isRegular_of_cons_mem hL (fun u hu => ⟨?_, fun h => Or.inl ⟨0, u, h, rfl⟩⟩) h
  rintro (⟨n, u', hu', h⟩ | h)
  · cases n with
    | zero => simpa using (List.cons.inj h).2 ▸ hu'
    | succ n =>
      exact absurd (hu a (by rw [(List.cons.inj h).2]; simp [List.replicate_succ])) hab
  · exact absurd (h a List.mem_cons_self) hab

/-- If `b* ∪ a L ∪ a a⁺ {a, b}*` is regular, so is `L ⊆ b*` [Yu1997, §4.1, Example 4.2 (2)]. -/
theorem IsRegular.of_aaPad {a b : α} (hab : a ≠ b) {L : Language α}
    (hL : ∀ u ∈ L, ∀ c ∈ u, c = b) (h : (aaPad a b L).IsRegular) : L.IsRegular := by
  refine isRegular_of_cons_mem hL (fun u hu => ⟨?_, fun h => Or.inr (Or.inl ⟨u, h, rfl⟩)⟩) h
  rintro (h | ⟨u', hu', h⟩ | ⟨v, -, h⟩)
  · exact absurd (h a List.mem_cons_self) hab
  · exact (List.cons.inj h).2 ▸ hu'
  · exact absurd (hu a (by rw [(List.cons.inj h).2]; exact List.mem_cons_self)) hab

end Language
