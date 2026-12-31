/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularOmegaDecision
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A decidable sufficient condition for regular ζ-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.2, p. 527] state that for
`η ∈ {*, −ω, ω, ζ}`, given a deterministic finite automaton accepting `K ⊆ X⁺`, it is decidable
whether `K` is an `η`-code, and give only a proof sketch (p. 528). The cases `η = ω` and `η = −ω`
are `Cslib.Language.instDecidableIsOmegaCodeAccepts` and
`Cslib.Language.instDecidableIsNegOmegaCodeAccepts`. This module gives an original, decidable
*sufficient* condition for `η = ζ`; the full decision procedure is not formalized.

Every ζ-code is an ω-code and a `(−ω)`-code (`Cslib.Language.IsZetaCode.isOmegaCode`,
`Cslib.Language.IsZetaCode.isNegOmegaCode`), but the converse fails: `{01, 10}` is both and is not
a ζ-code (Example 3.1(2), p. 525; `Cslib.Language.exists_isBiprefix_not_isZetaCode`), because
`⋯(01)(01)⋯` and `⋯0)(10)(10)⋯` are the same bi-infinite word.

For an ω-code and `(−ω)`-code, two ζ-factorizations with a common cut point are equivalent
(`Cslib.Language.exists_shift_eq_of_zetaFlatten_eq`). So two non-equivalent ζ-factorizations of
the same word never cut at the same position. Reading both factorizations from a factor start of
the first one, the cut-marking product automaton `pairDFA M` sees two marking tracks that are
never marked on the same letter, and pigeonhole on the states at the factor ends of the first
track gives a *disjoint cycle* (`HasDisjointCycle`): a state at a factor end of the first track,
with the second track alive, and a loop back to it that marks both tracks but no letter on both.
This is a reachability question in a finite automaton, hence decidable.

## Main definitions

* `Cslib.Language.zetaDFA`: `pairDFA M` with a record of the marks seen.
* `Cslib.Language.HasDisjointCycle`: a decidable disjoint cycle in `pairDFA M`.

## Main results

* `Cslib.Language.hasDisjointCycle_of_offset`: two marked ω-factorizations over `M.accepts` of
  the same ω-word, one read from an offset, that never mark the same letter give a disjoint
  cycle.
* `Cslib.Language.isZetaCode_accepts_of_not_hasDisjointCycle`: an ω-code and `(−ω)`-code accepted
  by `M` without a disjoint cycle is a ζ-code.
* `Cslib.Language.exists_isZetaCode_of_not_hasDisjointCycle`: the condition applies to the
  automaton of `{a}` over a one-letter alphabet (checked by `decide +kernel`).
* `Cslib.Language.exists_isZetaCode_hasDisjointCycle`: the condition is not necessary; `{00}` is
  a ζ-code whose automaton has a disjoint cycle.

## Not formalized: the full decision procedure for `η = ζ`

A disjoint cycle reading `u` gives two factorizations of the periodic bi-infinite word `u^ζ` with
disjoint cuts. They can be shifts of each other: for `{00}` these are `⋯(00)(00)⋯` cut at even
and at odd positions, so `{00}` is still a ζ-code.

**Obstruction to a criterion that uses only cycles.** No refinement that only inspects cycles,
that is, periodic witnesses `u^ζ` with `|u|`-periodic cuts, can be exact. `K₃ = {00, 11, 10}` is
uniform, hence an ω-code and a `(−ω)`-code (Example 3.1(2), p. 525), and it is not a ζ-code. The
word `⋯111000⋯` (with `1` before position `0` and `0` from position `0` on) has the factorization
cut at the even positions and the one cut at the odd positions, which uses `10` in the middle.
The word is not periodic, so the two factorizations are not shifts of each other. But every
factorization over `K₃` cuts at one parity class. So two factorizations of the same word with
disjoint cuts make every factor of length two lie in `K₃`, which excludes `01`. A periodic word
without the factor `01` is constant, and on a constant word the two parities are shifts of each
other. Hence every periodic bi-infinite word, in particular every disjoint cycle, has only
equivalent factorizations over `K₃`. So non-ζ-ness is not always witnessed by a periodic word,
and a route that bounds and enumerates cycles cannot decide `ζ`.

A plausible exact witness shape is two-sided: a disjoint loop `u_L` at a state `s_L`, a path `w`
from `s_L` to a state `s_R`, and a disjoint loop `u_R` at `s_R`. These give the bi-infinite word
`⋯u_L u_L w u_R u_R⋯`, with two factorizations whose cuts are disjoint. Such factorizations are
non-equivalent whenever that word is not periodic. On `K₃`, `u_L = 11`, `w = 10` and `u_R = 00`.
Showing that some such witness always exists, bounding it, and building the bi-infinite
factorizations from it are not done here. The source's procedure for `ζ` is in a paper not
consulted here.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory Cslib.ForMathlib.DFA

universe u v

variable {α : Type u} {σ : Type v}

/-- In a marked ω-factorization, a marked letter ends a factor. -/
private theorem exists_cumLen_of_snd_flatten [Inhabited α] {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ≠ []) {n : ℕ} (h : ((ls.map markLast).flatten n).2 = true) :
    ∃ a, n + 1 = ls.cumLen (a + 1) := by
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (hls k)
  have hm := ωSequence.cumLen_strictMono hpos
  have hlo := Nat.segment_lower_bound hm ωSequence.cumLen_zero n
  have hup := Nat.segment_upper_bound hm ωSequence.cumLen_zero n
  rw [ωSequence.cumLen_succ] at hup
  have hn : n = ls.cumLen (Nat.segment ls.cumLen n) + (n - ls.cumLen (Nat.segment ls.cumLen n)) :=
    by omega
  rw [hn, snd_flatten_map_markLast hls (by omega)] at h
  refine ⟨Nat.segment ls.cumLen n, ?_⟩
  rw [ωSequence.cumLen_succ]
  simp only [decide_eq_true_eq] at h
  omega

private theorem exists_eq_of_mem_extract {β : Type*} {s : ωSequence β} {m n : ℕ} {x : β}
    (h : x ∈ s.extract m n) : ∃ i, s i = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨m + k, (ωSequence.get_extract (by simpa [ωSequence.length_extract] using hk)).symm⟩

private theorem mem_extract {β : Type*} (s : ωSequence β) {m n p : ℕ} (h₁ : m ≤ p) (h₂ : p < n) :
    s p ∈ s.extract m n := by
  have := ωSequence.get_extract (xs := s) (m := m) (n := n) (k := p - m) (by omega)
  rw [Nat.add_sub_cancel' h₁] at this
  exact this ▸ List.getElem_mem _

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-! ### Disjoint cycles -/

/-- `pairDFA M` together with a record of whether each track has been marked and whether some
letter has been marked on both tracks. -/
@[expose] def zetaDFA :
    DFA (α × Bool × Bool)
      (((Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) ×
        ULift.{v} (Bool × Bool × Bool)) where
  step := fun (s, ⟨(f₁, f₂, f₃)⟩) x => ((pairDFA M).step s x,
    ⟨(f₁ || trackMark₁ x, f₂ || trackMark₂ x, f₃ || (trackMark₁ x && trackMark₂ x))⟩)
  start := ((pairDFA M).start, ⟨(false, false, false)⟩)
  accept := ∅

/-- `zetaDFA M` runs `pairDFA M` and records whether some letter is marked on the first track,
on the second track, and on both. -/
theorem zetaDFA_evalFrom (s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool)
    (f₁ f₂ f₃ : Bool) (z : List (α × Bool × Bool)) :
    (zetaDFA M).evalFrom (s, ⟨(f₁, f₂, f₃)⟩) z =
      ((pairDFA M).evalFrom s z, ⟨(f₁ || z.any trackMark₁, f₂ || z.any trackMark₂,
        f₃ || z.any fun x => trackMark₁ x && trackMark₂ x)⟩) := by
  induction z generalizing s f₁ f₂ f₃ with
  | nil => simp
  | cons x z ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    exact (ih _ _ _ _).trans (by simp [Bool.or_assoc])

/-- A *disjoint cycle* in `pairDFA M`: a state `s` at a factor end of the first track, with the
second track not dead, together with a loop from `s` back to `s` that marks both tracks but
marks no letter on both tracks. -/
@[expose] def HasDisjointCycle : Prop :=
  ∃ s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool,
    pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧
      ReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩) (· = (s, ⟨(true, true, false)⟩))

instance instDecidableHasDisjointCycle [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (HasDisjointCycle M) :=
  haveI : DecidableEq (ULift.{v} (Bool × Bool × Bool)) := inferInstance
  haveI : DecidablePred fun s : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool =>
      pairCut₁ s = some none ∧ pairCut₂ s ≠ none ∧
        ReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩)
          (· = (s, ⟨(true, true, false)⟩)) := fun s =>
    haveI := instDecidableReachesFrom (zetaDFA M) (s, ⟨(false, false, false)⟩)
      (· = (s, ⟨(true, true, false)⟩))
    instDecidableAnd
  Fintype.decidableExistsFintype

/-! ### From two factorizations with disjoint cuts to a disjoint cycle -/

/-- A disjoint cycle from two positions with the same state of `pairDFA M`, marks on both tracks
in between, and no letter marked on both tracks. -/
private theorem hasDisjointCycle_of_take {W : ωSequence (α × Bool × Bool)}
    (s₀ : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool) {T₁ T₂ p₁ p₂ : ℕ}
    (hp₁ : T₁ ≤ p₁ ∧ p₁ < T₂) (hp₂ : T₁ ≤ p₂ ∧ p₂ < T₂) (hw₁ : (W p₁).2.1 = true)
    (hw₂ : (W p₂).2.2 = true) (hno : ∀ i, ((W i).2.1 && (W i).2.2) = false)
    (heq : (pairDFA M).evalFrom s₀ (W.take T₂) = (pairDFA M).evalFrom s₀ (W.take T₁))
    (hs₁ : ((pairDFA M).evalFrom s₀ (W.take T₁)).1.1 = some none)
    (hs₂ : ((pairDFA M).evalFrom s₀ (W.take T₁)).1.2 ≠ none) :
    HasDisjointCycle M := by
  refine ⟨_, hs₁, hs₂, ⟨W.extract T₁ T₂, ?_⟩⟩
  have hT : W.take T₂ = W.take T₁ ++ W.extract T₁ T₂ := by
    rw [← ωSequence.extract_eq_take, ← ωSequence.extract_eq_take,
      ωSequence.append_extract_extract (Nat.zero_le _) (by omega)]
  have ha₁ : (W.extract T₁ T₂).any (·.2.1) = true :=
    List.any_eq_true.mpr ⟨_, mem_extract W hp₁.1 hp₁.2, hw₁⟩
  have ha₂ : (W.extract T₁ T₂).any (·.2.2) = true :=
    List.any_eq_true.mpr ⟨_, mem_extract W hp₂.1 hp₂.2, hw₂⟩
  have ha₃ : ((W.extract T₁ T₂).any fun x => x.2.1 && x.2.2) = false := by
    refine List.any_eq_false.mpr fun x hx => ?_
    obtain ⟨i, rfl⟩ := exists_eq_of_mem_extract hx
    simp [hno i]
  rw [zetaDFA_evalFrom, ← DFA.evalFrom_of_append, ← hT, heq, ha₁, ha₂, ha₃]
  rfl

/-- **Disjoint cycles from disjoint cuts** (original). Let `ls` and `ls'` be factorizations into
nonempty words of `M.accepts` such that the concatenation of `ls'` from position `r` on is the
concatenation of `ls`, and such that no factor end of `ls` is a factor end of `ls'` in this
alignment. Then `pairDFA M` has a disjoint cycle. -/
theorem hasDisjointCycle_of_offset [Inhabited α] [Finite σ] {ls ls' : ωSequence (List α)}
    (h : ∀ k, ls k ∈ M.accepts ∧ ls k ≠ []) (h' : ∀ k, ls' k ∈ M.accepts ∧ ls' k ≠ []) {r : ℕ}
    (hf : ∀ n, ls'.flatten (r + n) = ls.flatten n)
    (hno : ∀ n, ((ls.map markLast).flatten n).2 = true →
      ((ls'.map markLast).flatten (r + n)).2 = false) : HasDisjointCycle M := by
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr (h k).2
  have hpos' : ∀ k, 0 < (ls' k).length := fun k => List.length_pos_iff.mpr (h' k).2
  set e := (ls.map markLast).flatten
  set e' := (ls'.map markLast).flatten
  have hfst : ∀ n, (e' (r + n)).1 = (e n).1 := fun n => by
    have h₁ := congrArg (· (r + n)) (map_fst_flatten_map_markLast fun k => (h' k).2)
    have h₂ := congrArg (· n) (map_fst_flatten_map_markLast fun k => (h k).2)
    simp only [ωSequence.get_map] at h₁ h₂
    rw [h₁, h₂, hf]
  let W : ωSequence (α × Bool × Bool) := ⟨fun n => ((e n).1, (e n).2, (e' (r + n)).2)⟩
  have hW₁ : W.map track₁ = e := ωSequence.ext fun n => rfl
  have hW₂ : W.map track₂ = e'.drop r :=
    ωSequence.ext fun n => by rw [ωSequence.get_drop]; exact Prod.ext (hfst n).symm rfl
  let s₀ : (Option (Option σ) × Option (Option σ)) × ULift.{v} Bool :=
    ((some none, (pairDFA.cutDFA M).evalFrom (some none) (e'.take r)), ⟨false⟩)
  have hrun : ∀ T, ((pairDFA M).evalFrom s₀ (W.take T)).1 =
      ((pairDFA.cutDFA M).evalFrom (some none) (e.take T),
        (pairDFA.cutDFA M).evalFrom (some none) (e'.take (r + T))) := fun T => by
    simp only [pairDFA_evalFrom, ωSequence.map_take, hW₁, hW₂, s₀]
    rw [ωSequence.take_add, DFA.evalFrom_of_append]
  have hid := (ωSequence.cumLen_strictMono hpos).id_le
  have := Fintype.ofFinite σ
  obtain ⟨st, hs⟩ := Finite.exists_infinite_fiber fun k =>
    (pairDFA M).evalFrom s₀ (W.take (ls.cumLen (k + 1)))
  have hs' := Set.infinite_coe_iff.mp hs
  obtain ⟨k₁, hk₁⟩ := hs'.nonempty
  set T₁ := ls.cumLen (k₁ + 1)
  set m := ls'.cumLen (r + T₁) + ((ls' (r + T₁)).length - 1)
  have hTm : r + T₁ ≤ m :=
    ((ωSequence.cumLen_strictMono hpos').id_le _).trans (Nat.le_add_right _ _)
  obtain ⟨k₂, hk₂, hmk⟩ := hs'.exists_gt m
  have hT₁ : k₁ + 1 ≤ T₁ := hid _
  have hT₂ : k₂ + 1 ≤ ls.cumLen (k₂ + 1) := hid _
  have hcum := (ωSequence.cumLen_strictMono hpos).monotone (show k₁ + 1 + 1 ≤ k₂ + 1 by omega)
  have hl₁ := hpos (k₁ + 1)
  have hl₂ := hpos' (r + T₁)
  rw [ωSequence.cumLen_succ] at hcum
  refine hasDisjointCycle_of_take M s₀ (p₁ := T₁ + ((ls (k₁ + 1)).length - 1)) (p₂ := m - r)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ?_ ?_ (fun i => ?_) (hk₂.trans hk₁.symm) ?_ ?_
  · change (e _).2 = true
    rw [snd_flatten_map_markLast (fun k => (h k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₁]
  · change (e' (r + (m - r))).2 = true
    rw [show r + (m - r) = m by omega, snd_flatten_map_markLast (fun k => (h' k).2) (by omega)]
    simp [Nat.sub_add_cancel hl₂]
  · change ((e i).2 && (e' (r + i)).2) = false
    cases he : (e i).2
    · rfl
    · simp [hno i he]
  · rw [hrun, take_cumLen_flatten_map_markLast (fun k => (h k).2)]
    refine cutDFA_evalFrom_encodeCuts M fun u hu => ?_
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hu
    have hin : i < k₁ + 1 := by
      simpa [ωSequence.length_take] using (List.getElem?_eq_some_iff.mp hi).1
    rw [← Option.some_injective _ ((ωSequence.getElem?_take hin).symm.trans hi)]
    exact h i
  · rw [hrun]
    exact cutDFA_evalFrom_take_ne_none M h' _

/-! ### A sufficient condition for ζ-codes -/

/-- **ζ-codes recognized by automata, a sufficient condition** (original). If `M.accepts` is an
ω-code and a `(−ω)`-code, and `pairDFA M` has no disjoint cycle, then `M.accepts` is a ζ-code.
All three hypotheses are decidable (`instDecidableIsOmegaCodeAccepts`,
`instDecidableIsNegOmegaCodeAccepts`, `instDecidableHasDisjointCycle`). -/
theorem isZetaCode_accepts_of_not_hasDisjointCycle [Inhabited α] [Finite σ]
    (hω : IsOmegaCode (M.accepts : Set (List α)))
    (hnω : IsNegOmegaCode (M.accepts : Set (List α))) (hc : ¬HasDisjointCycle M) :
    IsZetaCode (M.accepts : Set (List α)) := by
  refine ⟨hω.1, fun y φ hφ φ' hφ' => ?_⟩
  by_contra hne
  have hK : ∀ u ∈ (M.accepts : Set (List α)), u ≠ [] := fun u hu h0 => hω.1 (h0 ▸ hu)
  have hφne : ∀ i, φ i ≠ [] := fun i => hK _ (hφ.1 i)
  have hφne' : ∀ i, φ' i ≠ [] := fun i => hK _ (hφ'.1 i)
  obtain ⟨j, hj⟩ := hφ.2
  obtain ⟨j', hj'⟩ := hφ'.2
  obtain ⟨p, r, -, hr⟩ := exists_shift_of_position hφne' (j - j')
  have hal : ∀ i : ℤ, zetaFlatten (fun i => φ' (p + i)) (r + i) = zetaFlatten φ i := fun i => by
    rw [hr, hj', hj]
    congr 1
    omega
  refine hc (hasDisjointCycle_of_offset M (ls := ⟨fun k => φ k⟩) (ls' := ⟨fun k => φ' (p + k)⟩)
    (r := r) (fun k => ⟨hφ.1 k, hφne k⟩) (fun k => ⟨hφ'.1 _, hφne' _⟩) (fun n => ?_)
    (fun n hn => ?_))
  · have := hal n
    exact this
  · by_contra hn'
    rw [Bool.not_eq_false] at hn'
    obtain ⟨a, ha⟩ := exists_cumLen_of_snd_flatten (fun k => hφne k) hn
    obtain ⟨b, hb⟩ := exists_cumLen_of_snd_flatten (ls := ⟨fun k => φ' (p + k)⟩)
      (fun k => hφne' _) hn'
    refine hne (exists_shift_eq_of_zetaFlatten_eq hω hnω hφ.1 hφ'.1 (p := (a + 1 : ℕ))
      (p' := p + (b + 1 : ℕ)) (funext fun i => ?_))
    have hb' := zetaFlatten_natCast_add (φ := fun i => φ' (p + i)) (fun i => hφne' _) (b + 1) i
    simp only [add_assoc] at hb' ⊢
    rw [zetaFlatten_natCast_add hφne, hb', ← ha, ← hb, ← hal]
    congr 1
    push_cast
    omega

/-! ### The condition applies -/

/-- An automaton for `{a}` over the one-letter alphabet `Unit`. -/
private def singleDFA : DFA Unit (Fin 3) where
  step p _ := if p = 0 then 1 else 2
  start := 0
  accept := {p | p = 1}

private instance : DecidablePred (· ∈ singleDFA.accept) :=
  fun p => inferInstanceAs (Decidable (p = 1))

private theorem mem_accepts_singleDFA (w : List Unit) : w ∈ singleDFA.accepts ↔ w = [()] := by
  have h2 : ∀ w, singleDFA.evalFrom 2 w = 2 := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih => rw [DFA.evalFrom_cons]; exact ih
  change singleDFA.evalFrom 0 w = 1 ↔ _
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · decide
  · cases a
    decide
  · rw [DFA.evalFrom_cons, DFA.evalFrom_cons, show singleDFA.step (singleDFA.step 0 a) b = 2 from
      rfl, h2]
    simp

/-- **The condition applies** (original). The automaton of `{a}` over a one-letter alphabet
accepts an ω-code and a `(−ω)`-code and has no disjoint cycle (checked by `decide +kernel`), so
`isZetaCode_accepts_of_not_hasDisjointCycle` shows that its language is a ζ-code. -/
theorem exists_isZetaCode_of_not_hasDisjointCycle :
    ∃ (M : DFA Unit (Fin 3)) (_ : DecidablePred (· ∈ M.accept)),
      IsOmegaCode (M.accepts : Set (List Unit)) ∧ IsNegOmegaCode (M.accepts : Set (List Unit)) ∧
        ¬HasDisjointCycle M ∧ IsZetaCode (M.accepts : Set (List Unit)) := by
  have hω : IsOmegaCode (singleDFA.accepts : Set (List Unit)) :=
    ⟨fun h => by simpa using (mem_accepts_singleDFA []).mp h, fun ls ls' h h' _ =>
      ωSequence.ext fun k => by
        rw [(mem_accepts_singleDFA _).mp (h k), (mem_accepts_singleDFA _).mp (h' k)]⟩
  have hnω : IsNegOmegaCode (singleDFA.accepts : Set (List Unit)) := by
    have : Language.reverse singleDFA.accepts = singleDFA.accepts := by
      ext w
      rw [Language.mem_reverse, mem_accepts_singleDFA, mem_accepts_singleDFA]
      constructor <;> intro h
      · simpa using congrArg List.reverse h
      · simp [h]
    unfold IsNegOmegaCode
    rw [this]
    exact hω
  have hc : ¬HasDisjointCycle singleDFA := by decide +kernel
  exact ⟨singleDFA, inferInstance, hω, hnω, hc,
    isZetaCode_accepts_of_not_hasDisjointCycle singleDFA hω hnω hc⟩

/-! ### The condition is not necessary -/

/-- An automaton for `{00}` over `Bool`. -/
private def zeroZeroDFA : DFA Bool (Fin 4) where
  step p a := if a = false ∧ p < 2 then p + 1 else 3
  start := 0
  accept := {p | p = 2}

private instance : DecidablePred (· ∈ zeroZeroDFA.accept) :=
  fun p => inferInstanceAs (Decidable (p = 2))

private theorem mem_accepts_zeroZeroDFA (w : List Bool) :
    w ∈ zeroZeroDFA.accepts ↔ w = [false, false] := by
  have h3 : ∀ w, zeroZeroDFA.evalFrom 3 w = 3 := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [DFA.evalFrom_cons, show zeroZeroDFA.step 3 a = 3 by cases a <;> rfl, ih]
  change zeroZeroDFA.evalFrom 0 w = 2 ↔ _
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · decide
  · cases a <;> decide
  · cases a <;> cases b <;> decide
  · have hs : zeroZeroDFA.evalFrom 0 [a, b, c] = 3 := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [show a :: b :: c :: w = [a, b, c] ++ w from rfl, DFA.evalFrom_of_append, hs, h3]
    simp

/-- **The condition is not necessary** (original). `{00}` is a ζ-code, but its automaton has a
disjoint cycle: on `⋯000⋯` the factorizations cut at the even and at the odd positions, which are
shifts of each other. -/
theorem exists_isZetaCode_hasDisjointCycle :
    ∃ (M : DFA Bool (Fin 4)) (_ : DecidablePred (· ∈ M.accept)),
      IsZetaCode (M.accepts : Set (List Bool)) ∧ HasDisjointCycle M := by
  refine ⟨zeroZeroDFA, inferInstance, ⟨fun h => by simpa using (mem_accepts_zeroZeroDFA []).mp h,
    fun y φ hφ φ' hφ' => ⟨0, fun i => ?_⟩⟩, ((some none, some (some 1)), ⟨true⟩), rfl, by simp,
    [(false, false, true), (false, true, false)], by decide +kernel⟩
  rw [(mem_accepts_zeroZeroDFA _).mp (hφ.1 i), (mem_accepts_zeroZeroDFA _).mp (hφ'.1 (0 + i))]

end Cslib.Language
