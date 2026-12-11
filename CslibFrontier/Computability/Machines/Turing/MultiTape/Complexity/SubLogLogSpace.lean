/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.ConstantSpace
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The `o(log log n)` space gap for multi-tape Turing machines

Any finite-state nondeterministic (and hence also any deterministic) off-line multi-tape Turing
machine (`Turing.MultiTapeNTM`, with a read-only two-way input tape clamped at left and right
endmarkers, `k` two-way work tapes, and a write-only output tape) whose computation paths on every
input of length `n` visit at most `s n` work-tape cells with `s n = o(log log n)` actually uses
only a constant number of work-tape cells across all inputs
(`exists_const_runsInSpace_of_isLittleO_log_log`).
Combined with `ConstantSpace`, every language recognized by such a machine is regular
(`isRegular_of_isLittleO_log_log`).

## Proof overview

Suppose for contradiction that the space visited by `ntm` is unbounded. Given any threshold `N`,
let `S_N = sup_{m < N} s m`, pick a shortest input word `w` (necessarily of length `n ≥ N`)
admitting a computation path `p` with `S_N < p.space`, and among such paths on `w` pick one of
minimum length `T`.

1. **Extreme-cell witnesses:** on each work tape `r : Fin k`, the visited cells lie between the
   minimum and maximum visited coordinates `a_r, b_r`, realized at witness steps `W` (`|W| ≤ 2 k`).
   By discrete intermediate value (`RunPath.uIcc_workTapePos_subset_visitedByTapeHead`), any path
   visiting every `a_r` and `b_r` uses at least `p.space` cells.
2. **Bounded core multiplicity:** between consecutive witness steps, no configuration core
   `(inputPos, storage)` can repeat, otherwise excising the intervening loop produces a strictly
   shorter computation path on `w` still visiting all `a_r, b_r`. Thus each core occurs at most
   `2 k + 1` times along `p`.
3. **Crossing sequences and cut-and-paste:** since every storage along `p` fits inside
   `p.spaceUsedByTape` with total size `≤ s n`, at most `M = storageBound Symbol State k (s n)`
   storages occur, so the crossing sequence across any interior boundary `b ∈ {1, ..., n}` has
   length at most `2 (2 k + 1) M`. If `n > (2 k + 1) (M + 1) ^ (2 (2 k + 1) M)`, pigeonhole yields
   boundaries `1 ≤ i < j ≤ n` with the same crossing sequence and no witness input-head position
   between `i` and `j`. Splicing out `w[i..j)` yields a computation path on the shorter word
   `w.take i ++ w.drop j` visiting every witness storage, hence using `> S_N` space, contradicting
   minimality of `n`.
4. **Asymptotic contradiction:** therefore
   `n ≤ (2 k + 1) (M + 1) ^ (2 (2 k + 1) M) ≤ 2 ^ 2 ^ (C s n + A)`
   for arbitrarily large `n`, forcing `log (log n) ≤ C s n + A` infinitely often and contradicting
   `s n = o(log log n)`.

## Main results

* `Turing.MultiTapeNTM.exists_const_runsInSpace_of_isLittleO_log_log`: an `o(log log n)` space
  bound on a finite-state `MultiTapeNTM` collapses to a global constant space bound.
* `Turing.MultiTapeNTM.isRegular_of_isLittleO_log_log`: every language recognized by a
  finite-state `MultiTapeNTM` within space `o(log log n)` is regular.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_const_space_of_isLittleO_log_log`: on raw
  bit words (`encBits`), any `o(log log n)` space bound collapses to a constant space bound while
  preserving the machine, computed function, and time bound.

## References

* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of Memory Limited
  Computations*][StearnsHartmanisLewis1965]
* [J. E. Hopcroft, J. D. Ullman, *Some Results on Tape-Bounded Turing
  Machines*][HopcroftUllman1969]
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of View*,
  Section 3][CaludeHromkovic1997]
-/

public section

namespace Turing

namespace MultiTapeNTM

section CoreAndLoop

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State} {w : List Symbol}

/-- A single step depends only on `core` (not on the write-only output tape). -/
private lemma step_of_core_eq {c₁ c₂ d₁ : Cfg k Symbol State w}
    (hstep : ntm.Step c₁ c₂) (hcore : d₁.core = c₁.core) :
    ∃ d₂ : Cfg k Symbol State w, ntm.Step d₁ d₂ ∧ d₂.core = c₂.core := by
  rcases c₁ with ⟨q₁, i₁, wt₁, wp₁, out₁⟩
  rcases d₁ with ⟨q₁', i₁', wt₁', wp₁', out₁'⟩
  simp only [Cfg.core, Cfg.storage, Prod.mk.injEq, Storage.mk.injEq] at hcore
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcore
  cases q₁' with
  | none =>
    rw [(step_of_halt rfl).mp hstep]
    exact ⟨_, (step_of_halt rfl).mpr rfl, rfl⟩
  | some q =>
    simp only [Step] at hstep ⊢
    obtain ⟨action, hTr, rfl⟩ := hstep
    exact ⟨action.apply ⟨some q, i₁', wt₁', wp₁', out₁'⟩, ⟨action, hTr, rfl⟩, rfl⟩

/-- Transport a `RunPath` to a new starting configuration with the same `core`. -/
private lemma exists_runPath_of_core_eq (q : ntm.RunPath w) (d₀ : Cfg k Symbol State w)
    (hcore : d₀.core = q.head.core) :
    ∃ q' : ntm.RunPath w, q'.head = d₀ ∧ ∃ hlen : q'.length = q.length,
      ∀ i : Fin (q.length + 1), (q' (i.cast (by omega))).core = (q i).core := by
  induction q using RelSeries.inductionOn' with
  | singleton c =>
    refine ⟨RelSeries.singleton _ d₀, rfl, rfl, fun i => ?_⟩
    fin_cases i
    exact hcore
  | snoc q c hstep ih =>
    obtain ⟨q', hhead, hlen, hcores⟩ := ih (by simpa using hcore)
    have hlast_core : q'.last.core = q.last.core := by
      have h := hcores (Fin.last q.length)
      simpa [RelSeries.last, hlen] using h
    obtain ⟨d', hd'_step, hd'_core⟩ := step_of_core_eq hstep hlast_core
    refine ⟨q'.snoc d' hd'_step, by rw [RelSeries.head_snoc]; exact hhead,
      by simp [hlen], fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last (q.snoc c hstep).length).cast
          (show (q.snoc c hstep).length + 1 = (q'.snoc d' hd'_step).length + 1 by simp [hlen]) =
          Fin.last (q'.snoc d' hd'_step).length := Fin.ext (by simp [hlen])
      rw [h1]
      change (q'.snoc d' hd'_step).last.core = (q.snoc c hstep).last.core
      rw [RelSeries.last_snoc, RelSeries.last_snoc]
      exact hd'_core
    · let j₀ : Fin (q.length + 1) := j.cast (by simp)
      have h1 : (j.castSucc).cast
          (show (q.snoc c hstep).length + 1 = (q'.snoc d' hd'_step).length + 1 by simp [hlen]) =
          Fin.cast (by simp)
            (Fin.castSucc (j₀.cast (show q.length + 1 = q'.length + 1 by omega))) :=
        Fin.ext rfl
      have h2 : j.castSucc = Fin.cast (by simp) j₀.castSucc := Fin.ext rfl
      rw [h1, h2, RelSeries.snoc_cast_castSucc, RelSeries.snoc_cast_castSucc]
      exact hcores j₀

/-- If a storage occurs in `q`, it also occurs in `q.smash seg`. -/
private lemma exists_storage_smash_left {w' : List Symbol}
    (q seg : ntm.RunPath w') (hsmash : q.last = seg.head)
    {st : Storage Symbol State k} (h : ∃ v : Fin (q.length + 1), (q v).storage = st) :
    ∃ v' : Fin ((q.smash seg hsmash).length + 1), ((q.smash seg hsmash) v').storage = st :=
  let ⟨v, hv⟩ := h
  ⟨v.castLE (by simp), by simpa [RelSeries.smash_castLE] using hv⟩

/-- If a storage occurs in `seg`, it also occurs in `q.smash seg`. -/
private lemma exists_storage_smash_right {w' : List Symbol}
    (q seg : ntm.RunPath w') (hsmash : q.last = seg.head)
    {st : Storage Symbol State k} (h : ∃ v : Fin (seg.length + 1), (seg v).storage = st) :
    ∃ v' : Fin ((q.smash seg hsmash).length + 1), ((q.smash seg hsmash) v').storage = st := by
  obtain ⟨v, hv⟩ := h
  refine ⟨Fin.natAdd q.length v, ?_⟩
  have heq : (q.smash seg hsmash) (Fin.natAdd q.length v) = seg v := by
    dsimp only [RelSeries.smash]
    exact Fin.addCases_right (m := q.length) (n := seg.length + 1) v
  rw [heq]
  exact hv

/-- Replacing the tail of a computation path after a repeated `core` yields a strictly shorter
computation path that still visits the storage of every configuration outside `(t₁, t₂)`. -/
private lemma excise_loop (p : ntm.ComputationPath w) {t₁ t₂ : Fin (p.length + 1)}
    (hlt : t₁ < t₂) (hcore : (p.toRunPath t₁).core = (p.toRunPath t₂).core) :
    ∃ q : ntm.ComputationPath w, q.length < p.length ∧
      ∀ t : Fin (p.length + 1), t ≤ t₁ ∨ t₂ ≤ t →
        ∃ u : Fin (q.length + 1), (q.toRunPath u).storage = (p.toRunPath t).storage := by
  let pref : ntm.RunPath w := p.toRunPath.take t₁
  let suf : ntm.RunPath w := p.toRunPath.drop t₂
  have hmatch : pref.last.core = suf.head.core := by
    simp only [pref, suf, RelSeries.last_take, RelSeries.head_drop]
    exact hcore
  obtain ⟨suf', hsuf'_head, hsuf'_len, hsuf'_cores⟩ :=
    exists_runPath_of_core_eq suf pref.last hmatch
  let r : ntm.RunPath w := pref.smash suf' hsuf'_head.symm
  have hhead_r : r.head = ntm.initCfg w := by
    rw [RelSeries.head_smash]
    change (p.toRunPath.take t₁).head = ntm.initCfg w
    rw [RelSeries.head_take]
    exact p.head_eq
  have hlen : r.length < p.length := by
    change pref.length + suf'.length < p.length
    rw [hsuf'_len]
    simp only [pref, suf, RelSeries.take_length, RelSeries.drop_length]
    omega
  refine ⟨⟨r, hhead_r⟩, hlen, fun t ht => ?_⟩
  rcases ht with hle | hge
  · exact exists_storage_smash_left pref suf' hsuf'_head.symm
      ⟨⟨t.val, by simp only [pref, RelSeries.take_length]; omega⟩, rfl⟩
  · let off : ℕ := t.val - t₂.val
    have hoff_lt : off < suf.length + 1 := by
      simp only [suf, RelSeries.drop_length]; omega
    refine exists_storage_smash_right pref suf' hsuf'_head.symm
      ⟨⟨off, by rw [hsuf'_len]; exact hoff_lt⟩, ?_⟩
    have hc : (suf' ⟨off, by rw [hsuf'_len]; exact hoff_lt⟩).storage =
        (suf ⟨off, hoff_lt⟩).storage := congrArg Prod.snd (hsuf'_cores ⟨off, hoff_lt⟩)
    have hdrop : suf ⟨off, hoff_lt⟩ = p.toRunPath t := by
      change p.toRunPath ⟨off + t₂.val, _⟩ = p.toRunPath t
      congr 1
      apply Fin.ext
      dsimp only [off]
      omega
    rw [hc, hdrop]

/-- If a run path visits both `a` and `b` on tape `r`, it visits every coordinate in `[a, b]`. -/
private lemma Icc_subset_visitedByTapeHead (p : ntm.RunPath w) (r : Fin k) {a b : ℤ}
    (ha : a ∈ p.visitedByTapeHead r) (hb : b ∈ p.visitedByTapeHead r) :
    Finset.Icc a b ⊆ p.visitedByTapeHead r := by
  obtain ⟨t₁, -, ht₁⟩ := Finset.mem_image.mp ha
  obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp hb
  intro z hz
  rw [Finset.mem_Icc] at hz
  have hz' : z ∈ Finset.uIcc ((p t₁).workTapePos r) ((p t₂).workTapePos r) := by
    rw [ht₁, ht₂, Finset.mem_uIcc]
    exact ⟨le_trans (min_le_left a b) hz.1, le_trans hz.2 (le_max_right a b)⟩
  rcases le_total t₁ t₂ with hle | hle
  · let sub : ntm.RunPath w :=
      (p.drop t₁).take ⟨t₂.val - t₁.val, by simp [RelSeries.drop_length]; omega⟩
    have hhead : sub.head = p t₁ := by simp [sub]
    have hlast : sub.last = p t₂ := by
      simp only [sub, RelSeries.last_take]
      change p ⟨(t₂.val - t₁.val) + t₁.val, _⟩ = p t₂
      congr 1
      apply Fin.ext
      dsimp only
      omega
    have hmem : z ∈ sub.visitedByTapeHead r :=
      sub.uIcc_workTapePos_subset_visitedByTapeHead r (by rwa [hhead, hlast])
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmem
    have hu_lt : u.val ≤ t₂.val - t₁.val := Nat.le_of_lt_succ u.isLt
    exact Finset.mem_image.mpr ⟨⟨u.val + t₁.val, by have := t₂.isLt; omega⟩,
      Finset.mem_univ _, hu⟩
  · let sub : ntm.RunPath w :=
      (p.drop t₂).take ⟨t₁.val - t₂.val, by simp [RelSeries.drop_length]; omega⟩
    have hhead : sub.head = p t₂ := by simp [sub]
    have hlast : sub.last = p t₁ := by
      simp only [sub, RelSeries.last_take]
      change p ⟨(t₁.val - t₂.val) + t₂.val, _⟩ = p t₁
      congr 1
      apply Fin.ext
      dsimp only
      omega
    have hmem : z ∈ sub.visitedByTapeHead r :=
      sub.uIcc_workTapePos_subset_visitedByTapeHead r (by
        rw [hhead, hlast, Finset.uIcc_comm]; exact hz')
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hmem
    have hu_lt : u.val ≤ t₁.val - t₂.val := Nat.le_of_lt_succ u.isLt
    exact Finset.mem_image.mpr ⟨⟨u.val + t₂.val, by have := t₁.isLt; omega⟩,
      Finset.mem_univ _, hu⟩

/-- Any run path visiting both endpoints of the visited interval on every tape of `p` uses at least
as much space as `p`. -/
private lemma space_le_of_visits_extremes {w' : List Symbol}
    (p : ntm.RunPath w) (q : ntm.RunPath w')
    (hvis : ∀ r : Fin k,
      (p.visitedByTapeHead r).min' (by
        refine ⟨(p 0).workTapePos r, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩) ∈
          q.visitedByTapeHead r ∧
      (p.visitedByTapeHead r).max' (by
        refine ⟨(p 0).workTapePos r, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩) ∈
          q.visitedByTapeHead r) :
    p.space ≤ q.space := by
  refine Finset.sum_le_sum fun r _ => ?_
  have hne : (p.visitedByTapeHead r).Nonempty :=
    ⟨(p 0).workTapePos r, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hsub₁ : p.visitedByTapeHead r ⊆
      Finset.Icc ((p.visitedByTapeHead r).min' hne) ((p.visitedByTapeHead r).max' hne) :=
    fun z hz => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
  have hsub₂ := Icc_subset_visitedByTapeHead q r (hvis r).1 (hvis r).2
  exact Finset.card_le_card (hsub₁.trans hsub₂)

end CoreAndLoop

/-! ### Left and right path transport across a cut -/

section Transport

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State}

private lemma signType_cast_cases (d : SignType) :
    (d.cast : ℤ) = -1 ∨ (d.cast : ℤ) = 0 ∨ (d.cast : ℤ) = 1 := by
  cases d <;> simp

private lemma inputPos_step_abs_sub_le {w : List Symbol} {c₁ c₂ : Cfg k Symbol State w}
    (hstep : ntm.Step c₁ c₂) :
    c₂.inputPos.val ≤ c₁.inputPos.val + 1 ∧ c₁.inputPos.val ≤ c₂.inputPos.val + 1 := by
  rcases hq : c₁.state with _ | q
  · rw [(step_of_halt hq).mp hstep]; omega
  · simp only [Step, hq] at hstep
    obtain ⟨action, -, rfl⟩ := hstep
    have hv := val_moveInputPos_eq c₁.inputPos action.inputTape
    have hmc := signType_cast_cases action.inputTape
    have hlt := c₁.inputPos.isLt
    simp only [Action.apply_inputPos]
    omega

/-- Generic shifted step transport: a step of `ntm` on `w` mirrors onto `w'` with input head
position shifted left by `δ` whenever the read symbol and moved head position match. -/
private lemma step_transport_shifted {w w' : List Symbol} {δ : ℕ}
    {c₁ c₂ : Cfg k Symbol State w} (hstep : ntm.Step c₁ c₂)
    (hpos₁ : c₁.inputPos.val - δ < w'.length + 2)
    (hpos₂ : c₂.inputPos.val - δ < w'.length + 2)
    (hsym : ∀ out,
      (⟨c₁.state, ⟨c₁.inputPos.val - δ, hpos₁⟩,
        c₁.workTapes, c₁.workTapePos, out⟩ : Cfg k Symbol State w').inputSymbol = c₁.inputSymbol)
    (hmv : ∀ d : SignType,
      (moveInputPos (⟨c₁.inputPos.val - δ, hpos₁⟩ : Fin (w'.length + 2)) d).val =
        (moveInputPos c₁.inputPos d).val - δ)
    (out : List Symbol) :
    ∃ out' : List Symbol,
      ntm.Step (input := w')
        ⟨c₁.state, ⟨c₁.inputPos.val - δ, hpos₁⟩, c₁.workTapes, c₁.workTapePos, out⟩
        ⟨c₂.state, ⟨c₂.inputPos.val - δ, hpos₂⟩, c₂.workTapes, c₂.workTapePos, out'⟩ := by
  rcases hq : c₁.state with _ | q
  · obtain rfl := ((step_of_halt hq).mp hstep).symm
    let d : Cfg k Symbol State w' :=
      ⟨none, ⟨c₁.inputPos.val - δ, hpos₁⟩, c₁.workTapes, c₁.workTapePos, out⟩
    refine ⟨out, ?_⟩
    simp only [hq]
    exact (step_of_halt (c := d) rfl).mpr rfl
  · simp only [Step, hq] at hstep
    obtain ⟨action, hTr, rfl⟩ := hstep
    let d₁ : Cfg k Symbol State w' :=
      ⟨some q, ⟨c₁.inputPos.val - δ, hpos₁⟩, c₁.workTapes, c₁.workTapePos, out⟩
    have hsym' : d₁.inputSymbol = c₁.inputSymbol := by
      simpa only [hq] using hsym out
    have hstep_d₁ : ntm.Step d₁ (action.apply d₁) := by
      have hd₁_st : d₁.state = some q := rfl
      simp only [Step, hd₁_st]
      exact ⟨action, hsym'.symm ▸ hTr, rfl⟩
    refine ⟨out ++ action.output.toList, ?_⟩
    convert hstep_d₁ using 1
    exact Cfg.ext rfl (Fin.ext (hmv action.inputTape).symm) rfl rfl rfl

/-- Extend a computation path `q` on `w'` by transporting the segment `p[a..b]` with input head
position shifted left by `δ`, preserving all previously visited and newly visited storages. -/
private lemma extend_shifted_segment {w w' : List Symbol} {δ : ℕ}
    (p : ntm.RunPath w) (q : ntm.ComputationPath w')
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (hpos : ∀ t, a ≤ t → ∀ ht : t ≤ b, (p ⟨t, by omega⟩).inputPos.val - δ < w'.length + 2)
    (hstep_tr : ∀ t (_ : a ≤ t) (_ : t < b) (out : List Symbol),
      ∃ out' : List Symbol,
        ntm.Step (input := w')
          ⟨(p ⟨t, by omega⟩).state,
            ⟨(p ⟨t, by omega⟩).inputPos.val - δ, hpos t (by omega) (by omega)⟩,
            (p ⟨t, by omega⟩).workTapes, (p ⟨t, by omega⟩).workTapePos, out⟩
          ⟨(p ⟨t + 1, by omega⟩).state,
            ⟨(p ⟨t + 1, by omega⟩).inputPos.val - δ, hpos (t + 1) (by omega) (by omega)⟩,
            (p ⟨t + 1, by omega⟩).workTapes, (p ⟨t + 1, by omega⟩).workTapePos, out'⟩)
    (ha_pos : q.last.inputPos.val = (p ⟨a, by omega⟩).inputPos.val - δ)
    (ha_st : (p ⟨a, by omega⟩).storage = q.last.storage) :
    ∃ q' : ntm.ComputationPath w',
      q'.last.inputPos.val = (p ⟨b, by omega⟩).inputPos.val - δ ∧
      q'.last.storage = (p ⟨b, by omega⟩).storage ∧
      (∀ st, (∃ v : Fin (q.length + 1), (q.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st) ∧
      (∀ t, a ≤ t → ∀ ht : t ≤ b,
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = (p ⟨t, by omega⟩).storage) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨q, ha_pos, ha_st.symm, fun _ h => h, fun t ht₁ ht₂ => ?_⟩
    have ht : t = a := by omega
    subst ht
    exact ⟨Fin.last _, ha_st.symm⟩
  | succ d ih =>
    obtain ⟨q₁, hlast_pos, hlast_st, hold, hvis⟩ := ih (Nat.le_add_right a d) (by omega)
      (fun t ht₁ ht₂ => hpos t ht₁ (by omega)) (fun t ht₁ ht₂ => hstep_tr t ht₁ (by omega))
      ha_pos ha_st
    obtain ⟨out', hstep_q⟩ := hstep_tr (a + d) (by omega) (by omega) q₁.last.output
    have hq₁_eq : q₁.last =
        ⟨(p ⟨a + d, by omega⟩).state,
          ⟨(p ⟨a + d, by omega⟩).inputPos.val - δ, hpos (a + d) (by omega) (by omega)⟩,
          (p ⟨a + d, by omega⟩).workTapes, (p ⟨a + d, by omega⟩).workTapePos, q₁.last.output⟩ :=
      Cfg.ext (congrArg Storage.state hlast_st) (Fin.ext hlast_pos)
        (congrArg Storage.workTapes hlast_st) (congrArg Storage.workTapePos hlast_st) rfl
    rw [← hq₁_eq] at hstep_q
    let q' : ntm.ComputationPath w' :=
      ⟨q₁.toRunPath.snoc _ hstep_q, by rw [RelSeries.head_snoc]; exact q₁.head_eq⟩
    have hfin : (⟨a + d + 1, by omega⟩ : Fin (p.length + 1)) = ⟨a + (d + 1), by omega⟩ :=
      Fin.ext (Nat.add_assoc a d 1)
    have hsnoc_mem : ∀ st, (∃ v : Fin (q₁.length + 1), (q₁.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st := fun st ⟨v, hv⟩ =>
      ⟨Fin.cast (by simp [q']) v.castSucc, by
        change (q₁.toRunPath.snoc _ hstep_q (Fin.cast _ v.castSucc)).storage = st
        rw [RelSeries.snoc_cast_castSucc]
        exact hv⟩
    refine ⟨q', ?_, ?_, fun st hst => hsnoc_mem st (hold st hst), fun t ht₁ ht₂ => ?_⟩
    · change (RelSeries.last (q₁.toRunPath.snoc _ hstep_q)).inputPos.val = _
      rw [RelSeries.last_snoc]
      dsimp only
      rw [hfin]
    · change (RelSeries.last (q₁.toRunPath.snoc _ hstep_q)).storage = _
      rw [RelSeries.last_snoc]
      change (p ⟨a + d + 1, _⟩).storage = _
      rw [hfin]
    · by_cases ht_last : t = a + d + 1
      · subst ht_last
        refine ⟨Fin.last _, ?_⟩
        change (RelSeries.last (q₁.toRunPath.snoc _ hstep_q)).storage = _
        rw [RelSeries.last_snoc]
        rfl
      · exact hsnoc_mem _ (hvis t ht₁ (by omega))

/-- Extend `q` on `w.take i ++ w.drop j` by a left-side segment of `p` (`inputPos ≤ i`). -/
private lemma extend_left_segment {w : List Symbol} {i j : ℕ}
    (_hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length)
    (p : ntm.RunPath w) (q : ntm.ComputationPath (w.take i ++ w.drop j))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (hleft : ∀ t, a ≤ t → ∀ ht : t < b, (p ⟨t, by omega⟩).inputPos.val ≤ i)
    (ha_le : (p ⟨a, by omega⟩).inputPos.val ≤ i + 1)
    (ha_pos : q.last.inputPos.val = (p ⟨a, by omega⟩).inputPos.val)
    (ha_st : (p ⟨a, by omega⟩).storage = q.last.storage) :
    ∃ q' : ntm.ComputationPath (w.take i ++ w.drop j),
      q'.last.inputPos.val = (p ⟨b, by omega⟩).inputPos.val ∧
      q'.last.storage = (p ⟨b, by omega⟩).storage ∧
      (∀ st, (∃ v : Fin (q.length + 1), (q.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st) ∧
      (∀ t, a ≤ t → ∀ ht : t ≤ b,
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = (p ⟨t, by omega⟩).storage) := by
  let w' := w.take i ++ w.drop j
  have hw' : w'.length = i + (w.length - j) := by simp [w', Nat.min_eq_left (hij.trans hj)]
  have hpos : ∀ t, a ≤ t → ∀ ht : t ≤ b, (p ⟨t, by omega⟩).inputPos.val - 0 < w'.length + 2 := by
    intro t ht₁ ht₂
    by_cases hlt : t < b
    · have := hleft t ht₁ hlt
      omega
    · by_cases hta : t = a
      · subst hta
        omega
      · have hprev := hleft (t - 1) (by omega) (by omega)
        have hstep := inputPos_step_abs_sub_le (p.step ⟨t - 1, by omega⟩)
        have hfin₁ : (⟨t - 1, by omega⟩ : Fin p.length).castSucc = ⟨t - 1, by omega⟩ := Fin.ext rfl
        have hfin₂ : (⟨t - 1, by omega⟩ : Fin p.length).succ = ⟨t, by omega⟩ :=
          Fin.ext (Nat.sub_add_cancel (by omega))
        rw [hfin₁, hfin₂] at hstep
        omega
  refine extend_shifted_segment (δ := 0) p q hab hb hpos ?_ ha_pos ha_st
  intro t ht₁ ht₂ out
  set c₁ := p (⟨t, by omega⟩ : Fin p.length).castSucc
  have hc₁ : c₁.inputPos.val ≤ i := hleft t ht₁ ht₂
  refine step_transport_shifted (δ := 0) (p.step ⟨t, by omega⟩)
    (hpos t ht₁ (by omega)) (hpos (t + 1) (by omega) (by omega)) (fun out₀ => ?_) (fun d => ?_) out
  · let d₁ : Cfg k Symbol State w' :=
      ⟨c₁.state, ⟨c₁.inputPos.val - 0, hpos t ht₁ (by omega)⟩, c₁.workTapes, c₁.workTapePos, out₀⟩
    change d₁.inputSymbol = c₁.inputSymbol
    by_cases h0 : c₁.inputPos.val = 0
    · rw [inputSymbol_eq_none_of_boundary (cfg := d₁) (Or.inl h0),
        inputSymbol_eq_none_of_boundary (cfg := c₁) (Or.inl h0)]
    · rw [inputSymbolInner (cfg := d₁) (c₁.inputPos.val - 1) (by dsimp [d₁]; omega) (by omega),
        inputSymbolInner (cfg := c₁) (c₁.inputPos.val - 1) (by omega) (by omega)]
      congr 1
      dsimp only [w']
      rw [List.getElem_append_left (by simp [Nat.min_eq_left (hij.trans hj)]; omega),
        List.getElem_take]
  · have hv₁ := val_moveInputPos_eq
      (⟨c₁.inputPos.val - 0, hpos t ht₁ (by omega)⟩ : Fin (w'.length + 2)) d
    have hv₂ := val_moveInputPos_eq c₁.inputPos d
    change (moveInputPos (⟨c₁.inputPos.val - 0, hpos t ht₁ (by omega)⟩ : Fin (w'.length + 2))
      d).val = (moveInputPos c₁.inputPos d).val - 0
    rcases signType_cast_cases d with hm | hm | hm <;>
      simp only [hm] at hv₁ hv₂ <;> omega

/-- Extend `q` on `w.take i ++ w.drop j` by a right-side segment of `p` (`j + 1 ≤ inputPos`),
shifting `inputPos.val` left by `j - i`. -/
private lemma extend_right_segment {w : List Symbol} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length)
    (p : ntm.RunPath w) (q : ntm.ComputationPath (w.take i ++ w.drop j))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (hright : ∀ t, a ≤ t → ∀ ht : t < b, j + 1 ≤ (p ⟨t, by omega⟩).inputPos.val)
    (ha_pos : q.last.inputPos.val = (p ⟨a, by omega⟩).inputPos.val - (j - i))
    (ha_st : (p ⟨a, by omega⟩).storage = q.last.storage) :
    ∃ q' : ntm.ComputationPath (w.take i ++ w.drop j),
      q'.last.inputPos.val = (p ⟨b, by omega⟩).inputPos.val - (j - i) ∧
      q'.last.storage = (p ⟨b, by omega⟩).storage ∧
      (∀ st, (∃ v : Fin (q.length + 1), (q.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st) ∧
      (∀ t, a ≤ t → ∀ ht : t ≤ b,
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = (p ⟨t, by omega⟩).storage) := by
  let w' := w.take i ++ w.drop j
  have hw' : w'.length = i + (w.length - j) := by simp [w', Nat.min_eq_left (hij.trans hj)]
  have hpos : ∀ t, a ≤ t → ∀ ht : t ≤ b,
      (p ⟨t, by omega⟩).inputPos.val - (j - i) < w'.length + 2 := fun t _ _ => by
    have := (p ⟨t, by omega⟩).inputPos.isLt
    omega
  refine extend_shifted_segment (δ := j - i) p q hab hb hpos ?_ ha_pos ha_st
  intro t ht₁ ht₂ out
  set c₁ := p (⟨t, by omega⟩ : Fin p.length).castSucc
  have hc₁ : j + 1 ≤ c₁.inputPos.val := hright t ht₁ ht₂
  refine step_transport_shifted (δ := j - i) (p.step ⟨t, by omega⟩)
    (hpos t ht₁ (by omega)) (hpos (t + 1) (by omega) (by omega)) (fun out₀ => ?_) (fun d => ?_) out
  · let d₁ : Cfg k Symbol State w' :=
      ⟨c₁.state, ⟨c₁.inputPos.val - (j - i), hpos t ht₁ (by omega)⟩,
        c₁.workTapes, c₁.workTapePos, out₀⟩
    change d₁.inputSymbol = c₁.inputSymbol
    by_cases hend : c₁.inputPos.val = w.length + 1
    · rw [inputSymbol_eq_none_of_boundary (cfg := d₁) (Or.inr (by dsimp [d₁]; omega)),
        inputSymbol_eq_none_of_boundary (cfg := c₁) (Or.inr hend)]
    · have hlt_w : c₁.inputPos.val - 1 < w.length := by have := c₁.inputPos.isLt; omega
      rw [inputSymbolInner (cfg := d₁) (d₁.inputPos.val - 1) (by dsimp [d₁]; omega)
            (by dsimp [d₁]; omega),
        inputSymbolInner (cfg := c₁) (c₁.inputPos.val - 1) (by omega) hlt_w]
      congr 1
      dsimp only [w', d₁]
      have hlen_take : (w.take i).length = i := by simp [Nat.min_eq_left (hij.trans hj)]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1
      omega
  · have hv₁ := val_moveInputPos_eq
      (⟨c₁.inputPos.val - (j - i), hpos t ht₁ (by omega)⟩ : Fin (w'.length + 2)) d
    have hv₂ := val_moveInputPos_eq c₁.inputPos d
    have hlt := c₁.inputPos.isLt
    change (moveInputPos (⟨c₁.inputPos.val - (j - i), hpos t ht₁ (by omega)⟩ : Fin (w'.length + 2))
      d).val = (moveInputPos c₁.inputPos d).val - (j - i)
    rcases signType_cast_cases d with hm | hm | hm <;>
      simp only [hm] at hv₁ hv₂ <;> omega

end Transport

/-! ### Crossing sequences and cut-and-paste -/

section Crossings

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State} {w : List Symbol}

/-- Step `t` crosses boundary `b` (between `inputPos = b` and `inputPos = b + 1`). -/
private def isCrossing (p : ntm.RunPath w) (b : ℕ) (t : Fin p.length) : Bool :=
  decide (((p t.castSucc).inputPos.val ≤ b ∧ b < (p t.succ).inputPos.val) ∨
    (b < (p t.castSucc).inputPos.val ∧ (p t.succ).inputPos.val ≤ b))

/-- Sorted list of step indices at which `p` crosses boundary `b`. -/
private def crossingTimes (p : ntm.RunPath w) (b : ℕ) : List (Fin p.length) :=
  (List.finRange p.length).filter (isCrossing p b)

/-- Post-crossing storages at boundary `b` along `p`. -/
private def crossingSeq (p : ntm.RunPath w) (b : ℕ) : List (Storage Symbol State k) :=
  (crossingTimes p b).map fun t => (p t.succ).storage

private lemma isCrossing_eq_true_iff (p : ntm.RunPath w) (b : ℕ) (t : Fin p.length) :
    isCrossing p b t = true ↔
      ((p t.castSucc).inputPos.val ≤ b ∧ b < (p t.succ).inputPos.val) ∨
      (b < (p t.castSucc).inputPos.val ∧ (p t.succ).inputPos.val ≤ b) := by
  simp [isCrossing]

private lemma crossingTimes_pairwise (p : ntm.RunPath w) (b : ℕ) :
    (crossingTimes p b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange p.length).filter _

private lemma mem_crossingTimes_iff (p : ntm.RunPath w) (b : ℕ) (t : Fin p.length) :
    t ∈ crossingTimes p b ↔ isCrossing p b t = true := by
  simp [crossingTimes]

/-- Between two step indices with no crossing of `b`, the head stays on the same side of `b`. -/
private lemma side_const_of_no_crossing (p : ntm.RunPath w) (b : ℕ)
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ p.length)
    (hno : ∀ t : Fin p.length, u ≤ t.val → t.val < v → isCrossing p b t = false) :
    (p ⟨u, by omega⟩).inputPos.val ≤ b ↔ (p ⟨v, by omega⟩).inputPos.val ≤ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep := hno ⟨u + d, by omega⟩ (by simp) (by simp)
    have hnot : ¬ (((p ⟨u + d, by omega⟩).inputPos.val ≤ b ∧
        b < (p ⟨u + d + 1, by omega⟩).inputPos.val) ∨
        (b < (p ⟨u + d, by omega⟩).inputPos.val ∧
        (p ⟨u + d + 1, by omega⟩).inputPos.val ≤ b)) := by
      intro hc
      have := (isCrossing_eq_true_iff p b ⟨u + d, by omega⟩).mpr hc
      rw [hstep] at this
      cases this
    have heq : (⟨u + d + 1, by omega⟩ : Fin (p.length + 1)) = ⟨u + (d + 1), by omega⟩ :=
      Fin.ext (Nat.add_assoc u d 1)
    rw [heq] at hnot
    rw [ih (Nat.le_add_right u d) (by omega) (fun t ht₁ ht₂ => hno t ht₁ (by omega))]
    omega

/-- There is no crossing of `b` strictly between consecutive entries of `crossingTimes p b`. -/
private lemma no_crossing_between (p : ntm.RunPath w) (b : ℕ) (r : ℕ)
    (hr : r ≤ (crossingTimes p b).length) (t : Fin p.length)
    (hlo : ∀ h0 : 0 < r, ((crossingTimes p b)[r - 1]'(by omega)).val < t.val)
    (hhi : ∀ hlt : r < (crossingTimes p b).length, t.val < ((crossingTimes p b)[r]'hlt).val) :
    isCrossing p b t = false := by
  by_contra hne
  have hmem : t ∈ crossingTimes p b :=
    (mem_crossingTimes_iff p b t).mpr (by cases hc : isCrossing p b t <;> simp_all)
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hpw := List.pairwise_iff_getElem.mp (crossingTimes_pairwise p b)
  by_cases hlt : idx < r
  · have h0 : 0 < r := by omega
    have hle : idx ≤ r - 1 := by omega
    have := hlo h0
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · omega
    · have hlt_pw := hpw idx (r - 1) hidx_lt (by omega) hlt'
      have : ((crossingTimes p b)[idx]'hidx_lt).val <
          ((crossingTimes p b)[r - 1]'(by omega)).val := hlt_pw
      omega
  · have hge : r ≤ idx := by omega
    have hr_lt : r < (crossingTimes p b).length := by omega
    have := hhi hr_lt
    rcases eq_or_lt_of_le hge with rfl | hlt'
    · omega
    · have := hpw r idx hr_lt hidx_lt hlt'
      have : ((crossingTimes p b)[r]'hr_lt).val < ((crossingTimes p b)[idx]'hidx_lt).val := this
      omega

/-- Parity characterization of the sides of `b` between crossings along a computation path
starting on the left (`1 ≤ b`). -/
private lemma crossing_side_parity (p : ntm.ComputationPath w) {b : ℕ} (hb : 1 ≤ b) :
    ∀ r (hr : r ≤ (crossingTimes p.toRunPath b).length),
      (∀ u : ℕ,
        (if h0 : 0 < r then ((crossingTimes p.toRunPath b)[r - 1]'(by omega)).val + 1 else 0) ≤ u →
        (∀ hlt : r < (crossingTimes p.toRunPath b).length,
          u ≤ ((crossingTimes p.toRunPath b)[r]'hlt).val) →
        ∀ hu : u ≤ p.length,
        ((p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ r % 2 = 0)) ∧
      (∀ hlt : r < (crossingTimes p.toRunPath b).length,
        let t := (crossingTimes p.toRunPath b)[r]'hlt
        if r % 2 = 0 then
          (p.toRunPath t.castSucc).inputPos.val = b ∧ (p.toRunPath t.succ).inputPos.val = b + 1
        else
          (p.toRunPath t.castSucc).inputPos.val = b + 1 ∧
            (p.toRunPath t.succ).inputPos.val = b) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have h0_side : (p.toRunPath 0).inputPos.val ≤ b := by
      have hh : p.toRunPath 0 = ntm.initCfg w := p.head_eq
      rw [hh]
      simpa [initCfg, Cfg.init] using hb
    have hside : ∀ u : ℕ, 0 ≤ u →
        (∀ hlt : 0 < (crossingTimes p.toRunPath b).length,
          u ≤ ((crossingTimes p.toRunPath b)[0]'hlt).val) →
        ∀ hu : u ≤ p.length, ((p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ 0 % 2 = 0) := by
      intro u _ hhi hu
      have hc := side_const_of_no_crossing p.toRunPath b (Nat.zero_le u) hu fun t _ ht =>
        no_crossing_between p.toRunPath b 0 hr t (fun h => by omega) (fun hlt => by
          have := hhi hlt; omega)
      simpa [h0_side] using hc.symm
    refine ⟨hside, fun hlt => ?_⟩
    set t := (crossingTimes p.toRunPath b)[0]'hlt
    have hle_b : (p.toRunPath t.castSucc).inputPos.val ≤ b :=
      (hside t.val (Nat.zero_le _) (fun _ => le_rfl) (by omega)).mpr rfl
    have hcr : isCrossing p.toRunPath b t = true :=
      (mem_crossingTimes_iff p.toRunPath b t).mp (List.getElem_mem hlt)
    have hcr' := (isCrossing_eq_true_iff p.toRunPath b t).mp hcr
    have hstep := inputPos_step_abs_sub_le (p.toRunPath.step t)
    simp only [Nat.zero_mod, ↓reduceIte]
    rcases hcr' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ r ih =>
    intro hr
    obtain ⟨_, hprev⟩ := ih (by omega)
    have hr_lt : r < (crossingTimes p.toRunPath b).length := by omega
    have hprev_r := hprev hr_lt
    set tprev := (crossingTimes p.toRunPath b)[r]'hr_lt
    have hstart_side :
        (p.toRunPath ⟨tprev.val + 1, by omega⟩).inputPos.val ≤ b ↔ (r + 1) % 2 = 0 := by
      split_ifs at hprev_r with hpar
      · have h1 : (p.toRunPath tprev.succ).inputPos.val = b + 1 := hprev_r.2
        change (p.toRunPath tprev.succ).inputPos.val ≤ b ↔ _
        omega
      · have h1 : (p.toRunPath tprev.succ).inputPos.val = b := hprev_r.2
        change (p.toRunPath tprev.succ).inputPos.val ≤ b ↔ _
        omega
    have hside : ∀ u : ℕ, tprev.val + 1 ≤ u →
        (∀ hlt : r + 1 < (crossingTimes p.toRunPath b).length,
          u ≤ ((crossingTimes p.toRunPath b)[r + 1]'hlt).val) →
        ∀ hu : u ≤ p.length, ((p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ (r + 1) % 2 = 0) := by
      intro u hlo hhi hu
      have hc := side_const_of_no_crossing p.toRunPath b hlo hu fun t ht₁ ht₂ =>
        no_crossing_between p.toRunPath b (r + 1) hr t (fun _ => by change tprev.val < t.val; omega)
          (fun hlt => by have := hhi hlt; omega)
      rw [← hc]
      exact hstart_side
    refine ⟨by simpa using hside, fun hlt => ?_⟩
    set t := (crossingTimes p.toRunPath b)[r + 1]'hlt
    have hpw : tprev.val < t.val :=
      List.pairwise_iff_getElem.mp (crossingTimes_pairwise p.toRunPath b)
        r (r + 1) hr_lt hlt (by omega)
    have hle_side := hside t.val (by omega) (fun _ => le_rfl) (by omega)
    have hcr : isCrossing p.toRunPath b t = true :=
      (mem_crossingTimes_iff p.toRunPath b t).mp (List.getElem_mem hlt)
    have hcr' := (isCrossing_eq_true_iff p.toRunPath b t).mp hcr
    have hstep := inputPos_step_abs_sub_le (p.toRunPath.step t)
    split_ifs with hpar
    · have hle_b : (p.toRunPath t.castSucc).inputPos.val ≤ b := hle_side.mpr hpar
      rcases hcr' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hgt_b : ¬ (p.toRunPath t.castSucc).inputPos.val ≤ b := fun h => hpar (hle_side.mp h)
      rcases hcr' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Every index `u` falls into one of the `m + 1` inter-crossing intervals. -/
private lemma exists_interval_of_le (p : ntm.RunPath w) (b : ℕ) (u : ℕ) :
    ∃ r, ∃ hr : r ≤ (crossingTimes p b).length,
      (if h0 : 0 < r then ((crossingTimes p b)[r - 1]'(by omega)).val + 1 else 0) ≤ u ∧
      (∀ hlt : r < (crossingTimes p b).length, u ≤ ((crossingTimes p b)[r]'hlt).val) := by
  classical
  set τ := crossingTimes p b
  have hex : ∃ r, r ≤ τ.length ∧ ∀ hlt : r < τ.length, u ≤ (τ[r]'hlt).val :=
    ⟨τ.length, le_rfl, fun hlt => absurd hlt (lt_irrefl _)⟩
  let r := Nat.find hex
  obtain ⟨hr_le, hr_hi⟩ := Nat.find_spec hex
  refine ⟨r, hr_le, ?_, hr_hi⟩
  change (if h0 : 0 < r then (τ[r - 1]'(by omega)).val + 1 else 0) ≤ u
  split_ifs with h0
  · by_contra hlt
    have hprev : u ≤ (τ[r - 1]'(by omega)).val := by omega
    exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, fun _ => hprev⟩
  · exact Nat.zero_le u

/-- **Cut-and-paste for `MultiTapeNTM` computation paths.**
If boundaries `1 ≤ i < j ≤ w.length` have the exact same crossing sequence along `p`, then
deleting `w[i..j)` produces a valid computation path `q` on `w.take i ++ w.drop j` that visits the
storage of every configuration of `p` strictly to the left of `i` (`inputPos ≤ i`) or strictly to
the right of `j` (`j + 1 ≤ inputPos`). -/
private lemma cut_and_paste (p : ntm.ComputationPath w) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ w.length)
    (hcs : crossingSeq p.toRunPath i = crossingSeq p.toRunPath j) :
    ∃ q : ntm.ComputationPath (w.take i ++ w.drop j),
      ∀ u : Fin (p.length + 1),
        (p.toRunPath u).inputPos.val ≤ i ∨ j + 1 ≤ (p.toRunPath u).inputPos.val →
        ∃ v : Fin (q.length + 1), (q.toRunPath v).storage = (p.toRunPath u).storage := by
  set w' := w.take i ++ w.drop j
  let τi := crossingTimes p.toRunPath i
  let τj := crossingTimes p.toRunPath j
  have hlen_eq : τi.length = τj.length := by
    simpa [crossingSeq, τi, τj] using congrArg List.length hcs
  set m := τi.length
  have hst_eq : ∀ r (hr : r < m),
      (p.toRunPath (τi[r]'hr).succ).storage =
      (p.toRunPath (τj[r]'(hlen_eq ▸ hr)).succ).storage := fun r hr => by
    have h := congrArg (fun l => l[r]?) hcs
    change (τi.map fun t => (p.toRunPath t.succ).storage)[r]? =
      (τj.map fun t => (p.toRunPath t.succ).storage)[r]? at h
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hr,
      List.getElem?_eq_getElem (hlen_eq ▸ hr), Option.map_some, Option.some.injEq] using h
  let startIdx (τ : List (Fin p.length)) (r : ℕ) (hr : r ≤ τ.length) : ℕ :=
    if h0 : 0 < r then (τ[r - 1]'(by omega)).val + 1 else 0
  let endIdx (τ : List (Fin p.length)) (r : ℕ) : ℕ :=
    if h : r < τ.length then (τ[r]'h).val + 1 else p.length
  have hpar_i := crossing_side_parity p hi
  have hpar_j := crossing_side_parity p (by omega : 1 ≤ j)
  have hm_i : m = (crossingTimes p.toRunPath i).length := rfl
  have hm_j : m = (crossingTimes p.toRunPath j).length := hlen_eq
  have hpw_i : τi.Pairwise (· < ·) := crossingTimes_pairwise p.toRunPath i
  have hpw_j : τj.Pairwise (· < ·) := crossingTimes_pairwise p.toRunPath j
  have hend_le : ∀ τ r, endIdx τ r ≤ p.length := fun τ r => by
    dsimp only [endIdx]
    split_ifs with h
    · exact (τ[r]'h).isLt
    · exact le_rfl
  have hseg_le : ∀ (τ : List (Fin p.length)), τ.Pairwise (· < ·) →
      ∀ r (hr : r ≤ τ.length), startIdx τ r hr ≤ endIdx τ r := fun τ hpw r hr => by
    dsimp only [startIdx, endIdx]
    split_ifs with h0 hlt
    · exact Nat.le_succ_of_le (List.pairwise_iff_getElem.mp hpw (r - 1) r (by omega) hlt (by omega))
    · exact (τ[r - 1]'(by omega)).isLt
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hle_end : ∀ (τ : List (Fin p.length)) (s : ℕ) (u : Fin (p.length + 1)),
      (∀ hlt : s < τ.length, u.val ≤ (τ[s]'hlt).val) → u.val ≤ endIdx τ s := fun τ s u hhi => by
    dsimp only [endIdx]
    split_ifs with hlt
    · exact Nat.le_succ_of_le (hhi hlt)
    · exact Nat.le_of_lt_succ u.isLt
  -- Inductively build the spliced path through the first `r` segments (`0 ≤ r ≤ m + 1`).
  have hprefix : ∀ r (hr : r ≤ m + 1),
      ∃ q : ntm.ComputationPath w',
        (r ≤ m → q.last.inputPos.val = (if r = 0 then 1 else if r % 2 = 0 then i else i + 1)) ∧
        (∀ hrm : r ≤ m, q.last.storage =
          (if h0 : 0 < r then (p.toRunPath (τi[r - 1]'(by omega)).succ).storage
           else (ntm.initCfg w).storage)) ∧
        (∀ s (hs : s < r), s % 2 = 0 →
          ∀ u, startIdx τi s (by omega) ≤ u → ∀ hu₂ : u ≤ endIdx τi s,
            ∃ v : Fin (q.length + 1),
              (q.toRunPath v).storage =
                (p.toRunPath ⟨u, Nat.lt_succ_of_le (le_trans hu₂ (hend_le τi s))⟩).storage) ∧
        (∀ s (hs : s < r), s % 2 = 1 →
          ∀ u, startIdx τj s (by omega) ≤ u → ∀ hu₂ : u ≤ endIdx τj s,
            ∃ v : Fin (q.length + 1),
              (q.toRunPath v).storage =
                (p.toRunPath ⟨u, Nat.lt_succ_of_le (le_trans hu₂ (hend_le τj s))⟩).storage) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⟨RelSeries.singleton _ (ntm.initCfg w'), rfl⟩, fun _ => rfl, fun _ => rfl,
        fun _ hs => absurd hs (Nat.not_lt_zero _), fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      obtain ⟨q, hq_pos', hq_st', hvisL, hvisR⟩ := ih (by omega)
      have hr_le : r ≤ m := by omega
      have hq_pos := hq_pos' hr_le
      have hq_st := hq_st' hr_le
      by_cases hpar : r % 2 = 0
      · -- Even `r`: attach left excursion `L_{r/2}` on `w`.
        set a := startIdx τi r hr_le
        set b := endIdx τi r
        have hb : b ≤ p.length := hend_le τi r
        have hab : a ≤ b := hseg_le τi hpw_i r hr_le
        have hleft_seg : ∀ t, a ≤ t → ∀ ht : t < b,
            (p.toRunPath ⟨t, by omega⟩).inputPos.val ≤ i := fun t ht₁ ht₂ =>
          ((hpar_i r hr_le).1 t ht₁ (fun hlt => by
            have hb_def : b = ((crossingTimes p.toRunPath i)[r]'hlt).val + 1 := dite_eq_left hlt
            omega) (by omega)).mpr hpar
        have ha_pos : (p.toRunPath ⟨a, by omega⟩).inputPos.val = (if r = 0 then 1 else i) := by
          by_cases hr0 : r = 0
          · subst hr0
            simpa [a, startIdx, RelSeries.head, initCfg, Cfg.init] using
              congrArg (fun c : Cfg k Symbol State w => c.inputPos.val) p.head_eq
          · have hprev := (hpar_i (r - 1) (by omega)).2 (by omega)
            simp only [show (r - 1) % 2 ≠ 0 by omega, hr0, ↓reduceIte] at hprev ⊢
            rw [show (⟨a, by omega⟩ : Fin (p.length + 1)) = (τi[r - 1]'(by omega)).succ from
              Fin.ext (dite_eq_left (by omega : 0 < r))]
            exact hprev.2
        have ha_st : (p.toRunPath ⟨a, by omega⟩).storage = q.last.storage := by
          rw [hq_st]
          by_cases h0 : 0 < r
          · rw [dite_eq_left h0]
            exact congrArg (fun idx => (p.toRunPath idx).storage) (Fin.ext (dite_eq_left h0))
          · rw [dite_eq_right h0,
              show (⟨a, by omega⟩ : Fin (p.length + 1)) = 0 from Fin.ext (dite_eq_right h0)]
            exact congrArg Cfg.storage p.head_eq
        obtain ⟨q', hq'_pos, hq'_st, hq'_old, hq'_new⟩ :=
          extend_left_segment hi hij.le hj p.toRunPath q (hseg_le τi hpw_i r hr_le) (hend_le τi r)
            hleft_seg (by rw [ha_pos]; split_ifs <;> omega)
            (by rw [hq_pos, ha_pos]; split_ifs <;> omega) ha_st
        refine ⟨q', fun hr1 => ?_, fun hr1 => ?_, fun s hs hspar u hu₁ hu₂ => ?_,
          fun s hs hspar u hu₁ hu₂ => hq'_old _ (hvisR s (by omega) hspar u hu₁ hu₂)⟩
        · have hr_lt : r < m := by omega
          have hb_end := (hpar_i r hr_le).2 hr_lt
          simp only [hpar, ↓reduceIte] at hb_end
          rw [hq'_pos,
            show (⟨b, by omega⟩ : Fin (p.length + 1)) = (τi[r]'hr_lt).succ from
              Fin.ext (dite_eq_left hr_lt)]
          simpa only [Nat.succ_ne_zero, show (r + 1) % 2 ≠ 0 by omega, ↓reduceIte] using hb_end.2
        · have hr_lt : r < m := by omega
          rw [hq'_st]
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          exact congrArg (fun idx => (p.toRunPath idx).storage) (Fin.ext (dite_eq_left hr_lt))
        · by_cases hsr : s = r
          · subst hsr
            exact hq'_new u hu₁ hu₂
          · exact hq'_old _ (hvisL s (by omega) hspar u hu₁ hu₂)
      · -- Odd `r`: attach right excursion `R_{(r-1)/2}` on `w`.
        have hpos_r : 0 < r := by omega
        have hr_le_j : r ≤ τj.length := hlen_eq ▸ hr_le
        set a := startIdx τj r hr_le_j
        set b := endIdx τj r
        have hb : b ≤ p.length := hend_le τj r
        have hab : a ≤ b := hseg_le τj hpw_j r hr_le_j
        have hright_seg : ∀ t, a ≤ t → ∀ ht : t < b,
            j + 1 ≤ (p.toRunPath ⟨t, by omega⟩).inputPos.val := fun t ht₁ ht₂ => by
          have hns := (hpar_j r hr_le_j).1 t ht₁ (fun hlt => by
            have hb_def : b = ((crossingTimes p.toRunPath j)[r]'hlt).val + 1 := dite_eq_left hlt
            omega) (by omega)
          have : ¬ (p.toRunPath ⟨t, by omega⟩).inputPos.val ≤ j := fun h => hpar (hns.mp h)
          omega
        have hfin_a : (⟨a, by omega⟩ : Fin (p.length + 1)) = (τj[r - 1]'(by omega)).succ :=
          Fin.ext (dite_eq_left hpos_r)
        have ha_pos : (p.toRunPath ⟨a, by omega⟩).inputPos.val = j + 1 := by
          rw [hfin_a]
          have hprev := (hpar_j (r - 1) (by omega)).2 (by omega)
          simp only [show (r - 1) % 2 = 0 by omega, ↓reduceIte] at hprev
          exact hprev.2
        have ha_st : (p.toRunPath ⟨a, by omega⟩).storage = q.last.storage := by
          rw [hfin_a, hq_st, dite_eq_left hpos_r]
          exact (hst_eq (r - 1) (by omega)).symm
        obtain ⟨q', hq'_pos, hq'_st, hq'_old, hq'_new⟩ :=
          extend_right_segment hi hij.le hj p.toRunPath q (hseg_le τj hpw_j r hr_le_j)
            (hend_le τj r) hright_seg
            (by
              rw [hq_pos, ha_pos]
              simp only [show r ≠ 0 by omega, hpar, ↓reduceIte]
              omega) ha_st
        refine ⟨q', fun hr1 => ?_, fun hr1 => ?_,
          fun s hs hspar u hu₁ hu₂ => hq'_old _ (hvisL s (by omega) hspar u hu₁ hu₂),
          fun s hs hspar u hu₁ hu₂ => ?_⟩
        · have hr_lt_j : r < τj.length := by omega
          have hb_end := (hpar_j r hr_le_j).2 hr_lt_j
          simp only [hpar, ↓reduceIte] at hb_end
          rw [hq'_pos,
            show (⟨b, by omega⟩ : Fin (p.length + 1)) = (τj[r]'hr_lt_j).succ from
              Fin.ext (dite_eq_left hr_lt_j), hb_end.2]
          simp only [Nat.succ_ne_zero, show (r + 1) % 2 = 0 by omega, ↓reduceIte]
          omega
        · have hr_lt : r < m := by omega
          have hr_lt_j : r < τj.length := hlen_eq ▸ hr_lt
          rw [hq'_st,
            show (⟨b, by omega⟩ : Fin (p.length + 1)) = (τj[r]'hr_lt_j).succ from
              Fin.ext (dite_eq_left hr_lt_j)]
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          exact (hst_eq r hr_lt).symm
        · by_cases hsr : s = r
          · subst hsr
            exact hq'_new u hu₁ hu₂
          · exact hq'_old _ (hvisR s (by omega) hspar u hu₁ hu₂)
  obtain ⟨q, -, -, hvisL, hvisR⟩ := hprefix (m + 1) le_rfl
  refine ⟨q, fun u hu => ?_⟩
  rcases hu with hu_left | hu_right
  · obtain ⟨s, hs_le, hs_lo, hs_hi⟩ := exists_interval_of_le p.toRunPath i u.val
    have hspar : s % 2 = 0 :=
      ((hpar_i s hs_le).1 u.val hs_lo hs_hi (Nat.le_of_lt_succ u.isLt)).mp hu_left
    exact hvisL s (Nat.lt_succ_of_le hs_le) hspar u.val hs_lo (hle_end τi s u hs_hi)
  · obtain ⟨s, hs_le, hs_lo, hs_hi⟩ := exists_interval_of_le p.toRunPath j u.val
    have hspar : s % 2 = 1 := by
      have h := (hpar_j s hs_le).1 u.val hs_lo hs_hi (Nat.le_of_lt_succ u.isLt)
      have hu_eq : (⟨u.val, by omega⟩ : Fin (p.length + 1)) = u := Fin.ext rfl
      rw [hu_eq] at h
      have : ¬ (p.toRunPath u).inputPos.val ≤ j := by omega
      omega
    exact hvisR s (Nat.lt_succ_of_le (hlen_eq ▸ hs_le)) hspar u.val hs_lo (hle_end τj s u hs_hi)

end Crossings

/-! ### Quantitative length bound on minimal space-exceeding words -/

section LengthBound

/-- Double-exponential upper bound on the length of a shortest word exceeding space `S`:
`w.length ≤ (2 k + 1) * (M + 1) ^ (2 * (2 k + 1) * M)` where
`M = storageBound Symbol State k (s w.length)`. -/
private lemma minimal_word_length_le {k : ℕ} {Symbol State : Type*}
    [Fintype Symbol] [Fintype State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    {S : ℕ} {w : List Symbol} (p : ntm.ComputationPath w) (hp_gt : S < p.space)
    (hw_min : ∀ w' : List Symbol, w'.length < w.length →
      ∀ q : ntm.ComputationPath w', q.space ≤ S)
    (hp_min : ∀ q : ntm.ComputationPath w, S < q.space → p.length ≤ q.length) :
    w.length ≤ (2 * k + 1) *
      (storageBound Symbol State k (s w.length) + 1) ^
        (2 * (2 * k + 1) * storageBound Symbol State k (s w.length)) := by
  classical
  set M := storageBound Symbol State k (s w.length)
  set B_p := BoundedStorage Symbol State p.spaceUsedByTape
  have hcard_B : Fintype.card B_p ≤ M := card_boundedStorage_le (hSpace w p)
  have hfits_all : ∀ u : Fin (p.length + 1), (p.toRunPath u).storage.FitsIn p.spaceUsedByTape := by
    intro u
    let pref : ntm.ComputationPath w :=
      ⟨p.toRunPath.take u, by rw [RelSeries.head_take]; exact p.head_eq⟩
    have hlast : pref.last = p.toRunPath u := RelSeries.last_take _ _
    have hmono : ∀ r, pref.spaceUsedByTape r ≤ p.spaceUsedByTape r := fun r =>
      Finset.card_le_card (RunPath.visitedByTapeHead_take_subset p.toRunPath u r)
    exact hlast ▸ Storage.FitsIn_mono hmono pref.storage_fitsIn
  -- Choose `≤ 2 k` witness steps realizing the min and max visited cell on each work tape.
  have hne_vis : ∀ r : Fin k, (RunPath.visitedByTapeHead p.toRunPath r).Nonempty := fun r =>
    ⟨(p.toRunPath 0).workTapePos r, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let tMin (r : Fin k) : Fin (p.length + 1) :=
    (Finset.mem_image.mp (Finset.min'_mem _ (hne_vis r))).choose
  let tMax (r : Fin k) : Fin (p.length + 1) :=
    (Finset.mem_image.mp (Finset.max'_mem _ (hne_vis r))).choose
  have htMin : ∀ r : Fin k, (p.toRunPath (tMin r)).workTapePos r =
      (RunPath.visitedByTapeHead p.toRunPath r).min' (hne_vis r) := fun r =>
    (Finset.mem_image.mp (Finset.min'_mem _ (hne_vis r))).choose_spec.2
  have htMax : ∀ r : Fin k, (p.toRunPath (tMax r)).workTapePos r =
      (RunPath.visitedByTapeHead p.toRunPath r).max' (hne_vis r) := fun r =>
    (Finset.mem_image.mp (Finset.max'_mem _ (hne_vis r))).choose_spec.2
  let W : Finset (Fin (p.length + 1)) := Finset.univ.image tMin ∪ Finset.univ.image tMax
  have hW_card : W.card ≤ 2 * k := by
    calc W.card ≤ (Finset.univ.image tMin).card + (Finset.univ.image tMax).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * k := by simp [two_mul]
  have hW_space : ∀ {w' : List Symbol} (q : ntm.RunPath w'),
      (∀ τ ∈ W, ∃ u : Fin (q.length + 1), (q u).storage = (p.toRunPath τ).storage) →
      p.space ≤ q.space := by
    intro w' q hmem_ext
    refine space_le_of_visits_extremes p.toRunPath q fun r => ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := hmem_ext (tMin r)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      rw [← htMin r]
      exact congrFun (congrArg Storage.workTapePos hu) r
    · obtain ⟨u, hu⟩ := hmem_ext (tMax r)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      rw [← htMax r]
      exact congrFun (congrArg Storage.workTapePos hu) r
  -- Bound the length of every crossing sequence using minimality of `p.length`.
  set Lmax := 2 * (2 * k + 1) * M
  have hcross_len : ∀ b : ℕ, (crossingTimes p.toRunPath b).length ≤ Lmax := by
    intro b
    let tag (t : Fin p.length) : Bool × Fin (2 * k + 1) × B_p :=
      (decide ((p.toRunPath t.succ).inputPos.val = b),
        ⟨(W.filter (· < t.succ)).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hW_card)⟩,
        (p.toRunPath t.succ).storage.toBounded p.spaceUsedByTape)
    have hinj : ∀ t₁ ∈ crossingTimes p.toRunPath b, ∀ t₂ ∈ crossingTimes p.toRunPath b,
        tag t₁ = tag t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ htag
      by_contra hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ ht₂ t₁ ht₁ htag.symm (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have h1 := congrArg Prod.fst htag
      have h2 := congrArg (fun x => x.2.1.val) htag
      have h3 := congrArg (fun x => x.2.2) htag
      -- Equal storages
      have hst : (p.toRunPath t₁.succ).storage = (p.toRunPath t₂.succ).storage :=
        Storage.toBounded_injOn p.spaceUsedByTape (hfits_all t₁.succ) (hfits_all t₂.succ) h3
      -- Equal input positions (both are in `{b, b + 1}`)
      have hpos_mem : ∀ t ∈ crossingTimes p.toRunPath b,
          (p.toRunPath t.succ).inputPos.val = b ∨ (p.toRunPath t.succ).inputPos.val = b + 1 := by
        intro t ht
        have hc := (isCrossing_eq_true_iff p.toRunPath b t).mp ((mem_crossingTimes_iff _ _ _).mp ht)
        have hstep := inputPos_step_abs_sub_le (p.toRunPath.step t)
        rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hpos : (p.toRunPath t₁.succ).inputPos = (p.toRunPath t₂.succ).inputPos := by
        apply Fin.ext
        rcases hpos_mem t₁ ht₁ with ha | ha <;> rcases hpos_mem t₂ ht₂ with hb | hb <;>
          simp_all [tag]
      have hcore : (p.toRunPath t₁.succ).core = (p.toRunPath t₂.succ).core :=
        Prod.ext hpos hst
      -- No witness in `(t₁.succ, t₂.succ)` since the two `W.filter` sets have equal cardinality.
      have hsub_f : W.filter (· < t₁.succ) ⊆ W.filter (· < t₂.succ) := fun x hx => by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 (Fin.succ_lt_succ_iff.mpr hlt)⟩
      have heq_f : W.filter (· < t₁.succ) = W.filter (· < t₂.succ) :=
        Finset.eq_of_subset_of_card_le hsub_f (le_of_eq h2.symm)
      obtain ⟨q, hq_len, hq_vis⟩ := excise_loop p (Fin.succ_lt_succ_iff.mpr hlt) hcore
      have hq_sp : p.space ≤ q.space := hW_space q.toRunPath fun τ hτ => by
        refine hq_vis τ ?_
        by_cases hτ_lt : τ < t₂.succ
        · have hmem₂ : τ ∈ W.filter (· < t₂.succ) := Finset.mem_filter.mpr ⟨hτ, hτ_lt⟩
          rw [← heq_f] at hmem₂
          exact Or.inl (le_of_lt (Finset.mem_filter.mp hmem₂).2)
        · exact Or.inr (le_of_not_gt hτ_lt)
      exact absurd (hp_min q (lt_of_lt_of_le hp_gt hq_sp)) (not_le_of_gt hq_len)
    have hnodup : (crossingTimes p.toRunPath b).Nodup :=
      (List.nodup_finRange p.length).filter _
    have hle_card :
        (crossingTimes p.toRunPath b).length ≤ Fintype.card (Bool × Fin (2 * k + 1) × B_p) := by
      have h1 : (crossingTimes p.toRunPath b).toFinset.card =
          (crossingTimes p.toRunPath b).length :=
        List.toFinset_card_of_nodup hnodup
      rw [← h1]
      calc (crossingTimes p.toRunPath b).toFinset.card
          = ((crossingTimes p.toRunPath b).toFinset.image tag).card :=
            (Finset.card_image_of_injOn fun a ha b' hb' h =>
              hinj a (List.mem_toFinset.mp ha) b' (List.mem_toFinset.mp hb') h).symm
        _ ≤ Fintype.card (Bool × Fin (2 * k + 1) × B_p) := Finset.card_le_univ _
    calc (crossingTimes p.toRunPath b).length
        ≤ Fintype.card (Bool × Fin (2 * k + 1) × B_p) := hle_card
      _ = 2 * ((2 * k + 1) * Fintype.card B_p) := by
          simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      _ ≤ 2 * ((2 * k + 1) * M) := by gcongr
      _ = Lmax := by ring
  -- Pigeonhole over boundaries `1, ..., w.length`.
  by_contra hgt
  push Not at hgt
  let F : Finset ℕ := W.image fun τ => (p.toRunPath τ).inputPos.val
  have hF_card : F.card ≤ 2 * k := Finset.card_image_le.trans hW_card
  let bSeq (b : ℕ) : List B_p :=
    (crossingTimes p.toRunPath b).map fun t =>
      (p.toRunPath t.succ).storage.toBounded p.spaceUsedByTape
  let key (idx : Fin w.length) : Fin (2 * k + 1) × (Fin Lmax → Option B_p) :=
    (⟨(F.filter (· ≤ idx.val + 1)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hF_card)⟩,
      fun pos => (bSeq (idx.val + 1))[pos.val]?)
  have hcard_lt : Fintype.card (Fin (2 * k + 1) × (Fin Lmax → Option B_p)) <
      Fintype.card (Fin w.length) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_option]
    calc (2 * k + 1) * (Fintype.card B_p + 1) ^ Lmax
        ≤ (2 * k + 1) * (M + 1) ^ Lmax := by gcongr
      _ < w.length := hgt
  obtain ⟨idx₁, idx₂, hne, hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard_lt
  wlog hlt : idx₁ < idx₂ generalizing idx₁ idx₂
  · exact this idx₂ idx₁ hne.symm hkey.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  set i := idx₁.val + 1
  set j := idx₂.val + 1
  have hi : 1 ≤ i := by omega
  have hij : i < j := by omega
  have hj : j ≤ w.length := by omega
  -- Equal `key.2` implies equal `bSeq`, hence equal `crossingSeq`.
  have hbSeq_eq : bSeq i = bSeq j := by
    apply List.ext_getElem?
    intro pos
    by_cases hpos : pos < Lmax
    · exact congrFun (congrArg Prod.snd hkey) ⟨pos, hpos⟩
    · have hlen_i : (bSeq i).length ≤ Lmax := by simpa [bSeq] using hcross_len i
      have hlen_j : (bSeq j).length ≤ Lmax := by simpa [bSeq] using hcross_len j
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hcs_eq : crossingSeq p.toRunPath i = crossingSeq p.toRunPath j := by
    have hlen_eq : (crossingTimes p.toRunPath i).length = (crossingTimes p.toRunPath j).length := by
      simpa [bSeq] using congrArg List.length hbSeq_eq
    apply List.ext_getElem (by simp [crossingSeq, hlen_eq])
    intro r hr₁ hr₂
    have hr_i : r < (crossingTimes p.toRunPath i).length := by simpa [crossingSeq] using hr₁
    have hr_j : r < (crossingTimes p.toRunPath j).length := hlen_eq ▸ hr_i
    have hb_r := congrArg (fun l => l[r]?) hbSeq_eq
    simp only [bSeq, List.getElem?_map, List.getElem?_eq_getElem hr_i,
      List.getElem?_eq_getElem hr_j, Option.map_some, Option.some.injEq] at hb_r
    simp only [crossingSeq, List.getElem_map]
    exact Storage.toBounded_injOn p.spaceUsedByTape
      (hfits_all ((crossingTimes p.toRunPath i)[r]'hr_i).succ)
      (hfits_all ((crossingTimes p.toRunPath j)[r]'hr_j).succ) hb_r
  -- Equal `key.1` implies no witness position lies in `(i, j]`.
  have hF_sub : F.filter (· ≤ i) ⊆ F.filter (· ≤ j) := fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hij.le⟩
  have hF_eq : F.filter (· ≤ i) = F.filter (· ≤ j) :=
    Finset.eq_of_subset_of_card_le hF_sub (le_of_eq (congrArg (fun x => x.1.val) hkey).symm)
  -- Cut-and-paste produces a shorter word still exceeding space `S`.
  obtain ⟨q, hq_vis⟩ := cut_and_paste p hi hij hj hcs_eq
  have hq_sp : p.space ≤ q.space := hW_space q.toRunPath fun τ hτ => by
    refine hq_vis τ ?_
    have hmemF : (p.toRunPath τ).inputPos.val ∈ F := Finset.mem_image_of_mem _ hτ
    by_cases hle_j : (p.toRunPath τ).inputPos.val ≤ j
    · have hmem₂ : (p.toRunPath τ).inputPos.val ∈ F.filter (· ≤ j) :=
        Finset.mem_filter.mpr ⟨hmemF, hle_j⟩
      rw [← hF_eq] at hmem₂
      exact Or.inl (Finset.mem_filter.mp hmem₂).2
    · exact Or.inr (by omega)
  have hlen_lt : (w.take i ++ w.drop j).length < w.length := by
    simp [Nat.min_eq_left (hij.le.trans hj)]; omega
  exact absurd (hw_min (w.take i ++ w.drop j) hlen_lt q) (not_le_of_gt (lt_of_lt_of_le hp_gt hq_sp))

/-- Elementary double-exponential upper bound on `(2 k + 1) * (M + 1) ^ (2 * (2 k + 1) * M)`. -/
private lemma exists_double_exp_bound (Symbol State : Type*) [Fintype Symbol] [Fintype State]
    (k : ℕ) :
    ∃ C A : ℕ, 1 ≤ C ∧ ∀ s : ℕ,
      (2 * k + 1) *
        (storageBound Symbol State k s + 1) ^
          (2 * (2 * k + 1) * storageBound Symbol State k s) ≤
        2 ^ (2 ^ (C * s + A)) := by
  set K := 2 * k + 1
  set B₀ := storageBoundBase Symbol State k
  set E := storageBoundExp Symbol k
  set P := max 1 (K * (B₀ + 1))
  set E₁ := max 1 E
  refine ⟨2 * E₁, P + 2 * P * P + 2, by omega, fun s => ?_⟩
  have hK_le : K ≤ P := le_trans (Nat.le_mul_of_pos_right K (Nat.succ_pos B₀)) (le_max_right _ _)
  have hB_le : B₀ + 1 ≤ P :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < K)) (le_max_right _ _)
  have hE_le : E ≤ E₁ := le_max_right _ _
  have hM : storageBound Symbol State k s ≤ B₀ * 2 ^ (E * s) := storageBound_le_base_mul_pow s
  have hM_le : storageBound Symbol State k s ≤ P * 2 ^ (E₁ * s) :=
    hM.trans (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s hE_le)))
  have hM1_le : storageBound Symbol State k s + 1 ≤ 2 ^ (E₁ * s + P) := by
    calc storageBound Symbol State k s + 1
        ≤ (B₀ + 1) * 2 ^ (E * s) := by
          have : 1 ≤ 2 ^ (E * s) := Nat.one_le_two_pow
          nlinarith
      _ ≤ P * 2 ^ (E₁ * s) :=
          Nat.mul_le_mul hB_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s hE_le))
      _ ≤ 2 ^ P * 2 ^ (E₁ * s) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (E₁ * s + P) := by rw [← pow_add, Nat.add_comm]
  have hpow_le : K * (storageBound Symbol State k s + 1) ^ (2 * K * storageBound Symbol State k s) ≤
      2 ^ (P + (E₁ * s + P) * (2 * K * storageBound Symbol State k s)) := by
    calc K * (storageBound Symbol State k s + 1) ^ (2 * K * storageBound Symbol State k s)
        ≤ 2 ^ P * (2 ^ (E₁ * s + P)) ^ (2 * K * storageBound Symbol State k s) := by
          gcongr
          exact hK_le.trans Nat.lt_two_pow_self.le
      _ = 2 ^ (P + (E₁ * s + P) * (2 * K * storageBound Symbol State k s)) := by
          rw [← pow_mul, ← pow_add]
  refine hpow_le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h2KM : 2 * K * storageBound Symbol State k s ≤ 2 * P * P * 2 ^ (E₁ * s) :=
    (Nat.mul_le_mul (show 2 * K ≤ 2 * P by omega) hM_le).trans (le_of_eq (by ring))
  have h3 : P ≤ 2 ^ (2 * E₁ * s + (P + 2 * P * P + 1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : (E₁ * s + P) * (2 * K * storageBound Symbol State k s) ≤
      2 ^ (2 * E₁ * s + (P + 2 * P * P + 1)) :=
    calc (E₁ * s + P) * (2 * K * storageBound Symbol State k s)
        ≤ (E₁ * s + P) * (2 * P * P * 2 ^ (E₁ * s)) := Nat.mul_le_mul_left _ h2KM
      _ ≤ 2 ^ (E₁ * s + P) * (2 ^ (2 * P * P) * 2 ^ (E₁ * s)) :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * E₁ * s + (P + 2 * P * P)) := by
          rw [← pow_add, ← pow_add, show E₁ * s + P + (2 * P * P + E₁ * s) =
            2 * E₁ * s + (P + 2 * P * P) by ring]
      _ ≤ 2 ^ (2 * E₁ * s + (P + 2 * P * P + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  calc P + (E₁ * s + P) * (2 * K * storageBound Symbol State k s)
      ≤ 2 ^ (2 * E₁ * s + (P + 2 * P * P + 1)) + 2 ^ (2 * E₁ * s + (P + 2 * P * P + 1)) :=
        add_le_add h3 h4
    _ = 2 ^ (2 * E₁ * s + (P + 2 * P * P + 2)) := by
        rw [← two_mul, ← pow_succ']
        rfl

/-- Taking `Real.log` twice on `n ≤ 2 ^ (2 ^ m)` yields `Real.log (Real.log n) ≤ m` for `n ≥ 16`. -/
private lemma log_log_le_of_le_two_pow_two_pow {n m : ℕ} (hn : 16 ≤ n)
    (h : n ≤ 2 ^ (2 ^ m)) : Real.log (Real.log (n : ℝ)) ≤ (m : ℝ) := by
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by exact_mod_cast h
  have h2 : Real.log (n : ℝ) ≤ (2 : ℝ) ^ m := by
    calc Real.log (n : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 ^ m)) := Real.log_le_log hn_pos h1
      _ = ((2 ^ m : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ = (2 : ℝ) ^ m * Real.log 2 := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ m * 1 := by gcongr
      _ = (2 : ℝ) ^ m := mul_one _
  calc Real.log (Real.log (n : ℝ))
      ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hlogn_pos h2
    _ = (m : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (m : ℝ) * 1 := by gcongr
    _ = (m : ℝ) := mul_one _

/-- `Real.log (Real.log n)` tends to `+∞` along `Filter.atTop`. -/
private lemma tendsto_log_log_atTop :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Sub-`log log n` space collapses to constant space.**
If every computation path of a finite-state `MultiTapeNTM` on every input of length `n` visits at
most `s n` work-tape cells, where `s n = o(log log n)`, then there is a global constant `B` such
that every computation path on every input visits at most `B` work-tape cells. -/
theorem exists_const_runsInSpace_of_isLittleO_log_log {k : ℕ} {Symbol State : Type*}
    [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    (hs : (fun n : ℕ => (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    ∃ B : ℕ, ∀ w : List Symbol, ntm.RunsInSpace w B := by
  classical
  have : Fintype Symbol := Fintype.ofFinite Symbol
  have : Fintype State := Fintype.ofFinite State
  by_contra hUnbdd
  push Not at hUnbdd
  -- Extract explicit constants `C ≥ 1` and `A` for the double-exponential length bound.
  obtain ⟨C, A, hC_pos, hExp⟩ := exists_double_exp_bound Symbol State k
  -- Find `N₀ ≥ 16` beyond which `C * s n + A < Real.log (Real.log n)`.
  have hC_real : (0 : ℝ) < (4 * C : ℝ) := by positivity
  have hEv₁ := hs.bound (show (0 : ℝ) < 1 / (4 * C : ℝ) by positivity)
  have hEv₂ := tendsto_log_log_atTop.eventually_ge_atTop (max 1 (2 * (A : ℝ)))
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (hEv₁.and hEv₂))
  let N := max 16 N₀
  let S := (Finset.range N).sup s
  -- Unboundedness yields some word whose space exceeds `S`.
  have hexLen :
      ∃ m : ℕ, ∃ w : List Symbol, w.length = m ∧ ∃ p : ntm.ComputationPath w, S < p.space := by
    obtain ⟨w, hw⟩ := hUnbdd S
    unfold RunsInSpace at hw
    push Not at hw
    obtain ⟨p, hp⟩ := hw
    exact ⟨w.length, w, rfl, p, hp⟩
  let n := Nat.find hexLen
  obtain ⟨w, hw_len, p₀, hp₀_gt⟩ := Nat.find_spec hexLen
  have hn_ge : N ≤ n := by
    by_contra hlt
    have hle : s w.length ≤ S := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact absurd (hSpace w p₀) (not_le_of_gt (lt_of_le_of_lt hle hp₀_gt))
  have hw_min : ∀ w' : List Symbol, w'.length < w.length →
      ∀ q : ntm.ComputationPath w', q.space ≤ S := by
    intro w' hw' q
    by_contra hgt
    exact Nat.find_min hexLen (show w'.length < n by omega) ⟨w', rfl, q, lt_of_not_ge hgt⟩
  -- Pick a shortest computation path `p` on `w` with `S < p.space`.
  have hexPath : ∃ L : ℕ, ∃ p : ntm.ComputationPath w, p.length = L ∧ S < p.space :=
    ⟨p₀.length, p₀, rfl, hp₀_gt⟩
  obtain ⟨p, hp_len, hp_gt⟩ := Nat.find_spec hexPath
  have hp_min : ∀ q : ntm.ComputationPath w, S < q.space → p.length ≤ q.length := by
    intro q hq
    rw [hp_len]
    exact Nat.find_min' hexPath ⟨q, rfl, hq⟩
  -- Apply the quantitative bound and double-log inequality at `n = w.length ≥ N ≥ 16`.
  have hlen_le : n ≤ 2 ^ (2 ^ (C * s n + A)) := by
    have hw_len' : w.length = n := hw_len
    rw [← hw_len']
    exact (minimal_word_length_le hSpace p hp_gt hw_min hp_min).trans (hExp (s w.length))
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ ((C * s n + A : ℕ) : ℝ) :=
    log_log_le_of_le_two_pow_two_pow (le_trans (le_max_left 16 N₀) hn_ge) hlen_le
  have ⟨hbd, hll_ge⟩ := hN₀ n (le_trans (le_max_right 16 N₀) hn_ge)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hll_ge)
  have hA_le : 2 * (A : ℝ) ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hll_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hll_pos.le] at hbd
  have hCs_le : (C : ℝ) * (s n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / 4 := by
    have hC_ne : (C : ℝ) ≠ 0 := by positivity
    have := mul_le_mul_of_nonneg_left hbd (show (0 : ℝ) ≤ C by positivity)
    have hrhs : (C : ℝ) * (1 / (4 * (C : ℝ)) * Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (n : ℝ)) / 4 := by
      field_simp [hC_ne]
    linarith
  cast_linarith

/-- **Stearns–Hartmanis–Lewis / Hopcroft–Ullman `o(log log n)` space gap.**
Any language recognized by a finite-state `MultiTapeNTM` within work-tape space `o(log log n)`
(accepting by halting with output `[yes]`) is regular. -/
theorem isRegular_of_isLittleO_log_log {k : ℕ} {Symbol State : Type*}
    [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ} {yes : Symbol} {L : Language Symbol}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    (hs : (fun n : ℕ => (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))))
    (hAcc : ∀ w : List Symbol,
      w ∈ L ↔ ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes]) :
    L.IsRegular := by
  obtain ⟨B, hB⟩ := exists_const_runsInSpace_of_isLittleO_log_log hSpace hs
  exact isRegular_of_constSpace hB hAcc

end LengthBound

end MultiTapeNTM

/-- On raw bit words (`encBits`), any `o(log log n)` space bound for a computable function collapses
to a global constant space bound while preserving the machine, computed function, and time bound. -/
theorem MultiTapeTM.ComputableInTimeAndSpace.exists_const_space_of_isLittleO_log_log {β : Type*}
    {f : List Bool → β} {encOut : β ↪ List Bool} {t : List Bool → ℕ} {s : ℕ → ℕ}
    (hf : MultiTapeTM.ComputableInTimeAndSpace f MultiTapeTM.encBits encOut t
      (fun w => s w.length))
    (hs : (fun n : ℕ => (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    ∃ B : ℕ, MultiTapeTM.ComputableInTimeAndSpace f MultiTapeTM.encBits encOut t (fun _ => B) := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  obtain ⟨B, hB⟩ := MultiTapeNTM.exists_const_runsInSpace_of_isLittleO_log_log
    (ntm := tm.toMultiTapeNTM) (fun w => (htm w).2.2) hs
  exact ⟨B, k, State, hfin, tm, fun w => ⟨(htm w).1, (htm w).2.1, hB w⟩⟩

end Turing
