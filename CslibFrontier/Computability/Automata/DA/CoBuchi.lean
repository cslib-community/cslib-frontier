/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import Cslib.Computability.Automata.DA.Buchi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Deterministic co-Büchi automata and Miyano–Hayashi breakpoint determinization

Extends `Cslib.Automata.DA` with deterministic co-Büchi automata (`DA.CoBuchi`), exact
complementation duality with `DA.Buchi`, and the Miyano–Hayashi (1984) computable breakpoint
determinization of finite-state nondeterministic co-Büchi automata [MiyanoHayashi1984,
Staiger1997, Thomas1990]:

1. **`DA.CoBuchi` and duality with `DA.Buchi`:** `DA.CoBuchi` accepts iff the unique run eventually
   stays inside `safe`. `DA.Buchi.compl` and `DA.CoBuchi.compl` swap the two classes under
   complementation without changing the state space.
2. **Miyano–Hayashi breakpoint determinization (`NA.CoBuchi.toDACoBuchi`):** compiles any finite
   `NA.CoBuchi Q α` with decidable fields into a computable equivalent `DA.CoBuchi (Finset Q ×
   Finset Q) α` over any alphabet `α` (finite, infinite, or empty). Soundness uses finite-branching
   König extraction over the surviving safe-run sets `O_k`.

## Main definitions

* `Cslib.Automata.DA.CoBuchi`: deterministic co-Büchi automaton.
* `Cslib.Automata.DA.Buchi.compl`, `Cslib.Automata.DA.CoBuchi.compl`: exact complementation duality
  between `DA.Buchi` and `DA.CoBuchi`.
* `Cslib.Automata.DA.CoBuchi.toNACoBuchi`: embedding of `DA.CoBuchi` into `NA.CoBuchi`.
* `Cslib.Automata.NA.CoBuchi.toDACoBuchi`: computable Miyano–Hayashi breakpoint determinization.

## Main results

* `Cslib.Automata.DA.Buchi.compl_language_eq`, `Cslib.Automata.DA.CoBuchi.compl_language_eq`:
  exact complementation duality between `DA.Buchi` and `DA.CoBuchi`.
* `Cslib.Automata.DA.CoBuchi.toNACoBuchi_language_eq`: `language da.toNACoBuchi = language da`.
* `Cslib.Automata.NA.CoBuchi.toDACoBuchi_language_eq`: every finite nondeterministic co-Büchi
  automaton is determinizable to an equivalent `DA.CoBuchi` over an arbitrary alphabet
  [MiyanoHayashi1984, Staiger1997].

## References

* [S. Miyano and T. Hayashi, *Alternating Finite Automata on ω-Words*][MiyanoHayashi1984]
* [L. Staiger, *ω-Languages*][Staiger1997]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

namespace Cslib.Automata

open ωSequence ωLanguage ωAcceptor

/-! ### Part 1: Deterministic co-Büchi automata and duality with `DA.Buchi` -/

namespace DA

/-- Deterministic co-Büchi automaton: accepts iff its unique run eventually stays in `safe`. -/
structure CoBuchi (State Symbol : Type*) extends DA State Symbol where
  /-- Safe state set within which an accepting run must eventually remain. -/
  safe : Set State

namespace CoBuchi

/-- An infinite run of a deterministic co-Büchi automaton is accepting iff it eventually stays
inside `safe`. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (CoBuchi State Symbol) Symbol where
  Accepts a xs := ∀ᶠ k in atTop, a.run xs k ∈ a.safe

/-- Complement a deterministic co-Büchi automaton to a deterministic Büchi automaton on the same
state space. -/
@[expose] def compl {State Symbol : Type*} (da : CoBuchi State Symbol) :
    DA.Buchi State Symbol where
  toDA := da.toDA
  accept := da.safeᶜ

/-- `da.compl` accepts `(language da)ᶜ`. -/
@[simp]
theorem compl_language_eq {State Symbol : Type*} (da : CoBuchi State Symbol) :
    language da.compl = (language da)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  change (∃ᶠ k in atTop, da.run xs k ∉ da.safe) ↔ ¬ ∀ᶠ k in atTop, da.run xs k ∈ da.safe
  rw [Filter.not_eventually]

/-- Embed a deterministic co-Büchi automaton into `NA.CoBuchi`. -/
@[expose] def toNACoBuchi {State Symbol : Type*} (da : CoBuchi State Symbol) :
    NA.CoBuchi State Symbol where
  toNA := da.toNA
  safe := da.safe

/-- `da.toNACoBuchi` accepts the exact ω-language of `da`. -/
@[simp]
theorem toNACoBuchi_language_eq {State Symbol : Type*} (da : CoBuchi State Symbol) :
    language da.toNACoBuchi = language da := by
  apply ωLanguage.mem_ext
  intro xs
  constructor
  · rintro ⟨ss, hrun, hsafe⟩
    have heq : ss = da.run xs := by
      ext k
      induction k with
      | zero => exact hrun.start
      | succ k ih =>
        have ht := hrun.trans k
        change da.tr (ss k) (xs k) = ss (k + 1) at ht
        rw [← ht, ih]
        rfl
    change ∀ᶠ k in atTop, da.run xs k ∈ da.safe
    rw [← heq]
    exact hsafe
  · intro hsafe
    exact ⟨da.run xs, ⟨rfl, fun _ => rfl⟩, hsafe⟩

end CoBuchi

namespace Buchi

/-- Complement a deterministic Büchi automaton to a deterministic co-Büchi automaton on the same
state space. -/
@[expose] def compl {State Symbol : Type*} (da : DA.Buchi State Symbol) :
    DA.CoBuchi State Symbol where
  toDA := da.toDA
  safe := da.acceptᶜ

/-- `da.compl` accepts `(language da)ᶜ`. -/
@[simp]
theorem compl_language_eq {State Symbol : Type*} (da : DA.Buchi State Symbol) :
    language da.compl = (language da)ᶜ := by
  apply ωLanguage.mem_ext
  intro xs
  change (∀ᶠ k in atTop, da.run xs k ∉ da.accept) ↔ ¬ ∃ᶠ k in atTop, da.run xs k ∈ da.accept
  rw [Filter.not_frequently]

end Buchi

end DA

/-! ### Part 2: Miyano–Hayashi computable breakpoint determinization of `NA.CoBuchi` -/

namespace NA.CoBuchi

section Breakpoint

variable {State Symbol : Type*} [Fintype State] [DecidableEq State]
  (C : NA.CoBuchi State Symbol) [DecidablePred (· ∈ C.start)]
  [DecidablePred (· ∈ C.safe)] [∀ q a q', Decidable (C.Tr q a q')]

/-- One-step image of a state set `S` under letter `a` in `C`. -/
@[expose] def post (S : Finset State) (a : Symbol) : Finset State :=
  univ.filter fun q' => ∃ q ∈ S, C.Tr q a q'

/-- Computable Miyano–Hayashi (1984) breakpoint determinization of a finite nondeterministic
co-Büchi automaton `C` into an equivalent `DA.CoBuchi (Finset State × Finset State) Symbol`
[MiyanoHayashi1984, Staiger1997]. State `(S, O)` tracks reachable states `S` and safe-run
candidates `O ⊆ S ∩ C.safe`, resetting `O` whenever it becomes empty. -/
@[expose] def toDACoBuchi : DA.CoBuchi (Finset State × Finset State) Symbol where
  tr p a :=
    let S' := C.post p.1 a
    let O' := (if p.2 = ∅ then S' else C.post p.2 a).filter (· ∈ C.safe)
    (S', O')
  start :=
    let S₀ := univ.filter (· ∈ C.start)
    (S₀, S₀.filter (· ∈ C.safe))
  safe := {p | p.2 ≠ ∅}

private theorem toDACoBuchi_run_fst_succ (xs : ωSequence Symbol) (k : ℕ) :
    (C.toDACoBuchi.run xs (k + 1)).1 = C.post (C.toDACoBuchi.run xs k).1 (xs k) := rfl

private theorem toDACoBuchi_run_snd_succ (xs : ωSequence Symbol) (k : ℕ) :
    (C.toDACoBuchi.run xs (k + 1)).2 =
      (if (C.toDACoBuchi.run xs k).2 = ∅ then C.post (C.toDACoBuchi.run xs k).1 (xs k)
       else C.post (C.toDACoBuchi.run xs k).2 (xs k)).filter (· ∈ C.safe) := rfl

private theorem toDACoBuchi_fst_mem_of_run {xs : ωSequence Symbol} {ss : ωSequence State}
    (hrun : C.Run xs ss) (k : ℕ) : ss k ∈ (C.toDACoBuchi.run xs k).1 := by
  induction k with
  | zero =>
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hrun.start
  | succ k ih =>
    rw [toDACoBuchi_run_fst_succ]
    simp only [post, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ss k, ih, hrun.trans k⟩

private theorem toDACoBuchi_snd_subset (xs : ωSequence Symbol) (k : ℕ) :
    ∀ q ∈ (C.toDACoBuchi.run xs k).2, q ∈ (C.toDACoBuchi.run xs k).1 ∧ q ∈ C.safe := by
  induction k with
  | zero =>
    intro q hq
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq
  | succ k ih =>
    intro q hq
    rw [toDACoBuchi_run_snd_succ, Finset.mem_filter] at hq
    refine ⟨?_, hq.2⟩
    rw [toDACoBuchi_run_fst_succ]
    by_cases hempty : (C.toDACoBuchi.run xs k).2 = ∅
    · simp only [hempty, ↓reduceIte] at hq
      exact hq.1
    · simp only [hempty, ↓reduceIte, post, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨q₀, hq₀, htr⟩ := hq.1
      exact ⟨q₀, (ih q₀ hq₀).1, htr⟩

private theorem toDACoBuchi_of_mem {xs : ωSequence Symbol} (h : xs ∈ language C) :
    xs ∈ language C.toDACoBuchi := by
  rcases h with ⟨ss, hrun, hsafe⟩
  obtain ⟨N, hsafe⟩ := eventually_atTop.mp hsafe
  have hstay : ∀ m ≥ N, ss m ∈ (C.toDACoBuchi.run xs m).2 →
      ∀ d : ℕ, ss (m + d) ∈ (C.toDACoBuchi.run xs (m + d)).2 := by
    intro m hm hmem d
    induction d with
    | zero => exact hmem
    | succ d ih =>
      have hne : (C.toDACoBuchi.run xs (m + d)).2 ≠ ∅ := Finset.ne_empty_of_mem ih
      rw [← Nat.add_assoc, toDACoBuchi_run_snd_succ, Finset.mem_filter]
      simp only [hne, ↓reduceIte, post, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨ss (m + d), ih, hrun.trans (m + d)⟩, hsafe (m + d + 1) (by omega)⟩
  by_cases hbreak : ∃ m ≥ N, (C.toDACoBuchi.run xs m).2 = ∅
  · obtain ⟨m, hmN, hmEmpty⟩ := hbreak
    have hmem1 : ss (m + 1) ∈ (C.toDACoBuchi.run xs (m + 1)).2 := by
      rw [toDACoBuchi_run_snd_succ, Finset.mem_filter]
      simp only [hmEmpty, ↓reduceIte]
      exact ⟨toDACoBuchi_fst_mem_of_run C hrun (m + 1), hsafe (m + 1) (by omega)⟩
    refine eventually_atTop.mpr ⟨m + 1, fun k hk => ?_⟩
    have hmemk := hstay (m + 1) (by omega) hmem1 (k - (m + 1))
    have heq : m + 1 + (k - (m + 1)) = k := by omega
    rw [heq] at hmemk
    exact Finset.ne_empty_of_mem hmemk
  · exact eventually_atTop.mpr ⟨N, fun m hm hEq => hbreak ⟨m, hm, hEq⟩⟩

private theorem exists_prefix_run_of_mem_fst (xs : ωSequence Symbol) :
    ∀ (k : ℕ) (q : State), q ∈ (C.toDACoBuchi.run xs k).1 →
      ∃ r : ℕ → State, r 0 ∈ C.start ∧ r k = q ∧ ∀ t < k, C.Tr (r t) (xs t) (r (t + 1))
  | 0, q, hq => by
    simp only [DA.run_zero, toDACoBuchi, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨fun _ => q, hq, rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | k + 1, q', hq' => by
    rw [toDACoBuchi_run_fst_succ] at hq'
    simp only [post, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    obtain ⟨q, hq, htr⟩ := hq'
    obtain ⟨r, hr0, hrk, hrstep⟩ := exists_prefix_run_of_mem_fst xs k q hq
    refine ⟨fun t => if t ≤ k then r t else q', by simp only [Nat.zero_le, ↓reduceIte]; exact hr0,
      by simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte], fun t ht => ?_⟩
    by_cases htk : t < k
    · have h1 : t ≤ k := le_of_lt htk
      have h2 : t + 1 ≤ k := htk
      simp only [h1, h2, ↓reduceIte]
      exact hrstep t htk
    · obtain rfl : t = k := by omega
      simp only [le_rfl, show ¬ t + 1 ≤ t by omega, ↓reduceIte, hrk]
      exact htr

private def SafePath (xs : ωSequence Symbol) : ℕ → State → ℕ → Prop
  | k, q, 0 => q ∈ (C.toDACoBuchi.run xs k).2
  | k, q, d + 1 =>
    q ∈ (C.toDACoBuchi.run xs k).2 ∧ ∃ q', C.Tr q (xs k) q' ∧ SafePath xs (k + 1) q' d

private theorem safePath_mono {xs : ωSequence Symbol} {k : ℕ} {q : State} :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → SafePath C xs k q d₂ → SafePath C xs k q d₁
  | 0, 0, _, h => h
  | 0, _ + 1, _, h => h.1
  | _ + 1, 0, hle, _ => by omega
  | _ + 1, _ + 1, hle, ⟨hq, q', htr, hrest⟩ =>
    ⟨hq, q', htr, safePath_mono (Nat.le_of_succ_le_succ hle) hrest⟩

private theorem exists_safePath_of_nonempty {xs : ωSequence Symbol} {N : ℕ}
    (hnonempty : ∀ k ≥ N, (C.toDACoBuchi.run xs k).2 ≠ ∅) (k : ℕ) (hkN : N ≤ k) :
    ∀ d : ℕ, ∃ q ∈ (C.toDACoBuchi.run xs k).2, SafePath C xs k q d
  | 0 => by
    obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp (hnonempty k hkN)
    exact ⟨q, hq, hq⟩
  | d + 1 => by
    obtain ⟨q', hq', hpath⟩ := exists_safePath_of_nonempty hnonempty (k + 1) (by omega) d
    have hne := hnonempty k hkN
    rw [toDACoBuchi_run_snd_succ, Finset.mem_filter] at hq'
    simp only [hne, ↓reduceIte, post, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    obtain ⟨⟨q, hq, htr⟩, _⟩ := hq'
    exact ⟨q, hq, hq, q', htr, hpath⟩

private theorem exists_mem_forall_safePath {xs : ωSequence Symbol} {S : Finset State} {k : ℕ}
    (hex : ∀ d : ℕ, ∃ q ∈ S, SafePath C xs k q d) :
    ∃ q ∈ S, ∀ d : ℕ, SafePath C xs k q d := by
  by_contra hall
  push Not at hall
  have hbound : ∀ q : State, ∃ d : ℕ, q ∈ S → ¬ SafePath C xs k q d := fun q => by
    by_cases hq : q ∈ S
    · obtain ⟨d, hd⟩ := hall q hq
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  choose f hf using hbound
  let D : ℕ := S.sup f
  obtain ⟨q, hqS, hqD⟩ := hex D
  exact hf q hqS (safePath_mono C (Finset.le_sup hqS) hqD)

private theorem mem_of_toDACoBuchi {xs : ωSequence Symbol} (h : xs ∈ language C.toDACoBuchi) :
    xs ∈ language C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let Good (k : ℕ) (q : State) : Prop := ∀ d : ℕ, SafePath C xs k q d
  have hGood_mem : ∀ {k q}, Good k q → q ∈ (C.toDACoBuchi.run xs k).2 := fun hG => hG 0
  have hGood_step : ∀ {k q}, N ≤ k → Good k q →
      ∃ q', C.Tr q (xs k) q' ∧ Good (k + 1) q' := by
    intro k q hkN hG
    let nextS : Finset State := (C.toDACoBuchi.run xs (k + 1)).2.filter (C.Tr q (xs k))
    have hex : ∀ d : ℕ, ∃ q' ∈ nextS, SafePath C xs (k + 1) q' d := fun d => by
      obtain ⟨_, q', htr, hrest⟩ := hG (d + 1)
      have hq'mem : q' ∈ (C.toDACoBuchi.run xs (k + 1)).2 :=
        safePath_mono C (Nat.zero_le d) hrest
      exact ⟨q', Finset.mem_filter.mpr ⟨hq'mem, htr⟩, hrest⟩
    obtain ⟨q', hq'S, hq'G⟩ := exists_mem_forall_safePath C hex
    exact ⟨q', (Finset.mem_filter.mp hq'S).2, hq'G⟩
  obtain ⟨qN, _, hqNG⟩ :=
    exists_mem_forall_safePath C (exists_safePath_of_nonempty C hN N le_rfl)
  obtain ⟨pref, hpref0, hprefN, hprefStep⟩ :=
    exists_prefix_run_of_mem_fst C xs N qN (toDACoBuchi_snd_subset C xs N qN (hGood_mem hqNG)).1
  have hexStep : ∀ (m : ℕ) (s : {q : State // Good (N + m) q}),
      ∃ s' : {q : State // Good (N + (m + 1)) q}, C.Tr s.val (xs (N + m)) s'.val := fun m s => by
    obtain ⟨q', htr, hG'⟩ := hGood_step (Nat.le_add_right N m) s.property
    exact ⟨⟨q', by simpa only [Nat.add_assoc] using hG'⟩, htr⟩
  let suf : (m : ℕ) → {q : State // Good (N + m) q} :=
    Nat.rec ⟨qN, hqNG⟩ fun m prev => Classical.choose (hexStep m prev)
  have hsuf_step : ∀ m, C.Tr (suf m).val (xs (N + m)) (suf (m + 1)).val := fun m =>
    Classical.choose_spec (hexStep m (suf m))
  let r : ωSequence State := ⟨fun k => if k < N then pref k else (suf (k - N)).val⟩
  refine ⟨r, ⟨?_, fun k => ?_⟩, eventually_atTop.mpr ⟨N, fun k hk => ?_⟩⟩
  · by_cases h0 : 0 < N
    · simp only [r, ωSequence.get_fun, h0, ↓reduceIte]
      exact hpref0
    · obtain rfl : N = 0 := by omega
      simp only [r, ωSequence.get_fun, lt_irrefl, ↓reduceIte, Nat.sub_zero, suf, ← hprefN]
      exact hpref0
  · by_cases hk : k < N
    · by_cases hk1 : k + 1 < N
      · simp only [r, ωSequence.get_fun, hk, hk1, ↓reduceIte]
        exact hprefStep k hk
      · have hkeq : k + 1 = N := by omega
        have hsuf0 : (suf 0).val = qN := rfl
        simp only [r, ωSequence.get_fun, hk, hkeq, lt_irrefl, ↓reduceIte]
        rw [Nat.sub_self, hsuf0, ← hprefN]
        simpa only [hkeq] using hprefStep k hk
    · have hk1 : ¬ k + 1 < N := by omega
      simp only [r, ωSequence.get_fun, hk, hk1, ↓reduceIte]
      have hsub : k + 1 - N = (k - N) + 1 := by omega
      rw [hsub]
      have hadd : N + (k - N) = k := by omega
      simpa only [hadd] using hsuf_step (k - N)
  · have hnot : ¬ k < N := not_lt.mpr hk
    simp only [r, ωSequence.get_fun, hnot, ↓reduceIte]
    exact (toDACoBuchi_snd_subset C xs (N + (k - N)) _ (hGood_mem (suf (k - N)).property)).2

/-- **Miyano–Hayashi (1984) co-Büchi determinization:** `C.toDACoBuchi` accepts the exact
ω-language of any finite nondeterministic co-Büchi automaton `C`, over any alphabet
[MiyanoHayashi1984, Staiger1997]. -/
@[simp]
theorem toDACoBuchi_language_eq : language C.toDACoBuchi = language C :=
  ωLanguage.mem_ext fun _ => ⟨mem_of_toDACoBuchi C, toDACoBuchi_of_mem C⟩

end Breakpoint

end NA.CoBuchi

/-! ### Boundary and computable execution witnesses -/

private def evFalseCoBuchi : NA.CoBuchi Bool Bool where
  Tr q a q' := if q = false then q' = false ∨ (a = false ∧ q' = true) else a = false ∧ q' = true
  start := {q | q = false}
  safe := {q | q = true}

private instance : DecidablePred (· ∈ evFalseCoBuchi.start) := fun q =>
  inferInstanceAs (Decidable (q = false))
private instance : DecidablePred (· ∈ evFalseCoBuchi.safe) := fun q =>
  inferInstanceAs (Decidable (q = true))
private instance (q a q' : Bool) : Decidable (evFalseCoBuchi.Tr q a q') :=
  inferInstanceAs (Decidable (if q = false then q' = false ∨ (a = false ∧ q' = true)
    else a = false ∧ q' = true))

private example : (evFalseCoBuchi.toDACoBuchi.mtr evFalseCoBuchi.toDACoBuchi.start [true, false]).2
    = {true} := by decide

private example : (evFalseCoBuchi.toDACoBuchi.mtr evFalseCoBuchi.toDACoBuchi.start [false, true]).2
    = ∅ := by decide

end Cslib.Automata
