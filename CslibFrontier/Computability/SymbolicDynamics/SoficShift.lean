/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.SymbolicDynamics.Basic
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Computability.DFA

import CslibFrontier.Computability.Automata.NA.Trim
import CslibFrontier.Computability.SymbolicDynamics.BlockLanguage
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Combinatorics.Compactness

/-!
# Sofic shifts and regular block languages

This module formalizes sofic subshifts and proves the characterization of Béal and Perrin
[BealPerrin1997]: a two-sided subshift is **sofic** if and only if its finite block language is
**regular** (recognizable by a finite automaton).

A finite labeled graph over alphabet `A` is represented by a `Cslib.LTS State A` with
`[Finite State]`. A bi-infinite execution `BiInfExecution G ss x` follows transitions
`G.Tr (ss i) (x i) (ss (i + 1))` at every integer `i : ℤ`, and `biInfLabels G` is the set of
bi-infinite label sequences read along such executions. By combinatorial compactness (Rado's
selection principle on the finite state set), `biInfLabels G` is always a two-sided subshift
(`Subshift.ofLTS`). A subshift `S` is **sofic** (`Subshift.IsSofic`) if it equals `biInfLabels G`
for some finite-state `LTS`.

The two directions of the characterization rely on two complementary automaton reductions:

* **Sofic → regular (`LTS.IsEssential` / `essentialCore`):** restricting a finite presentation `G`
  to the states lying on at least one bi-infinite path yields an **essential** (bi-extensible)
  presentation `essentialCore G` in which every state has both an incoming and an outgoing edge.
  Every finite path in an essential graph extends to a bi-infinite path
  (`LTS.IsEssential.exists_biInfExecution_of_mTr`), so turning `essentialCore G` into an NFA with
  all states initial and accepting recognizes exactly `S.language`.
* **Regular → sofic (`NA.FinAcc.trim` + compactness):** given a finite NFA recognizing
  `S.language`, restricting to accessible and co-accessible states yields a **trim** NFA `na.trim`
  with the same language. Every finite path label of `na.trim` is an infix of an accepted word
  (`NA.FinAcc.IsTrim.exists_mem_language_of_mTr`), and because `S.language` is factorial, it
  belongs to `S.language`, so `biInfLabels na.trim.toLTS ⊆ S`; conversely, every point of `S`
  lifts to a bi-infinite execution of `na.trim.toLTS` by Rado's selection lemma on the finite
  state set (`biInfExecution_of_forall_mTr_block`).

Following `Language.IsRegular`, the alphabet `A` need not be finite in the definitions or the
biconditional; whenever `[Finite A]`, every finite-state `LTS State A` automatically has finitely
many labeled transitions as well.

## Main definitions

* `Cslib.SymbolicDynamics.BiInfExecution`, `Cslib.SymbolicDynamics.biInfLabels`: bi-infinite
  executions and bi-infinite label sequences of a labeled transition system.
* `Cslib.SymbolicDynamics.HasBiInfPath`, `Cslib.LTS.IsEssential`,
  `Cslib.SymbolicDynamics.essentialCore`: essential (bi-extensible) labeled graphs and extraction
  of the essential core of an `LTS`.
* `Cslib.SymbolicDynamics.Subshift.ofLTS`: the subshift presented by a finite-state `LTS`.
* `Cslib.SymbolicDynamics.Subshift.IsSofic`: a two-sided subshift presented by a finite-state
  `LTS`.

## Main results

* `Cslib.SymbolicDynamics.isEssential_essentialCore`,
  `Cslib.SymbolicDynamics.biInfLabels_essentialCore`: the essential core is essential and
  presents the same bi-infinite label set.
* `Cslib.LTS.IsEssential.exists_biInfExecution_of_mTr`: every finite path in an essential `LTS`
  extends to a bi-infinite execution.
* `Cslib.SymbolicDynamics.biInfExecution_of_forall_mTr_block`: compactness lifting of finite-block
  paths in a finite-state `LTS` to a bi-infinite execution.
* `Cslib.SymbolicDynamics.Subshift.isSofic_iff_exists_isEssential`: every sofic shift has an
  essential finite-state presentation.
* `Cslib.SymbolicDynamics.Subshift.isSofic_iff_isRegular`: a two-sided subshift is sofic if and
  only if its finite block language is regular ([BealPerrin1997]).

## References

* [M.-P. Béal and D. Perrin, *Symbolic Dynamics and Finite Automata*][BealPerrin1997]
-/

public section

namespace Cslib.SymbolicDynamics

open Cslib Automata

universe u

variable {State : Type*} {A : Type u}

/-! ### Bi-infinite executions and essential presentations -/

/-- A bi-infinite execution of a labeled transition system `G` along states `ss : ℤ → State` and
labels `x : ℤ → A`. -/
@[expose] def BiInfExecution (G : LTS State A) (ss : ℤ → State) (x : ℤ → A) : Prop :=
  ∀ i : ℤ, G.Tr (ss i) (x i) (ss (i + 1))

/-- The set of bi-infinite label sequences read along bi-infinite executions of `G`. -/
@[expose] def biInfLabels (G : LTS State A) : Set (ℤ → A) :=
  {x | ∃ ss : ℤ → State, BiInfExecution G ss x}

/-- Every finite block of a bi-infinite execution yields a multistep transition in `G`. -/
theorem BiInfExecution.mTr_block {G : LTS State A} {ss : ℤ → State} {x : ℤ → A}
    (h : BiInfExecution G ss x) (i : ℤ) (n : ℕ) :
    G.MTr (ss i) (block x i n) (ss (i + n)) := by
  induction n generalizing i with
  | zero => simp [block_zero]
  | succ n ih =>
    rw [Nat.add_comm n 1, block_add, block_one, List.singleton_append, Nat.cast_one]
    refine .stepL (h i) ?_
    have hidx : i + 1 + (n : ℤ) = i + ((1 + n : ℕ) : ℤ) := by omega
    simpa only [hidx] using ih (i + 1)

/-- Shifting a bi-infinite execution by `k : ℤ` yields a bi-infinite execution. -/
theorem BiInfExecution.shiftBy {G : LTS State A} {ss : ℤ → State} {x : ℤ → A}
    (h : BiInfExecution G ss x) (k : ℤ) :
    BiInfExecution G (SymbolicDynamics.shiftBy k ss) (SymbolicDynamics.shiftBy k x) := fun i => by
  have hidx : i + 1 + k = i + k + 1 := by omega
  simpa only [shiftBy_apply, hidx] using h (i + k)

/-- A state `q` of `G` lies on a bi-infinite path if some bi-infinite execution visits `q` at
position `0`. -/
@[expose] def HasBiInfPath (G : LTS State A) (q : State) : Prop :=
  ∃ (ss : ℤ → State) (x : ℤ → A), BiInfExecution G ss x ∧ ss 0 = q

/-- A labeled transition system is **essential** (bi-extensible) if every state has at least one
incoming transition and at least one outgoing transition. -/
@[expose] def _root_.Cslib.LTS.IsEssential (G : LTS State A) : Prop :=
  ∀ q : State, (∃ p a, G.Tr p a q) ∧ (∃ r b, G.Tr q b r)

/-- The essential core of `G`, obtained by restricting states to those lying on a bi-infinite
path. -/
def essentialCore (G : LTS State A) : LTS {q : State // HasBiInfPath G q} A where
  Tr p a q := G.Tr p.val a q.val

@[simp]
theorem essentialCore_tr (G : LTS State A) {p q : {q : State // HasBiInfPath G q}} {a : A} :
    (essentialCore G).Tr p a q ↔ G.Tr p.val a q.val :=
  Iff.rfl

/-- The essential core of any `LTS` is essential. -/
theorem isEssential_essentialCore (G : LTS State A) : (essentialCore G).IsEssential := by
  intro q
  obtain ⟨ss, x, hrun, h0⟩ := q.property
  constructor
  · have hprev : HasBiInfPath G (ss (-1)) :=
      ⟨shiftBy (-1) ss, shiftBy (-1) x, hrun.shiftBy (-1), by simp⟩
    refine ⟨⟨ss (-1), hprev⟩, x (-1), ?_⟩
    simpa [essentialCore_tr, h0] using hrun (-1)
  · have hnext : HasBiInfPath G (ss 1) :=
      ⟨shiftBy 1 ss, shiftBy 1 x, hrun.shiftBy 1, by simp⟩
    refine ⟨⟨ss 1, hnext⟩, x 0, ?_⟩
    simpa [essentialCore_tr, h0] using hrun 0

/-- Restricting to the essential core preserves the set of bi-infinite label sequences. -/
@[simp]
theorem biInfLabels_essentialCore (G : LTS State A) :
    biInfLabels (essentialCore G) = biInfLabels G := by
  ext x
  constructor
  · rintro ⟨ss, hrun⟩
    exact ⟨fun i => (ss i).val, fun i => hrun i⟩
  · rintro ⟨ss, hrun⟩
    refine ⟨fun i => ⟨ss i, shiftBy i ss, shiftBy i x, hrun.shiftBy i, by simp⟩,
      fun i => hrun i⟩

/-- Every finite path in an essential `LTS` extends on both sides to a bi-infinite execution. -/
theorem _root_.Cslib.LTS.IsEssential.exists_biInfExecution_of_mTr {G : LTS State A}
    (hess : G.IsEssential) {p q : State} {w : List A} (hmtr : G.MTr p w q) :
    ∃ (ss : ℤ → State) (x : ℤ → A),
      BiInfExecution G ss x ∧ ss 0 = p ∧ ss w.length = q ∧ block x 0 w.length = w := by
  obtain ⟨es, hes⟩ := LTS.Execution.of_mTr hmtr
  have hes_len : es.length = w.length + 1 := hes.length
  let prev : State → State × A := fun s => ⟨(hess s).1.choose, (hess s).1.choose_spec.choose⟩
  have hprev : ∀ s, G.Tr (prev s).1 (prev s).2 s := fun s => (hess s).1.choose_spec.choose_spec
  let next : State → A × State := fun s => ⟨(hess s).2.choose_spec.choose, (hess s).2.choose⟩
  have hnext : ∀ s, G.Tr s (next s).1 (next s).2 := fun s => (hess s).2.choose_spec.choose_spec
  let backS : ℕ → State := Nat.rec p fun _ s => (prev s).1
  let fwdS : ℕ → State := Nat.rec q fun _ s => (next s).2
  let ss : ℤ → State := fun i =>
    if h1 : i < 0 then backS (-i).toNat
    else if h2 : i.toNat ≤ w.length then es[i.toNat]'(by omega)
    else fwdS (i.toNat - w.length)
  let x : ℤ → A := fun i =>
    if h1 : i < 0 then (prev (backS (-i - 1).toNat)).2
    else if h2 : i.toNat < w.length then w[i.toNat]
    else (next (fwdS (i.toNat - w.length))).1
  have hss_le (i : ℤ) (hi : i ≤ 0) : ss i = backS (-i).toNat := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simp only [ss, hlt, ↓reduceDIte]
    · simp only [ss, lt_irrefl, ↓reduceDIte, Int.toNat_zero, Nat.zero_le, hes.start]
      rfl
  have hss_mid (i : ℤ) (h0 : 0 ≤ i) (hle : i ≤ w.length) :
      ss i = es[i.toNat]'(by omega) := by
    simp only [ss, show ¬ (i < 0) by omega, show i.toNat ≤ w.length by omega, ↓reduceDIte]
  have hss_ge (i : ℤ) (hge : (w.length : ℤ) ≤ i) : ss i = fwdS (i.toNat - w.length) := by
    rcases lt_or_eq_of_le hge with hlt | rfl
    · simp only [ss, show ¬ (i < 0) by omega, show ¬ (i.toNat ≤ w.length) by omega, ↓reduceDIte]
    · simp only [ss, show ¬ ((w.length : ℤ) < 0) by omega, Int.toNat_natCast, le_rfl,
        ↓reduceDIte, Nat.sub_self, hes.last']
      rfl
  have hrun : BiInfExecution G ss x := by
    intro i
    by_cases hneg : i < 0
    · rw [hss_le i (by omega), hss_le (i + 1) (by omega)]
      have hx_eq : x i = (prev (backS (-(i + 1)).toNat)).2 := by
        simp only [x, hneg, ↓reduceDIte, show (-i - 1).toNat = (-(i + 1)).toNat by omega]
      rw [hx_eq, show (-i).toNat = (-(i + 1)).toNat + 1 by omega]
      exact hprev (backS (-(i + 1)).toNat)
    · by_cases hlt : i < w.length
      · rw [hss_mid i (by omega) (by omega), hss_mid (i + 1) (by omega) (by omega)]
        have hx_eq : x i = w[i.toNat]'(by omega) := by
          simp only [x, hneg, show i.toNat < w.length by omega, ↓reduceDIte]
        simpa only [hx_eq, show (i + 1).toNat = i.toNat + 1 by omega] using
          hes.trans i.toNat (by omega)
      · rw [hss_ge i (by omega), hss_ge (i + 1) (by omega)]
        have hx_eq : x i = (next (fwdS (i.toNat - w.length))).1 := by
          simp only [x, hneg, show ¬ (i.toNat < w.length) by omega, ↓reduceDIte]
        rw [hx_eq, show (i + 1).toNat - w.length = (i.toNat - w.length) + 1 by omega]
        exact hnext (fwdS (i.toNat - w.length))
  refine ⟨ss, x, hrun, ?_, ?_, ?_⟩
  · rw [hss_le 0 le_rfl]
    rfl
  · rw [hss_ge w.length le_rfl]
    simp [fwdS]
  · refine List.ext_getElem (by simp) fun k hk₁ _ => ?_
    rw [length_block] at hk₁
    rw [getElem_block]
    simp only [x, zero_add, show ¬ ((k : ℤ) < 0) by omega, ↓reduceDIte, Int.toNat_natCast, hk₁]

/-- Compactness lifting: in a finite-state `LTS`, if every finite block of `x : ℤ → A` labels some
finite path in `G`, then `x` is the label sequence of a bi-infinite execution of `G`. -/
theorem biInfExecution_of_forall_mTr_block [Finite State] (G : LTS State A) (x : ℤ → A)
    (h : ∀ (a : ℤ) (n : ℕ), ∃ p q, G.MTr p (block x a n) q) :
    ∃ ss : ℤ → State, BiInfExecution G ss x := by
  classical
  obtain ⟨p₀, -, -⟩ := h 0 0
  have hex : ∀ s : Finset ℤ, ∃ g : ℤ → State,
      ∀ i ∈ s, G.Tr (g i) (x i) (g (i + 1)) := by
    intro s
    let N : ℕ := s.sup Int.natAbs
    obtain ⟨p, q, hmtr⟩ := h (-N) (2 * N + 1)
    obtain ⟨es, hes⟩ := LTS.Execution.of_mTr hmtr
    have hlen : es.length = 2 * N + 2 := by rw [hes.length, length_block]
    refine ⟨fun i => if hi : -(N : ℤ) ≤ i ∧ i ≤ N + 1 then
      es[(i + N).toNat]'(by omega) else p₀, fun i hi => ?_⟩
    have hiN : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
    have h1 : -(N : ℤ) ≤ i ∧ i ≤ N + 1 := by omega
    have h2 : -(N : ℤ) ≤ i + 1 ∧ i + 1 ≤ N + 1 := by omega
    have hk : (i + N).toNat < (block x (-N) (2 * N + 1)).length := by
      rw [length_block]
      omega
    have hstep := hes.trans (i + N).toNat hk
    have hidx : (i + 1 + N).toNat = (i + N).toNat + 1 := by omega
    have hblk : (block x (-N) (2 * N + 1))[(i + N).toNat]'hk = x i := by
      rw [getElem_block]
      congr 1
      omega
    rw [hblk] at hstep
    have h1' : (-(N : ℤ) ≤ i ∧ i ≤ N + 1) = True := eq_true h1
    have h2' : (-(N : ℤ) ≤ i + 1 ∧ i + 1 ≤ N + 1) = True := eq_true h2
    dsimp only
    simp only [h1', h2', ↓reduceDIte, hidx]
    exact hstep
  choose g hg using hex
  obtain ⟨ss, hss⟩ := Finset.rado_selection g
  refine ⟨ss, fun i => ?_⟩
  obtain ⟨t, ht, hagree⟩ := hss {i, i + 1}
  rw [hagree i (by simp), hagree (i + 1) (by simp)]
  exact hg t i (ht (by simp))

/-! ### Sofic subshifts and regular block languages -/

namespace Subshift

/-- The two-sided subshift presented by a finite-state labeled transition system `G`. -/
def ofLTS [Finite State] (G : LTS State A) : Subshift A where
  carrier := biInfLabels G
  shift_mem_iff' x := by
    constructor
    · rintro ⟨ss, hrun⟩
      exact ⟨shiftBy (-1) ss, fun i => by
        simpa [shiftBy_apply, shift_apply, ← sub_eq_add_neg, sub_add_cancel] using hrun (i - 1)⟩
    · rintro ⟨ss, hrun⟩
      exact ⟨shiftBy 1 ss, hrun.shiftBy 1⟩
  closed_of_blocks' x hx := by
    refine biInfExecution_of_forall_mTr_block G x fun a n => ?_
    obtain ⟨y, ⟨ss, hrun⟩, hyx⟩ := hx a n
    exact ⟨ss a, ss (a + n), hyx ▸ hrun.mTr_block a n⟩

@[simp]
theorem mem_ofLTS [Finite State] {G : LTS State A} {x : ℤ → A} :
    x ∈ ofLTS G ↔ x ∈ biInfLabels G :=
  Iff.rfl

@[simp]
theorem coe_ofLTS [Finite State] (G : LTS State A) :
    (ofLTS G : Set (ℤ → A)) = biInfLabels G := by
  rfl

/-- For an essential finite-state presentation `G`, the block language of `ofLTS G` consists of
exactly the labels of finite paths in `G`. -/
theorem language_ofLTS_of_isEssential [Finite State] {G : LTS State A} (hess : G.IsEssential) :
    (ofLTS G).language = {w | ∃ p q, G.MTr p w q} := by
  ext w
  rw [mem_language_iff]
  constructor
  · rintro ⟨x, hx, h0⟩
    obtain ⟨ss, hrun⟩ : x ∈ biInfLabels G := hx
    have hm := hrun.mTr_block 0 w.length
    rw [h0] at hm
    exact ⟨ss 0, ss (0 + w.length), hm⟩
  · rintro ⟨p, q, hmtr⟩
    obtain ⟨ss, x, hrun, -, -, hblk⟩ := hess.exists_biInfExecution_of_mTr hmtr
    exact ⟨x, ⟨ss, hrun⟩, hblk⟩

/-- A two-sided subshift is **sofic** if it is the set of bi-infinite label sequences of some
finite-state labeled transition system. -/
@[expose] def IsSofic (S : Subshift A) : Prop :=
  ∃ (State : Type) (_ : Finite State) (G : LTS State A), (S : Set (ℤ → A)) = biInfLabels G

/-- Universe-polymorphic constructor for `IsSofic`: any finite-state `LTS` in any universe
presenting `S` witnesses that `S` is sofic. -/
theorem IsSofic.of_lts {State : Type*} [Finite State] {S : Subshift A}
    (G : LTS State A) (h : (S : Set (ℤ → A)) = biInfLabels G) : S.IsSofic := by
  let : Fintype State := Fintype.ofFinite State
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let G' : LTS (Fin (Fintype.card State)) A := ⟨fun p a q => G.Tr (e.symm p) a (e.symm q)⟩
  refine ⟨Fin (Fintype.card State), inferInstance, G', h.trans ?_⟩
  ext x
  constructor
  · rintro ⟨ss, hrun⟩
    exact ⟨fun i => e (ss i), fun i => by simpa [G'] using hrun i⟩
  · rintro ⟨ss, hrun⟩
    exact ⟨fun i => e.symm (ss i), fun i => hrun i⟩

/-- Every sofic subshift admits an essential (bi-extensible) finite-state presentation. -/
theorem isSofic_iff_exists_isEssential (S : Subshift A) :
    S.IsSofic ↔
      ∃ (State : Type) (_ : Finite State) (G : LTS State A),
        G.IsEssential ∧ (S : Set (ℤ → A)) = biInfLabels G := by
  constructor
  · rintro ⟨State, hfin, G, hG⟩
    exact ⟨{q : State // HasBiInfPath G q}, inferInstance, essentialCore G,
      isEssential_essentialCore G, hG.trans (biInfLabels_essentialCore G).symm⟩
  · rintro ⟨State, hfin, G, -, hG⟩
    exact ⟨State, hfin, G, hG⟩

/-- **Characterization of sofic shifts by regular block languages** [BealPerrin1997]:
a two-sided subshift is sofic if and only if its language of finite blocks is regular
(recognizable by a finite automaton). -/
theorem isSofic_iff_isRegular (S : Subshift A) :
    S.IsSofic ↔ S.language.IsRegular := by
  constructor
  · intro hsofic
    obtain ⟨State, hfin, G, hess, hG⟩ := S.isSofic_iff_exists_isEssential.mp hsofic
    have hS : S = ofLTS G := SetLike.coe_injective hG
    have hlang : S.language =
        Acceptor.language (NA.FinAcc.mk ⟨G, Set.univ⟩ Set.univ) := by
      rw [hS, language_ofLTS_of_isEssential hess]
      ext w
      simp only [Acceptor.mem_language, Acceptor.Accepts, Set.mem_univ, true_and]
      rfl
    rw [hlang]
    exact Cslib.Language.IsRegular.iff_nfa.mpr
      ⟨State, hfin, NA.FinAcc.mk ⟨G, Set.univ⟩ Set.univ, rfl⟩
  · intro hreg
    obtain ⟨State, hfin, na, hna⟩ := Cslib.Language.IsRegular.iff_nfa.mp hreg
    have hlang_trim : Acceptor.language na.trim = S.language := by
      rw [NA.FinAcc.language_trim, hna]
    refine ⟨{q : State // na.Accessible q ∧ na.Coaccessible q}, inferInstance, na.trim.toLTS, ?_⟩
    ext x
    constructor
    · intro hx
      refine biInfExecution_of_forall_mTr_block na.trim.toLTS x fun a n => ?_
      have hmem : block x a n ∈ Acceptor.language na.trim :=
        hlang_trim.symm ▸ S.block_mem_language hx a n
      obtain ⟨s, -, t, -, hmtr⟩ := hmem
      exact ⟨s, t, hmtr⟩
    · rintro ⟨ss, hrun⟩
      rw [SetLike.mem_coe, S.mem_iff_forall_block_mem_language]
      intro i n
      obtain ⟨v, hv, hinf⟩ :=
        (NA.FinAcc.isTrim_trim na).exists_mem_language_of_mTr (hrun.mTr_block i n)
      exact S.isFactorial_language (hlang_trim ▸ hv) hinf

end Subshift

/-! ### Checked boundary and separation witnesses -/

-- Forward-direction boundary: a non-essential graph with a dead-end state `true` presents
-- `{fun _ => false}`, whose block language excludes `[true]`, whereas the untrimmed graph has
-- a finite path labeled `[true]`.
private example :
    let G : LTS Bool Bool := ⟨fun p a q => p = false ∧ a = q⟩
    (Subshift.ofLTS G : Set (ℤ → Bool)) = {fun _ => false} ∧
      [true] ∉ (Subshift.ofLTS G).language ∧
      G.MTr false [true] true := by
  intro G
  have hS : (Subshift.ofLTS G : Set (ℤ → Bool)) = {fun _ => false} := by
    ext x
    constructor
    · rintro ⟨ss, hrun⟩
      exact funext fun i => by
        have h1 : ss i = false ∧ x i = ss (i + 1) := hrun i
        have h2 : ss (i + 1) = false ∧ x (i + 1) = ss (i + 1 + 1) := hrun (i + 1)
        exact h1.2.trans h2.1
    · rintro rfl
      exact ⟨fun _ => false, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨hS, ?_, LTS.MTr.single G ⟨rfl, rfl⟩⟩
  intro hmem
  obtain ⟨x, hx, h0⟩ := Subshift.mem_language_iff.mp hmem
  have hx' : x = fun _ => false := by
    rw [← Set.mem_singleton_iff, ← hS]
    exact hx
  subst hx'
  have hget := congrArg (fun l : List Bool => l[0]?) h0
  simp [block] at hget

-- Reverse-direction boundary: an untrimmed NFA accepting `{false^n}` can contain an unreachable
-- `true`-cycle, so `biInfLabels na.toLTS` contains `fun _ => true` outside the subshift, whereas
-- `na.trim` removes the unreachable state.
private example :
    let na : NA.FinAcc Bool Bool := {
      Tr := fun p a q => p = q ∧ a = p
      start := {false}
      accept := {false}
    }
    (fun _ : ℤ => true) ∈ biInfLabels na.toLTS ∧
      (fun _ : ℤ => true) ∉ biInfLabels na.trim.toLTS := by
  intro na
  refine ⟨⟨fun _ => true, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨ss, hrun⟩
  have htr : (ss 0).val = (ss 1).val ∧ true = (ss 0).val := (NA.FinAcc.trim_tr na).mp (hrun 0)
  obtain ⟨s, hs, w, hmtr⟩ := (ss 0).property.1
  have hs' : s = false := hs
  subst hs'
  have hEq : ∀ {p q : Bool} {u : List Bool}, na.MTr p u q → p = q := by
    intro p q u h
    induction h with
    | refl => rfl
    | stepL ht _ ih => exact ht.1.trans ih
  exact Bool.false_ne_true ((hEq hmtr).trans htr.2.symm)

-- Non-vacuity positive witness: the golden mean shift (forbidding `[true, true]`) is a proper
-- nonempty sofic subshift.
private example :
    let golden : Subshift Bool := Subshift.ofForbidden {[true, true]}
    (fun _ : ℤ => false) ∈ golden ∧ (fun _ : ℤ => true) ∉ golden ∧ golden.IsSofic := by
  intro golden
  let G : LTS Bool Bool := ⟨fun p a q => q = a ∧ ¬ (p = true ∧ a = true)⟩
  have hmem0 : (fun _ : ℤ => false) ∈ golden := by
    rw [Subshift.mem_ofForbidden]
    rintro _ rfl ⟨i, hi⟩
    have h0 := congrArg (fun l : List Bool => l[0]?) hi
    simp [block] at h0
  have hnot1 : (fun _ : ℤ => true) ∉ golden := by
    rw [Subshift.mem_ofForbidden]
    intro h
    exact h [true, true] rfl ⟨0, by decide⟩
  have hG : (golden : Set (ℤ → Bool)) = biInfLabels G := by
    ext x
    rw [SetLike.mem_coe, Subshift.mem_ofForbidden]
    constructor
    · intro hx
      refine ⟨fun i => x (i - 1), fun i => ⟨by simp, ?_⟩⟩
      rintro ⟨h1, h2⟩
      refine hx [true, true] rfl ⟨i - 1, ?_⟩
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
      rw [length_block] at hk₁
      rcases k with _ | _ | k
      · simp [getElem_block, h1]
      · simp [getElem_block, h2]
      · simp only [List.length_cons, List.length_nil] at hk₂
        omega
    · rintro ⟨ss, hrun⟩ _ rfl ⟨i, hi⟩
      have h0 : x i = true := by
        have := congrArg (fun l : List Bool => l[0]?) hi
        simpa [block] using this
      have h1 : x (i + 1) = true := by
        have := congrArg (fun l : List Bool => l[1]?) hi
        simpa [block] using this
      exact (hrun (i + 1)).2 ⟨(hrun i).1.trans h0, h1⟩
  exact ⟨hmem0, hnot1, ⟨Bool, inferInstance, G, hG⟩⟩

-- Non-vacuity negative witness: a non-sofic subshift over `Fin 3`, forbidding
-- `0 1^m 2^n 0` for `m ≠ n`, proved non-sofic via `isSofic_iff_isRegular` and pigeonhole on a DFA.
private example :
    let wOf (a b : ℕ) : List (Fin 3) := 0 :: (List.replicate a 1 ++ List.replicate b 2 ++ [0])
    let F : Set (List (Fin 3)) := {w | ∃ a b : ℕ, a ≠ b ∧ w = wOf a b}
    ¬ (Subshift.ofForbidden F).IsSofic := by
  intro wOf F hsofic
  have hw_len (a b : ℕ) : (wOf a b).length = a + b + 2 := by simp [wOf, Nat.add_assoc]
  have hw_get (a b k : ℕ) (hk : k < a + b + 2) :
      (wOf a b)[k]'(by rw [hw_len]; exact hk) =
        if k = 0 then 0 else if k ≤ a then 1 else if k ≤ a + b then 2 else 0 := by
    rcases k with _ | k
    · simp [wOf]
    · simp only [wOf, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_le_iff]
      by_cases hka : k < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [hka]
      · by_cases hkab : k < a + b
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [hka, hkab]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [hka, hkab, show k - (a + b) = 0 by omega]
  obtain ⟨State, _, dfa, hdfa⟩ :=
    Cslib.Language.IsRegular.iff_dfa.mp ((Subshift.isSofic_iff_isRegular _).mp hsofic)
  obtain ⟨m, n, hmn, hst⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k : ℕ =>
      dfa.mtr dfa.start ((0 : Fin 3) :: List.replicate k 1)
  have hacc : wOf m m ∈ (Subshift.ofForbidden F).language ↔
      wOf n m ∈ (Subshift.ofForbidden F).language := by
    rw [← hdfa]
    simp only [Acceptor.mem_language, Acceptor.Accepts, FLTS.mtr] at hst ⊢
    simp only [wOf, List.append_assoc, ← List.cons_append, List.foldl_append, hst]
  refine (fun ⟨x, hx, h0⟩ =>
      Subshift.mem_ofForbidden.mp hx _ ⟨n, m, hmn.symm, rfl⟩ ⟨0, h0⟩)
    (Subshift.mem_language_iff.mp (hacc.mp (Subshift.mem_language_iff.mpr ?_)))
  let x : ℤ → Fin 3 := fun i =>
    if i = 0 ∨ i = 2 * m + 1 then 0
    else if 0 < i ∧ i ≤ m then 1
    else if m < i ∧ i ≤ 2 * m then 2 else 1
  have hx0 (i : ℤ) : x i = 0 ↔ i = 0 ∨ i = 2 * m + 1 := by
    dsimp only [x]
    split_ifs <;> tauto
  have hx : x ∈ Subshift.ofForbidden F := by
    rw [Subshift.mem_ofForbidden]
    rintro _ ⟨a, b, hab, rfl⟩ ⟨i, hi⟩
    have hget (k : ℕ) (hk : k < a + b + 2) :
        x (i + k) = if k = 0 then 0 else if k ≤ a then 1 else if k ≤ a + b then 2 else 0 := by
      have h1 := congrArg (fun l : List (Fin 3) => l[k]?) hi
      rw [List.getElem?_eq_getElem (by rw [length_block, hw_len]; exact hk),
        List.getElem?_eq_getElem (by rw [hw_len]; exact hk), getElem_block] at h1
      exact (Option.some.inj h1).trans (hw_get a b k hk)
    have hstart : i = 0 ∨ i = 2 * m + 1 := (hx0 i).mp (by simpa using hget 0 (by omega))
    have hend : i + (a + b + 1 : ℕ) = 0 ∨ i + (a + b + 1 : ℕ) = 2 * m + 1 :=
      (hx0 _).mp (by simpa [show ¬ (a + b + 1 ≤ a) by omega] using hget (a + b + 1) (by omega))
    have ⟨hi0, hsum⟩ : i = 0 ∧ a + b = 2 * m := by omega
    have hcmp := hget (min a m + 1) (by omega)
    simp only [hi0, zero_add, x] at hcmp
    split_ifs at hcmp <;> omega
  refine ⟨x, hx, List.ext_getElem (by simp) fun k hk₁ _ => ?_⟩
  rw [length_block, hw_len] at hk₁
  rw [getElem_block, zero_add, hw_get m m k hk₁]
  dsimp only [x]
  split_ifs <;> omega

end Cslib.SymbolicDynamics
