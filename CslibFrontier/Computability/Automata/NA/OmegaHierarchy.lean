/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Automata.Omega.BuchiHierarchyAndClosure
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Nondeterministic ω-Automata Acceptance Hierarchy, Co-Büchi Separation, and Lasso Emptiness

Extends `Cslib.Automata.NA` and `Cslib.ωLanguage.IsRegular` with the classical ω-automata
acceptance hierarchy, dual co-Büchi separation, sharp bounded-lasso emptiness, and computable
Boolean nonemptiness decision [Buchi1962, Thomas1990]:

1. **Acceptance conditions extending `Cslib.Automata.NA`:** `NA.GenBuchi` (with counting
   compilation `GenBuchi.toBuchi` forwarding computable `Decidable` instances), `NA.CoBuchi`
   (with `2 * |Q|` compilation `CoBuchi.toBuchi`), `NA.Parity`, `NA.Rabin`, and `NA.Streett`,
   complementing `NA.Buchi` and `NA.Muller`.
2. **Nondeterministic equivalence across the hierarchy:** `ωLanguage.IsRegular` coincides with
   finite-state acceptance by `NA.GenBuchi`, `NA.Parity`, `NA.Rabin`, `NA.Streett`, and
   `NA.Muller` (`IsRegular.iff_na_*`).
3. **Dual strict separation `NA.CoBuchi ⊊ DA.Buchi ⊆ NA.Buchi`:** `coBuchi_strict_separation`
   shows `{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is accepted by a 2-state
   `DA.Buchi`, yet by no finite-state `NA.CoBuchi` (dual to `IsRegular.not_da_buchi`).
4. **Sharp bounded-lasso emptiness and computable decision:** `NA.Buchi.nonempty_iff_bounded_lasso`
   (`|u| < |Q|`, `1 ≤ |v| ≤ |Q|`) and `NA.Buchi.decideNonempty` with exact soundness and
   completeness (`NA.Buchi.decideNonempty_eq_true_iff`).

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
-/

public section

open Filter Set Finset

namespace Cslib.ωSequence

/-- Infinite periodic repetition `v^ω` of a nonempty finite word `v`. -/
@[expose] def cycle {α : Type*} (v : List α) (hv : v ≠ []) : ωSequence α :=
  ⟨fun i => v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv))⟩

/-- Indexing into `ωSequence.cycle v hv` reduces modulo `v.length`. -/
@[simp] theorem get_cycle {α : Type*} (v : List α) (hv : v ≠ []) (i : ℕ) :
    cycle v hv i = v[i % v.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hv)) := rfl

/-- Over a finite type, an ω-sequence visits `F` infinitely often iff `ss.infOcc ∩ F` is
nonempty. -/
private theorem frequently_mem_iff_infOcc_inter {State : Type*} [Finite State]
    (ss : ωSequence State) (F : Set State) :
    (∃ᶠ k in atTop, ss k ∈ F) ↔ (ss.infOcc ∩ F).Nonempty := by
  rw [ωSequence.frequently_in_finite_type]
  exact ⟨fun ⟨q, hqF, hqinf⟩ => ⟨q, hqinf, hqF⟩, fun ⟨q, hqinf, hqF⟩ => ⟨q, hqF, hqinf⟩⟩

end Cslib.ωSequence

namespace Cslib.Automata.NA

open ωSequence ωLanguage ωAcceptor

private def buchiToOmega {State Symbol : Type*} (A : Buchi State Symbol) :
    Omega.BuchiAutomaton State Symbol where
  init := A.start
  step s a := {s' | A.Tr s a s'}
  accept := A.accept

private def omegaToBuchi {State Symbol : Type*} (A : Omega.BuchiAutomaton State Symbol) :
    Buchi State Symbol where
  Tr s a s' := s' ∈ A.step s a
  start := A.init
  accept := A.accept

private theorem mem_language_buchi_iff_omega {State Symbol : Type*}
    (A : Buchi State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language A ↔ xs.get ∈ (buchiToOmega A).omegaLang :=
  ⟨fun ⟨ss, ⟨h0, hstep⟩, hinf⟩ => ⟨ss.get, ⟨h0, hstep⟩, frequently_atTop.mp hinf⟩,
    fun ⟨r, ⟨h0, hstep⟩, hinf⟩ => ⟨⟨r⟩, ⟨h0, hstep⟩, frequently_atTop.mpr hinf⟩⟩

/-! ### Part 1: Generalized Büchi, co-Büchi, parity, Rabin, and Streett automata -/

/-- Nondeterministic generalized Büchi automaton (NGBA) with acceptance family
`accept : Index → Set State`. -/
structure GenBuchi (State Index Symbol : Type*) extends NA State Symbol where
  /-- Indexed family of acceptance sets, each visited infinitely often by an accepting run. -/
  accept : Index → Set State

namespace GenBuchi

/-- An infinite run of a generalized Büchi automaton is accepting iff every acceptance set is
visited infinitely often. -/
@[simp]
instance {State Index Symbol : Type*} : ωAcceptor (GenBuchi State Index Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧ ∀ i : Index, ∃ᶠ k in atTop, ss k ∈ a.accept i

/-- Counting compilation of a `k`-condition NGBA into an equivalent NBA on `State × Fin (k + 1)`
(uniform across `k = 0` and `k ≥ 1`, computable when `G`'s fields are decidable)
[Thomas1990]. -/
@[expose] def toBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) : NA.Buchi (State × Fin (k + 1)) Symbol where
  Tr s a s' := G.Tr s.1 a s'.1 ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0
  start := {s | s.1 ∈ G.start ∧ s.2.val = 0}
  accept := {s | s.2.val = k}

instance instDecidableMemStartToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) [DecidablePred (· ∈ G.start)] :
    DecidablePred (· ∈ G.toBuchi.start) := fun s =>
  decidable_of_iff (s.1 ∈ G.start ∧ s.2.val = 0) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance instDecidableMemAcceptToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) :
    DecidablePred (· ∈ G.toBuchi.accept) := fun s =>
  decidable_of_iff (s.2.val = k) (by simp only [toBuchi, Set.mem_ofPred_eq])

instance instDecidableTrToBuchi {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) [∀ s a t, Decidable (G.Tr s a t)]
    [∀ i, DecidablePred (· ∈ G.accept i)] (s : State × Fin (k + 1)) (a : Symbol)
    (s' : State × Fin (k + 1)) : Decidable (G.toBuchi.Tr s a s') :=
  inferInstanceAs (Decidable (G.Tr s.1 a s'.1 ∧
    if h : s.2.val < k then
      (s.1 ∈ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val + 1) ∨
      (s.1 ∉ G.accept ⟨s.2.val, h⟩ ∧ s'.2.val = s.2.val)
    else s'.2.val = 0))

private def toOmega {State Index Symbol : Type*} (G : GenBuchi State Index Symbol) :
    Omega.GenBuchiAutomaton State Index Symbol where
  init := G.start
  step s a := {s' | G.Tr s a s'}
  accept := G.accept

/-- Exact equivalence of `GenBuchi.toBuchi` for every `k : ℕ` [Thomas1990]. -/
@[simp] theorem toBuchi_language_eq {State Symbol : Type*} {k : ℕ}
    (G : GenBuchi State (Fin k) Symbol) : language G.toBuchi = language G := by
  ext xs
  have h := congrArg (xs.get ∈ ·) G.toOmega.toBuchi_omegaLang
  refine (mem_language_buchi_iff_omega G.toBuchi xs).trans
    ((eq_iff_iff.mp h).trans ?_)
  exact ⟨fun ⟨r, h0, hstep, hinf⟩ => ⟨⟨r⟩, ⟨h0, hstep⟩, fun i => frequently_atTop.mpr (hinf i)⟩,
    fun ⟨ss, ⟨h0, hstep⟩, hinf⟩ => ⟨ss.get, h0, hstep, fun i => frequently_atTop.mp (hinf i)⟩⟩

end GenBuchi

/-- Nondeterministic co-Büchi automaton: accepts iff some run eventually stays in `safe`. -/
structure CoBuchi (State Symbol : Type*) extends NA State Symbol where
  /-- Safe state set within which an accepting run must eventually remain. -/
  safe : Set State

namespace CoBuchi

/-- An infinite run of a co-Büchi automaton is accepting iff it eventually stays in `safe`. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (CoBuchi State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧ ∀ᶠ k in atTop, ss k ∈ a.safe

/-- Compile a co-Büchi automaton on `State` to an equivalent NBA on `State × Bool`
(`2 * |Q|` states) [Thomas1990]. -/
@[expose] def toBuchi {State Symbol : Type*} (C : CoBuchi State Symbol) :
    NA.Buchi (State × Bool) Symbol where
  Tr s a s' := C.Tr s.1 a s'.1 ∧
    if s.2 = false then s'.2 = false ∨ s'.1 ∈ C.safe else s'.2 = true ∧ s'.1 ∈ C.safe
  start := {s | s.1 ∈ C.start ∧ (s.2 = false ∨ s.1 ∈ C.safe)}
  accept := {s | s.2 = true ∧ s.1 ∈ C.safe}

private def toOmega {State Symbol : Type*} (C : CoBuchi State Symbol) :
    Omega.CoBuchiAutomaton State Symbol where
  init := C.start
  step s a := {s' | C.Tr s a s'}
  safe := C.safe

private theorem mem_language_iff_omega {State Symbol : Type*}
    (C : CoBuchi State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language C ↔ xs.get ∈ C.toOmega.omegaLang :=
  ⟨fun ⟨ss, ⟨h0, hstep⟩, hsafe⟩ => ⟨ss.get, h0, hstep, eventually_atTop.mp hsafe⟩,
    fun ⟨r, h0, hstep, hsafe⟩ => ⟨⟨r⟩, ⟨h0, hstep⟩, eventually_atTop.mpr hsafe⟩⟩

/-- `C.toBuchi` accepts the exact ω-language of `C` [Thomas1990]. -/
@[simp] theorem toBuchi_language_eq {State Symbol : Type*} (C : CoBuchi State Symbol) :
    language C.toBuchi = language C := by
  ext xs
  have h := congrArg (xs.get ∈ ·) C.toOmega.toBuchi_omegaLang
  exact (mem_language_buchi_iff_omega C.toBuchi xs).trans
    ((eq_iff_iff.mp h).trans (C.mem_language_iff_omega xs).symm)

end CoBuchi

/-- Nondeterministic max-parity automaton with priority map `prio : State → ℕ`. -/
structure Parity (State Symbol : Type*) extends NA State Symbol where
  /-- Priority of each state (accepts when the maximum infinitely-occurring priority is even). -/
  prio : State → ℕ

namespace Parity

/-- An infinite run of a max-parity automaton is accepting iff some even priority occurs
infinitely often and dominates all priorities eventually. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (Parity State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∃ p : ℕ, Even p ∧ (∃ᶠ k in atTop, a.prio (ss k) = p) ∧ (∀ᶠ k in atTop, a.prio (ss k) ≤ p)

private def toOmega {State Symbol : Type*} (P : Parity State Symbol) :
    Omega.ParityAutomaton State Symbol where
  init := P.start
  step s a := {s' | P.Tr s a s'}
  prio := P.prio

private def ofOmega {State Symbol : Type*} (P : Omega.ParityAutomaton State Symbol) :
    Parity State Symbol where
  Tr s a s' := s' ∈ P.step s a
  start := P.init
  prio := P.prio

private theorem mem_language_iff_omega {State Symbol : Type*}
    (P : Parity State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language P ↔ xs.get ∈ P.toOmega.omegaLang :=
  ⟨fun ⟨ss, ⟨h0, hstep⟩, p, hp, hinf, hle⟩ =>
      ⟨ss.get, h0, hstep, p, hp, frequently_atTop.mp hinf, eventually_atTop.mp hle⟩,
    fun ⟨r, h0, hstep, p, hp, hinf, hle⟩ =>
      ⟨⟨r⟩, ⟨h0, hstep⟩, p, hp, frequently_atTop.mpr hinf, eventually_atTop.mpr hle⟩⟩

end Parity

/-- Nondeterministic Rabin automaton with acceptance pairs `(fin, inf)`. -/
structure Rabin (State Symbol : Type*) extends NA State Symbol where
  /-- Rabin pairs `(fin, inf)`: accepts if some pair avoids `fin` eventually and visits `inf`
  infinitely often. -/
  pairs : List (Set State × Set State)

namespace Rabin

/-- An infinite run of a Rabin automaton is accepting iff some pair `(fin, inf)` avoids `fin`
eventually and visits `inf` infinitely often. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (Rabin State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∃ p ∈ a.pairs, (∀ᶠ k in atTop, ss k ∉ p.1) ∧ (∃ᶠ k in atTop, ss k ∈ p.2)

private def toOmega {State Symbol : Type*} (R : Rabin State Symbol) :
    Omega.RabinAutomaton State Symbol where
  init := R.start
  step s a := {s' | R.Tr s a s'}
  pairs := R.pairs

private def ofOmega {State Symbol : Type*} (R : Omega.RabinAutomaton State Symbol) :
    Rabin State Symbol where
  Tr s a s' := s' ∈ R.step s a
  start := R.init
  pairs := R.pairs

private theorem mem_language_iff_omega {State Symbol : Type*}
    (R : Rabin State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language R ↔ xs.get ∈ R.toOmega.omegaLang :=
  ⟨fun ⟨ss, ⟨h0, hstep⟩, p, hp, hfin, hinf⟩ =>
      ⟨ss.get, h0, hstep, p, hp,
        fun h => not_frequently.mpr hfin (frequently_atTop.mpr h), frequently_atTop.mp hinf⟩,
    fun ⟨r, h0, hstep, p, hp, hfin, hinf⟩ =>
      ⟨⟨r⟩, ⟨h0, hstep⟩, p, hp,
        not_frequently.mp fun h => hfin (frequently_atTop.mp h), frequently_atTop.mpr hinf⟩⟩

end Rabin

/-- Nondeterministic Streett automaton with fairness pairs `(req, grant)`. -/
structure Streett (State Symbol : Type*) extends NA State Symbol where
  /-- Streett pairs `(req, grant)`: every pair satisfies that visiting `req` infinitely often
  implies visiting `grant` infinitely often. -/
  pairs : List (Set State × Set State)

namespace Streett

/-- An infinite run of a Streett automaton is accepting iff every pair `(req, grant)` visits
`grant` infinitely often whenever it visits `req` infinitely often. -/
@[simp]
instance {State Symbol : Type*} : ωAcceptor (Streett State Symbol) Symbol where
  Accepts a xs := ∃ ss, a.Run xs ss ∧
    ∀ p ∈ a.pairs, (∃ᶠ k in atTop, ss k ∈ p.1) → (∃ᶠ k in atTop, ss k ∈ p.2)

private def toOmega {State Symbol : Type*} (S : Streett State Symbol) :
    Omega.StreettAutomaton State Symbol where
  init := S.start
  step s a := {s' | S.Tr s a s'}
  pairs := S.pairs

private def ofOmega {State Symbol : Type*} (S : Omega.StreettAutomaton State Symbol) :
    Streett State Symbol where
  Tr s a s' := s' ∈ S.step s a
  start := S.init
  pairs := S.pairs

private theorem mem_language_iff_omega {State Symbol : Type*}
    (S : Streett State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language S ↔ xs.get ∈ S.toOmega.omegaLang :=
  ⟨fun ⟨ss, ⟨h0, hstep⟩, hpair⟩ =>
      ⟨ss.get, h0, hstep,
        fun p hp h1 => frequently_atTop.mp (hpair p hp (frequently_atTop.mpr h1))⟩,
    fun ⟨r, h0, hstep, hpair⟩ =>
      ⟨⟨r⟩, ⟨h0, hstep⟩,
        fun p hp h1 => frequently_atTop.mpr (hpair p hp (frequently_atTop.mp h1))⟩⟩

end Streett

private def mullerToOmega {State Symbol : Type*} (M : Muller State Symbol) :
    Omega.MullerAutomaton State Symbol where
  init := M.start
  step s a := {s' | M.Tr s a s'}
  table := M.accept

private def omegaToMuller {State Symbol : Type*} (M : Omega.MullerAutomaton State Symbol) :
    Muller State Symbol where
  Tr s a s' := s' ∈ M.step s a
  start := M.init
  accept := M.table

private theorem mem_language_muller_iff_omega {State Symbol : Type*}
    (M : Muller State Symbol) (xs : ωSequence Symbol) :
    xs ∈ language M ↔ xs.get ∈ (mullerToOmega M).omegaLang := by
  have hinf : ∀ ss : ωSequence State, ss.infOcc = Omega.infSet ss.get := fun _ =>
    Set.ext fun _ => frequently_atTop
  exact ⟨fun ⟨ss, ⟨h0, hstep⟩, hacc⟩ => ⟨ss.get, h0, hstep, hinf ss ▸ hacc⟩,
    fun ⟨r, h0, hstep, hacc⟩ => ⟨⟨r⟩, ⟨h0, hstep⟩, (hinf ⟨r⟩).symm ▸ hacc⟩⟩

/-! ### Part 2: Sharp bounded-lasso emptiness and computable decision for `NA.Buchi` -/

private theorem exists_lt_map_eq {Q : Type*} [Fintype Q] {n : ℕ} (f : Fin n → Q)
    (hlt : Fintype.card Q < n) : ∃ a b : Fin n, a.val < b.val ∧ f a = f b := by
  have hcard : Fintype.card Q < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    exact hlt
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
  · exact ⟨i, j, h1, hfeq⟩
  · exact ⟨j, i, h2, hfeq.symm⟩

private theorem list_splice_getElem_lt {α : Type*} {l : List α} {a b k : ℕ}
    (ha : a ≤ l.length) (hka : k < a) (hk : k < (l.take a ++ l.drop b).length) :
    (l.take a ++ l.drop b)[k] = l[k]'(lt_of_lt_of_le hka ha) := by
  have hlt : k < (l.take a).length := by
    simp only [List.length_take]
    omega
  rw [List.getElem_append_left hlt, List.getElem_take]

private theorem list_splice_getElem_ge {α : Type*} {l : List α} {a b k : ℕ}
    (ha : a ≤ l.length) (hka : a ≤ k) (hk : k < (l.take a ++ l.drop b).length) :
    (l.take a ++ l.drop b)[k] =
      l[b + (k - a)]'(by
        simp only [List.length_append, List.length_take, List.length_drop] at hk
        omega) := by
  have ht : (l.take a).length = a := by
    simp only [List.length_take]
    omega
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1
  omega

private theorem execution_splice {State Symbol : Type*} {lts : LTS State Symbol}
    {q₀ qf : State} {u : List Symbol} {ss : List State} (hexec : lts.Execution q₀ u qf ss)
    {a b : ℕ} (hab : a < b) (hb : b ≤ u.length)
    (heq : ss[a]'(by have := hexec.length; omega) = ss[b]'(by have := hexec.length; omega)) :
    lts.Execution q₀ (u.take a ++ u.drop b) qf (ss.take a ++ ss.drop b) := by
  have hsslen : ss.length = u.length + 1 := hexec.length
  have hlen : (ss.take a ++ ss.drop b).length = (u.take a ++ u.drop b).length + 1 := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  refine LTS.Execution.mk hlen ?_ ?_ (fun k hk => ?_)
  · by_cases ha0 : 0 < a
    · rw [list_splice_getElem_lt (by omega) ha0]
      exact hexec.start
    · have ha : a = 0 := by omega
      subst ha
      simp only [List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
      exact heq.symm.trans hexec.start
  · have hlen_s : (ss.take a ++ ss.drop b).length = a + (ss.length - b) := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    rw [list_splice_getElem_ge (by omega) (by omega)]
    have hidx : b + ((ss.take a ++ ss.drop b).length - 1 - a) = ss.length - 1 := by omega
    simp only [hidx, hexec.last]
  · by_cases hk1 : k < a
    · rw [list_splice_getElem_lt (by omega) hk1, list_splice_getElem_lt (by omega) hk1]
      have hs1 : (ss.take a ++ ss.drop b)[k + 1]'(by omega) = ss[k + 1]'(by omega) := by
        by_cases hk2 : k + 1 < a
        · exact list_splice_getElem_lt (by omega) hk2 _
        · have hka : k + 1 = a := by omega
          rw [list_splice_getElem_ge (by omega) (by omega)]
          simp only [hka, Nat.sub_self, Nat.add_zero, heq]
      rw [hs1]
      exact hexec.trans k (by omega)
    · have hkb : b + (k - a) < u.length := by
        simp only [List.length_append, List.length_take, List.length_drop] at hk
        omega
      rw [list_splice_getElem_ge (by omega) (by omega),
        list_splice_getElem_ge (by omega) (by omega),
        list_splice_getElem_ge (by omega) (by omega)]
      have hsub : b + (k + 1 - a) = b + (k - a) + 1 := by omega
      simp only [hsub]
      exact hexec.trans (b + (k - a)) hkb

private theorem exists_short_mTr {State Symbol : Type*} [Fintype State]
    (lts : LTS State Symbol) {q₀ qf : State} {u : List Symbol} (h : lts.MTr q₀ u qf) :
    ∃ u' : List Symbol, u'.length < Fintype.card State ∧ lts.MTr q₀ u' qf := by
  classical
  have hex : ∃ n : ℕ, ∃ u' : List Symbol, u'.length = n ∧ lts.MTr q₀ u' qf := ⟨u.length, u, rfl, h⟩
  obtain ⟨u', hu'len, hu'mTr⟩ := Nat.find_spec hex
  refine ⟨u', ?_, hu'mTr⟩
  by_contra hge
  obtain ⟨ss, hexec⟩ := LTS.Execution.of_mTr hu'mTr
  let f : Fin (u'.length + 1) → State := fun i => ss[i.val]'(by have := hexec.length; omega)
  obtain ⟨a, b, hab, hrab⟩ := exists_lt_map_eq f (by omega)
  have hb : b.val ≤ u'.length := Nat.lt_succ_iff.mp b.isLt
  have hu''len : (u'.take a.val ++ u'.drop b.val).length < Nat.find hex := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  exact Nat.find_min hex hu''len
    ⟨u'.take a.val ++ u'.drop b.val, rfl, (execution_splice hexec hab hb hrab).to_mTr⟩

private theorem lasso_step_of_exec {State Symbol : Type*} (A : Buchi State Symbol)
    {q₀ qf : State} {u v : List Symbol} (hv : v ≠ [])
    {sU sV : List State} (hU : A.Execution q₀ u qf sU) (hV : A.Execution qf v qf sV) (k : ℕ) :
    let hvpos : 0 < v.length := List.length_pos_iff.mpr hv
    let r : ωSequence State := ⟨fun n =>
      if h : n < u.length then sU[n]'(by have := hU.length; omega)
      else sV[(n - u.length) % v.length]'(by
        have := hV.length
        have := Nat.mod_lt (n - u.length) hvpos
        omega)⟩
    A.Tr (r k) ((u ++ω ωSequence.cycle v hv) k) (r (k + 1)) := by
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  dsimp only
  by_cases hk : k < u.length
  · rw [ωSequence.get_append_left k u (ωSequence.cycle v hv) hk]
    by_cases hk1 : k + 1 < u.length
    · simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
      exact hU.trans k hk
    · have hku : k + 1 = u.length := by omega
      simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
      simp only [hku, Nat.sub_self, Nat.zero_mod, hV.start]
      have ht := hU.trans k hk
      simpa only [hku, hU.last'] using ht
  · have hk1 : ¬ k + 1 < u.length := by omega
    rw [ωSequence.get_append_right' (not_lt.mp hk), ωSequence.get_cycle]
    simp only [ωSequence.get_fun, hk, hk1, ↓reduceDIte]
    let d := (k - u.length) % v.length
    have hd : d < v.length := Nat.mod_lt _ hvpos
    have hmod : (k + 1 - u.length) % v.length = (d + 1) % v.length := by
      have heq : k + 1 - u.length = (k - u.length) + 1 := by omega
      rw [heq]
      simp only [d, Nat.mod_add_mod]
    simp only [hmod]
    by_cases hd1 : d + 1 < v.length
    · simp only [Nat.mod_eq_of_lt hd1]
      exact hV.trans d hd
    · have hdlen : d + 1 = v.length := by omega
      simp only [hdlen, Nat.mod_self, hV.start]
      have hs := hV.trans d hd
      simpa only [hdlen, hV.last'] using hs

private theorem lasso_mem_of_mTr {State Symbol : Type*} (A : Buchi State Symbol)
    {q₀ qf : State} (hq₀ : q₀ ∈ A.start) (hqf : qf ∈ A.accept)
    {u v : List Symbol} (hv : v ≠ []) (hu : A.MTr q₀ u qf) (hvMTr : A.MTr qf v qf) :
    u ++ω ωSequence.cycle v hv ∈ language A := by
  obtain ⟨sU, hU⟩ := LTS.Execution.of_mTr hu
  obtain ⟨sV, hV⟩ := LTS.Execution.of_mTr hvMTr
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let r : ωSequence State := ⟨fun k =>
    if hk : k < u.length then sU[k]'(by have := hU.length; omega)
    else sV[(k - u.length) % v.length]'(by
      have := hV.length
      have := Nat.mod_lt (k - u.length) hvpos
      omega)⟩
  refine ⟨r, ⟨?_, lasso_step_of_exec A hv hU hV⟩, ?_⟩
  · by_cases h0 : 0 < u.length
    · simp only [r, ωSequence.get_fun, h0, ↓reduceDIte, hU.start]
      exact hq₀
    · have hu0 : u.length = 0 := by omega
      simp only [r, ωSequence.get_fun, hu0, lt_irrefl, ↓reduceDIte, Nat.sub_zero, Nat.zero_mod,
        hV.start]
      have hnil : u = [] := List.eq_nil_of_length_eq_zero hu0
      exact (LTS.MTr.nil_eq A.toLTS (hnil ▸ hu)) ▸ hq₀
  · rw [frequently_atTop]
    intro N
    have hmul : N ≤ N * v.length := Nat.le_mul_of_pos_right N hvpos
    refine ⟨u.length + N * v.length, by omega, ?_⟩
    have hnot : ¬ u.length + N * v.length < u.length := by omega
    simp only [r, ωSequence.get_fun, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_mod_left,
      hV.start]
    exact hqf

private theorem exists_lasso_mTr_of_nonempty {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) (h : (language A).toSet.Nonempty) :
    ∃ (q₀ qf : State) (u v : List Symbol), q₀ ∈ A.start ∧ qf ∈ A.accept ∧ v ≠ [] ∧
      u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
      A.MTr q₀ u qf ∧ A.MTr qf v qf := by
  obtain ⟨xs, ss, ⟨h0, hstep⟩, hinf⟩ := h
  obtain ⟨qf, hqinf, hqf⟩ := (frequently_mem_iff_infOcc_inter ss A.accept).mp hinf
  obtain ⟨i₁, _, hi₁⟩ := frequently_atTop.mp hqinf 0
  obtain ⟨i₂, hi₂ge, hi₂⟩ := frequently_atTop.mp hqinf (i₁ + 1)
  have hu₀ : A.MTr (ss 0) (xs.extract 0 i₁) qf := hi₁ ▸ hstep.extract_mTr (Nat.zero_le i₁)
  obtain ⟨u, hulen, huMTr⟩ := exists_short_mTr A.toLTS hu₀
  have hv₁₀ : A.MTr (ss (i₁ + 1)) (xs.extract (i₁ + 1) i₂) qf := hi₂ ▸ hstep.extract_mTr hi₂ge
  obtain ⟨v₁, hv₁len, hv₁MTr⟩ := exists_short_mTr A.toLTS hv₁₀
  refine ⟨ss 0, qf, u, xs i₁ :: v₁, h0, hqf, List.cons_ne_nil _ _, hulen, ?_, huMTr, ?_⟩
  · simp only [List.length_cons]; omega
  · exact LTS.MTr.stepL (hi₁ ▸ hstep i₁) hv₁MTr

namespace Buchi

/-- Sharp bounded-lasso emptiness theorem: a finite-state NBA is nonempty iff it accepts a lasso
word `u ++ω v^ω` with `|u| < |Q|` and `1 ≤ |v| ≤ |Q|` [Buchi1962, Thomas1990]. -/
theorem nonempty_iff_bounded_lasso {State Symbol : Type*} [Fintype State]
    (A : Buchi State Symbol) :
    (language A).toSet.Nonempty ↔
      ∃ (u v : List Symbol) (hv : v ≠ []),
        u.length < Fintype.card State ∧ v.length ≤ Fintype.card State ∧
        u ++ω ωSequence.cycle v hv ∈ language A := by
  constructor
  · intro hne
    obtain ⟨q₀, qf, u, v, hq₀, hqf, hv, hulen, hvlen, huMTr, hvMTr⟩ :=
      exists_lasso_mTr_of_nonempty A hne
    exact ⟨u, v, hv, hulen, hvlen, lasso_mem_of_mTr A hq₀ hqf hv huMTr hvMTr⟩
  · rintro ⟨u, v, hv, _, _, hmem⟩
    exact ⟨u ++ω ωSequence.cycle v hv, hmem⟩

/-- Computable Boolean lasso-emptiness decision procedure for a finite NBA
[Buchi1962, Thomas1990]. -/
@[expose] def decideNonempty {State Symbol : Type*} [Fintype State] [DecidableEq State]
    [Fintype Symbol] (A : Buchi State Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] : Bool :=
  let step : Finset State → Finset State :=
    fun R => R ∪ univ.filter fun q' => ∃ q ∈ R, ∃ a : Symbol, A.Tr q a q'
  let initR := step^[Fintype.card State] (univ.filter (· ∈ A.start))
  decide <| ∃ qf ∈ initR, qf ∈ A.accept ∧
    qf ∈ step^[Fintype.card State] (univ.filter fun q₁ => ∃ a : Symbol, A.Tr qf a q₁)

/-- Exact soundness and completeness of `NA.Buchi.decideNonempty` [Buchi1962, Thomas1990]. -/
theorem decideNonempty_eq_true_iff {State Symbol : Type*} [Fintype State] [DecidableEq State]
    [Fintype Symbol] (A : Buchi State Symbol) [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] [∀ s a t, Decidable (A.Tr s a t)] :
    A.decideNonempty = true ↔ (language A).toSet.Nonempty := by
  let _ : DecidablePred (· ∈ (buchiToOmega A).init) :=
    fun s => decidable_of_iff (s ∈ A.start) Iff.rfl
  let _ : DecidablePred (· ∈ (buchiToOmega A).accept) :=
    fun s => decidable_of_iff (s ∈ A.accept) Iff.rfl
  let _ : ∀ q a, DecidablePred (· ∈ (buchiToOmega A).step q a) :=
    fun q a q' => decidable_of_iff (A.Tr q a q') Iff.rfl
  have hfilt : ∀ (p q : State → Prop) [DecidablePred p] [DecidablePred q],
      (∀ s, p s ↔ q s) → univ.filter p = univ.filter q := fun _ _ _ _ hpq =>
    Finset.ext fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpq s]
  have hreach : ∀ (m : ℕ) (S : Finset State),
      (fun R => R ∪ univ.filter fun q' => ∃ q ∈ R, ∃ a : Symbol, A.Tr q a q')^[m] S =
        (buchiToOmega A).reachIn m S := by
    intro m S
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact congrArg ((buchiToOmega A).reachIn m S ∪ ·) (hfilt _ _ fun _ => Iff.rfl)
  have hiff : A.decideNonempty = true ↔ (buchiToOmega A).decideNonempty = true := by
    simp only [decideNonempty, Omega.BuchiAutomaton.decideNonempty, hreach, decide_eq_true_eq]
    rw [hfilt (· ∈ A.start) (· ∈ (buchiToOmega A).init) (fun _ => Iff.rfl)]
    refine exists_congr fun qf => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [hfilt (fun q₁ => ∃ a : Symbol, A.Tr qf a q₁)
      (fun q₁ => ∃ a : Symbol, q₁ ∈ (buchiToOmega A).step qf a) (fun _ => Iff.rfl)]
  rw [hiff, Omega.BuchiAutomaton.decideNonempty_eq_true_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨⟨w⟩, (mem_language_buchi_iff_omega A ⟨w⟩).mpr hw⟩,
    fun ⟨xs, hxs⟩ => ⟨xs.get, (mem_language_buchi_iff_omega A xs).mp hxs⟩⟩

end Buchi

end Cslib.Automata.NA

namespace Cslib.ωLanguage

open ωSequence Automata ωAcceptor

/-! ### Part 3: Nondeterministic ω-automata equivalence and co-Büchi separation -/

private theorem isRegular_iff_omega {Symbol : Type*} (p : ωLanguage Symbol) :
    p.IsRegular ↔ Omega.IsOmegaRegular {w | (⟨w⟩ : ωSequence Symbol) ∈ p} := by
  constructor
  · rintro ⟨State, _, A, rfl⟩
    have : Fintype State := Fintype.ofFinite State
    exact ⟨State, inferInstance, NA.buchiToOmega A,
      Set.ext fun w => (NA.mem_language_buchi_iff_omega A ⟨w⟩).symm⟩
  · rintro ⟨Q, _, A, hA⟩
    refine ⟨Q, inferInstance, NA.omegaToBuchi A, ?_⟩
    ext xs
    exact (NA.mem_language_buchi_iff_omega (NA.omegaToBuchi A) xs).trans
      (eq_iff_iff.mp (congrArg (xs.get ∈ ·) hA))

private theorem isRegular_iff_exists_of_omega {Symbol : Type*} {p : ωLanguage Symbol}
    {Aut : Type → Type*} {OAut : Type → Type*}
    {lang : ∀ {Q : Type}, Aut Q → ωLanguage Symbol}
    {olang : ∀ {Q : Type}, OAut Q → Omega.OmegaLang Symbol}
    (toO : ∀ {Q : Type}, Aut Q → OAut Q) (ofO : ∀ {Q : Type}, OAut Q → Aut Q)
    (hiff : ∀ {Q : Type} (A : Aut Q) (xs : ωSequence Symbol),
      xs ∈ lang A ↔ xs.get ∈ olang (toO A))
    (hof : ∀ {Q : Type} (A : OAut Q), toO (ofO A) = A)
    (heq : Omega.IsOmegaRegular {w | (⟨w⟩ : ωSequence Symbol) ∈ p} ↔
      ∃ (Q : Type) (_ : Fintype Q) (A : OAut Q), olang A = {w | (⟨w⟩ : ωSequence Symbol) ∈ p}) :
    p.IsRegular ↔ ∃ (State : Type) (_ : Finite State) (na : Aut State), lang na = p := by
  rw [isRegular_iff_omega, heq]
  constructor
  · rintro ⟨Q, _, A, hA⟩
    refine ⟨Q, inferInstance, ofO A, ?_⟩
    ext xs
    refine (hiff (ofO A) xs).trans ?_
    rw [hof A]
    exact eq_iff_iff.mp (congrArg (xs.get ∈ ·) hA)
  · rintro ⟨Q, _, A, hA⟩
    have : Fintype Q := Fintype.ofFinite Q
    refine ⟨Q, inferInstance, toO A, Set.ext fun w => ?_⟩
    exact (hiff A ⟨w⟩).symm.trans (eq_iff_iff.mp (congrArg ((⟨w⟩ : ωSequence Symbol) ∈ ·) hA))

/-- An ω-language is ω-regular iff it is accepted by a finite-state generalized Büchi automaton
[Thomas1990]. -/
theorem IsRegular.iff_na_genBuchi {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (k : ℕ) (na : NA.GenBuchi State (Fin k) Symbol),
        language na = p := by
  constructor
  · rintro ⟨State, hfin, A, rfl⟩
    refine ⟨State, hfin, 1, ⟨A.toNA, fun _ => A.accept⟩, ?_⟩
    ext xs
    change (∃ ss, A.Run xs ss ∧ ∀ _ : Fin 1, ∃ᶠ k in atTop, ss k ∈ A.accept) ↔
      (∃ ss, A.Run xs ss ∧ ∃ᶠ k in atTop, ss k ∈ A.accept)
    simp only [Fin.forall_fin_one]
  · rintro ⟨State, hfin, k, G, rfl⟩
    exact ⟨State × Fin (k + 1), inferInstance, G.toBuchi, NA.GenBuchi.toBuchi_language_eq G⟩

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic max-parity
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_parity {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Parity State Symbol), language na = p :=
  isRegular_iff_exists_of_omega NA.Parity.toOmega NA.Parity.ofOmega
    NA.Parity.mem_language_iff_omega (fun _ => rfl) (Omega.omegaAutomata_hierarchy_equiv _).1

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Rabin
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_rabin {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Rabin State Symbol), language na = p :=
  isRegular_iff_exists_of_omega NA.Rabin.toOmega NA.Rabin.ofOmega
    NA.Rabin.mem_language_iff_omega (fun _ => rfl) (Omega.omegaAutomata_hierarchy_equiv _).2.1

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Streett
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_streett {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Streett State Symbol), language na = p :=
  isRegular_iff_exists_of_omega NA.Streett.toOmega NA.Streett.ofOmega
    NA.Streett.mem_language_iff_omega (fun _ => rfl) (Omega.omegaAutomata_hierarchy_equiv _).2.2.1

/-- An ω-language is ω-regular iff it is accepted by a finite-state nondeterministic Muller
automaton [Thomas1990]. -/
theorem IsRegular.iff_na_muller {Symbol : Type*} {p : ωLanguage Symbol} :
    p.IsRegular ↔
      ∃ (State : Type) (_ : Finite State) (na : NA.Muller State Symbol), language na = p :=
  isRegular_iff_exists_of_omega NA.mullerToOmega NA.omegaToMuller
    NA.mem_language_muller_iff_omega (fun _ => rfl) (Omega.omegaAutomata_hierarchy_equiv _).2.2.2

/-- Dual strict separation `NA.CoBuchi ⊊ DA.Buchi ⊆ NA.Buchi`:
`{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}` is accepted by a 2-state deterministic
Büchi automaton, yet by no finite-state nondeterministic co-Büchi automaton (dual to
`IsRegular.not_da_buchi`) [Thomas1990]. -/
theorem coBuchi_strict_separation :
    (∃ D : DA.Buchi Bool Bool, language D = ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩) ∧
    ∀ (State : Type*) [Finite State] (C : NA.CoBuchi State Bool),
      language C ≠ ⟨{xs | ∃ᶠ k in atTop, xs k = true}⟩ := by
  constructor
  · refine ⟨{ tr := fun _ a => a, start := false, accept := {q | q = true} }, ?_⟩
    ext xs
    change (∃ᶠ k in atTop, (DA.run _ xs k) = true) ↔ ∃ᶠ k in atTop, xs k = true
    simp only [frequently_atTop]
    constructor
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf (N + 1)
      cases k with
      | zero => omega
      | succ k => exact ⟨k, by omega, hktrue⟩
    · intro hinf N
      obtain ⟨k, hk, hktrue⟩ := hinf N
      exact ⟨k + 1, by omega, hktrue⟩
  · intro State _ C hC
    have : Fintype State := Fintype.ofFinite State
    refine Omega.coBuchi_strict_separation.2 State C.toOmega (Set.ext fun w => ?_)
    have h := eq_iff_iff.mp (congrArg ((⟨w⟩ : ωSequence Bool) ∈ ·) hC)
    exact (C.mem_language_iff_omega ⟨w⟩).symm.trans (h.trans frequently_atTop)

end Cslib.ωLanguage
