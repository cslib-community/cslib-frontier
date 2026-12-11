/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.ShortWords

/-!
# Additive random-access `KT` complexity on `Turing.MultiTapeMachine`

Defines Allender–Buhrman–Koucký–van Melkebeek–Ronneburger (2006) additive random-access
time-bounded Kolmogorov complexity `KT_U` (`ktComplexity`), its arbitrary side-oracle extension
(`ktComplexityWithSideOracle`), raw-oracle linear-time single-work-tape universality
(`IsRawLinearUniversal`), and the decision problem `MKTP.language` directly on the repository's
canonical `Turing.MultiTapeMachine` over the binary alphabet `Bool` — with **no** new Turing
machine type.

## Conventions

* Single-oracle machines have type `Turing.MultiTapeMachine k Bool State Unit Id`: deterministic,
  binary alphabet, with one erasing append-only oracle channel `Unit` (`Config.step` appends at
  most one bit per step; `Config.receive` clears `queryBuffer` and resets `answerPos := 0`).
* Side-oracle machines have type `Turing.MultiTapeMachine k Bool State Bool Id`: channel `false`
  queries the description `d`, and channel `true` queries an arbitrary external oracle
  `O : List Bool → List Bool` without touching or clearing channel `false`.
* Inputs are encoded in canonical little-endian binary via `Turing.MultiTapeTM.encNat`
  (`Nat.bits`). Query buffers are decoded in little-endian binary via the canonical
  `Turing.MultiTapeTM.ofBits` (`descOracle d q` returns `[d[p]]` for `p = ofBits q < d.length`,
  and `[]` representing `⊥` out of range).
* Target outputs for `x : List Bool` are `(x[i]?).toList` for every `0 ≤ i ≤ x.length` (`[x[i]]`
  on `i < x.length`, and `[]` representing `⊥` at `i = x.length`).
* `MKTP.enc` pairs `word : List Bool` (`encBits`) with `threshold : ℕ` encoded in little-endian
  **binary** (`encNat`); since `language U` caps `threshold ≤ word.length`, this is
  polynomial-time equivalent to unary threshold encoding.

## Main definitions

* `Cslib.Kolmogorov.MKTP.stepOracle`, `Cslib.Kolmogorov.MKTP.runOracle`: deterministic execution of
  `Turing.MultiTapeMachine` against a pure oracle handler.
* `Cslib.Kolmogorov.MKTP.descOracle`, `Cslib.Kolmogorov.MKTP.sideHandler`: random-access
  description oracle and two-channel side-oracle handler.
* `Cslib.Kolmogorov.MKTP.ktComplexity`, `Cslib.Kolmogorov.MKTP.ktComplexityWithSideOracle`:
  additive random-access time-bounded Kolmogorov complexity in `ℕ∞`.
* `Cslib.Kolmogorov.MKTP.IsRawLinearUniversal`: raw-oracle linear-time universality over
  `1`-work-tape single-oracle machines.
* `Cslib.Kolmogorov.MKTP.directCopyMachine`: `0`-work-tape machine forwarding `encNat i` directly
  to `descOracle`.
* `Cslib.Kolmogorov.MKTP.Instance`, `Cslib.Kolmogorov.MKTP.enc`, `Cslib.Kolmogorov.MKTP.language`:
  instances, binary-threshold encoding, and decision language for `MKTP_U`.

## Main results

* `Cslib.Kolmogorov.MKTP.ktComplexity_le_natCast_iff`,
  `Cslib.Kolmogorov.MKTP.ktComplexityWithSideOracle_le_natCast_iff`: witness characterizations of
  finite `KT` bounds.
* `Cslib.Kolmogorov.MKTP.encard_setOf_length_eq_ktComplexity_le_le`,
  `Cslib.Kolmogorov.MKTP.exists_length_eq_le_ktComplexity`: counting and incompressibility bounds
  (`≤ 2 ^ (s + 1) - 1` strings of length `n` have `KT_U ≤ s`; every length `n` has a string with
  `KT_U(x) ≥ n`).
* `Cslib.Kolmogorov.MKTP.ktComplexity_directCopyMachine_le`: finite upper bound
  `KT_{directCopyMachine}(x) ≤ |x| + |x|.size + 2` for every binary string `x`.
* `Cslib.Kolmogorov.MKTP.ktComplexity_le_of_isRawLinearUniversal`,
  `Cslib.Kolmogorov.MKTP.exists_isRawLinearUniversal`: universality upper bound and non-vacuity
  witness for `IsRawLinearUniversal`.

## Scope notes

* **Raw unshifted oracle convention (incomparable with standard ABKMR shifted universality):**
  `IsRawLinearUniversal` requires `U` on `descOracle (eM ++ w)` to simulate `M` on the **same raw
  unshifted** oracle `descOracle (eM ++ w)`, rather than the standard ABKMR shifted convention
  where `U` on `eM ++ w` simulates `M` on `descOracle w`. Because subtracting `|eM|` online from
  a streamed little-endian query on a single work tape cannot be performed in finite state, a
  standard shifted 1-work-tape universal machine does not automatically satisfy
  `IsRawLinearUniversal`; the two universality predicates are therefore **incomparable** as
  hardness premises.
* **Omitted `Finite State` constraint on `U`:** Unlike `Turing.MultiTapeTM.ComputableInO` and
  `NP` membership predicates, `IsRawLinearUniversal` imposes no `Finite State` hypothesis on `U`
  itself. When used as a hardness premise this leaves `State` unrestricted, while upper bounds
  (such as `MKTP ∈ NP`) and concrete finite-state universal-machine witnesses must supply
  `Finite State` (or `Fintype State`) separately.
* **1-work-tape strictly linear overhead:** `IsRawLinearUniversal` quantifies over deterministic
  binary `1`-work-tape oracle machines `Turing.MultiTapeMachine 1 Bool QM Unit Id` with strictly
  linear overhead `CM * T + CM` (excluding coarse `O(T log T)` simulators and multi-tape
  `k ≥ 2` overhead).

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, and D. Ronneburger, *Power from random
  strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Cslib.Kolmogorov.MKTP

open Turing Turing.MultiTapeTM

/-! ### Deterministic execution of `Turing.MultiTapeMachine` with pure oracles -/

/-- One deterministic step of `U : Turing.MultiTapeMachine k Bool State Oracle Id` with pure
oracle handler `handler`. Halted configurations (`state = none`) stay put. -/
def stepOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool}
    (cfg : MultiTapeMachine.Config k Bool State Oracle input) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  match cfg.tapes.state with
  | none => cfg
  | some s =>
    match U.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
    | .step action qSym aMove => cfg.step action qSym aMove
    | .query o next => cfg.receive o next (handler o (cfg.channels o).queryBuffer)

/-- Execute `t` deterministic steps of `U` starting from `U.initialConfig input`. -/
def runOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (input : List Bool) (t : ℕ) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  (stepOracle U handler)^[t] (U.initialConfig input)

/-- A halted configuration is preserved by any number of additional `stepOracle` steps. -/
theorem stepOracle_iterate_of_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool} {cfg : MultiTapeMachine.Config k Bool State Oracle input}
    (h : cfg.tapes.state = none) (m : ℕ) :
    (stepOracle U handler)^[m] cfg = cfg := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, stepOracle, h]

/-- If `U` halts at step `t` with output `out`, it remains halted with `out` at every `t' ≥ t`. -/
theorem runOracle_mono_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (hState : (runOracle U handler input t).tapes.state = none)
    (hOut : (runOracle U handler input t).tapes.output = out) :
    (runOracle U handler input t').tapes.state = none ∧
      (runOracle U handler input t').tapes.output = out := by
  have heq : runOracle U handler input t' = runOracle U handler input t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [runOracle, Nat.add_comm t m, Function.iterate_add_apply]
    exact stepOracle_iterate_of_halted U handler hState m
  rw [heq]
  exact ⟨hState, hOut⟩

/-- Random-access oracle for a description string `d : List Bool`: replies `[d[p]]` for
`p = ofBits q < d.length`, and `[]` (`⊥`) when `p ≥ d.length`. -/
def descOracle (d : List Bool) (q : List Bool) : List Bool :=
  (d[ofBits q]?).toList

/-- Combined oracle for a two-channel side-oracle machine: channel `false` serves `d`, and
channel `true` serves an arbitrary external oracle `side`. -/
def sideHandler (d : List Bool) (side : List Bool → List Bool) : Bool → List Bool → List Bool
  | false => descOracle d
  | true => side

/-- Predicate that `U` halts within `t` steps on input `encNat i` outputting `out`. -/
def HaltsWithWithin {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (i : ℕ) (out : List Bool) (t : ℕ) : Prop :=
  let cfg := runOracle U handler (encNat i) t
  cfg.tapes.state = none ∧ cfg.tapes.output = out

/-- Halting with output `out` within `t` steps is monotone in the step budget `t`. -/
theorem HaltsWithWithin.mono {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    {U : MultiTapeMachine k Bool State Oracle Id}
    {handler : Oracle → List Bool → List Bool}
    {i : ℕ} {out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (h : HaltsWithWithin U handler i out t) :
    HaltsWithWithin U handler i out t' :=
  runOracle_mono_halted U handler hle h.1 h.2

/-! ### ABKMR (2006) `KT` complexity, counting bounds, and direct-copy upper bound -/

/-- Additive random-access time-bounded Kolmogorov complexity `KT_U(x) ∈ ℕ∞` on canonical
`Turing.MultiTapeMachine` (`[AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]`):
$$\mathrm{KT}_U(x) := \min\{|d| + t \mid \forall i \le |x|,\ U^d(\mathrm{encNat}\ i)
\text{ halts in } \le t \text{ steps with output } (x[i]?).\mathrm{toList}\}.$$ -/
noncomputable def ktComplexity {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) : ℕ∞ :=
  sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ),
    c = ((d.length + t : ℕ) : ℕ∞) ∧
    ∀ i ≤ x.length, HaltsWithWithin U (fun _ => descOracle d) i (x[i]?).toList t }

/-- Side-oracle additive random-access `KT` complexity for an arbitrary two-channel
`Turing.MultiTapeMachine k Bool State Bool Id` and arbitrary external oracle
`side : List Bool → List Bool`. -/
noncomputable def ktComplexityWithSideOracle {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) : ℕ∞ :=
  sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ),
    c = ((d.length + t : ℕ) : ℕ∞) ∧
    ∀ i ≤ x.length, HaltsWithWithin U (sideHandler d side) i (x[i]?).toList t }

private theorem kt_sInf_le_natCast_iff {P : List Bool → ℕ → Prop} {s : ℕ} :
    sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } ≤
      (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ), d.length + t ≤ s ∧ P d t := by
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤
        sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } := by
      refine le_sInf ?_
      rintro _ ⟨d, t, rfl, h⟩
      have hlt : s < d.length + t := by
        by_contra hle'
        exact hnone d t (Nat.not_lt.mp hle') h
      exact_mod_cast hlt
    have hcontra : ((s + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := hge.trans hle
    have hnat : s + 1 ≤ s := by exact_mod_cast hcontra
    omega
  · rintro ⟨d, t, hns, h⟩
    have hmem : ((d.length + t : ℕ) : ℕ∞) ∈
        { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } :=
      ⟨d, t, rfl, h⟩
    exact (sInf_le hmem).trans (by exact_mod_cast hns)

/-- Witness characterization of finite `ktComplexity` bounds: `KT_U(x) ≤ s` iff there exist a
description `d` and step bound `t` with `|d| + t ≤ s` producing every bit `(x[i]?).toList`
(`0 ≤ i ≤ |x|`). -/
theorem ktComplexity_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) (s : ℕ) :
    ktComplexity U x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (fun _ => descOracle d) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

/-- Witness characterization of finite `ktComplexityWithSideOracle` bounds. -/
theorem ktComplexityWithSideOracle_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) (s : ℕ) :
    ktComplexityWithSideOracle U side x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (sideHandler d side) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

private def ktDecode {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n s : ℕ) (d : List Bool) : List Bool :=
  List.ofFn fun i : Fin n =>
    (runOracle U (fun _ => descOracle d) (encNat i.val) s).tapes.output.headD false

private theorem subset_image_shortWords_ktDecode {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexity U x ≤ (s : ℕ∞)} ⊆
      ((Cslib.BitString.shortWords s).image (ktDecode U n s) : Set (List Bool)) := by
  rintro x ⟨rfl, hkt⟩
  obtain ⟨d, t, hdt, hrun⟩ := (ktComplexity_le_natCast_iff U x s).mp hkt
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨d, Finset.mem_coe.mpr (Cslib.BitString.mem_shortWords.mpr (by omega)), ?_⟩
  refine List.ext_getElem (by simp [ktDecode]) fun i hi _ => ?_
  have hlt : i < x.length := by simpa [ktDecode] using hi
  have hout := ((hrun i hlt.le).mono (by omega : t ≤ s)).2
  simp only [ktDecode, List.getElem_ofFn, hout, List.getElem?_eq_getElem hlt,
    Option.toList_some, List.headD_cons]

/-- **Counting bound for `ktComplexity`:** at most `2 ^ (s + 1) - 1` binary strings of length `n`
satisfy `KT_U(x) ≤ s`, since every witness `(d, t)` with `|d| + t ≤ s` determines `x` from `d`
alone via monotonicity at step `s`. -/
theorem encard_setOf_length_eq_ktComplexity_le_le {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexity U x ≤ (s : ℕ∞)}.encard ≤
      ((2 ^ (s + 1) - 1 : ℕ) : ℕ∞) := by
  calc {x : List Bool | x.length = n ∧ ktComplexity U x ≤ (s : ℕ∞)}.encard
      ≤ (((Cslib.BitString.shortWords s).image (ktDecode U n s) : Set (List Bool))).encard :=
        Set.encard_le_encard (subset_image_shortWords_ktDecode U n s)
    _ = (((Cslib.BitString.shortWords s).image (ktDecode U n s)).card : ℕ∞) :=
        Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((Cslib.BitString.shortWords s).card : ℕ∞) :=
        Nat.cast_le.mpr Finset.card_image_le
    _ = ((2 ^ (s + 1) - 1 : ℕ) : ℕ∞) := by
        rw [Cslib.BitString.card_shortWords]

/-- **Incompressibility for `ktComplexity`:** for every deterministic oracle machine `U` and every
length `n`, there exists a binary string `x` of length `n` with `KT_U(x) ≥ n`. -/
theorem exists_length_eq_le_ktComplexity {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ ktComplexity U x := by
  cases n with
  | zero => exact ⟨[], rfl, bot_le⟩
  | succ m =>
    have hcard :
        ((Cslib.BitString.shortWords m).image (ktDecode U (m + 1) m)).card <
          (Cslib.BitString.wordsOfLength (m + 1)).card := by
      rw [Cslib.BitString.card_wordsOfLength]
      have h1 : ((Cslib.BitString.shortWords m).image (ktDecode U (m + 1) m)).card ≤
          2 ^ (m + 1) - 1 :=
        Finset.card_image_le.trans_eq (Cslib.BitString.card_shortWords m)
      have h2 : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
      omega
    obtain ⟨x, hx_mem, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hx_len : x.length = m + 1 := Cslib.BitString.mem_wordsOfLength.mp hx_mem
    refine ⟨x, hx_len, ?_⟩
    by_contra hlt
    have hle : ktComplexity U x ≤ (m : ℕ∞) := by
      rcases eq_or_ne (ktComplexity U x) ⊤ with htop | hne
      · simp [htop] at hlt
      · lift ktComplexity U x to ℕ using hne with c
        exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast lt_of_not_ge hlt)
    exact hx_not (Finset.mem_coe.mp (subset_image_shortWords_ktDecode U (m + 1) m ⟨hx_len, hle⟩))

/-- Direct random-access copy machine: streams input bits (`encNat i`) onto the oracle query
buffer until reaching the right blank, queries `descOracle`, emits the single returned bit (if
any), and halts. -/
def directCopyMachine : MultiTapeMachine 0 Bool Bool Unit Id where
  initial := false
  tr s inSym _ ansSym :=
    match s with
    | false =>
      match inSym with
      | some b =>
        .step { state := some false, inputTape := 1, workTapes := Fin.elim0, output := none }
          (fun _ => some b) (fun _ => 0)
      | none => .query () true
    | true =>
      .step { state := none, inputTape := 0, workTapes := Fin.elim0, output := ansSym () }
        (fun _ => none) (fun _ => 0)

private theorem directCopyMachine_scan (d input : List Bool) (k : ℕ) (hk : k ≤ input.length) :
    (stepOracle directCopyMachine (fun _ => descOracle d))^[k]
        (directCopyMachine.initialConfig input) =
      { tapes := Cfg.mk (some false) ⟨1 + k, by omega⟩ Fin.elim0 Fin.elim0 []
        channels := fun _ => ⟨input.take k, [], 0⟩ } := by
  induction k with
  | zero =>
    refine MultiTapeMachine.Config.ext (Cfg.ext_zero_tapes rfl rfl rfl) (funext fun _ => rfl)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk_lt : k < input.length := by omega
    have hsym : (Cfg.mk (k := 0) (State := Bool) (input := input)
        (some false) ⟨1 + k, by omega⟩ Fin.elim0 Fin.elim0 []).inputSymbol = some input[k] :=
      inputSymbolInner k rfl hk_lt
    simp only [stepOracle, directCopyMachine, hsym, MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext ?_ (funext fun _ => ?_)
    · refine Cfg.ext_zero_tapes rfl ?_ rfl
      simpa [Action.apply, Nat.add_assoc] using
        moveInputPos_pos_of_ne_right (⟨1 + k, by omega⟩ : Fin (input.length + 2)) (by simp; omega)
    · refine MultiTapeMachine.Channel.ext ?_ rfl (by simp)
      simp only [Option.toList_some, List.take_succ_eq_append_getElem hk_lt]

/-- **Direct-copy upper bound:** `directCopyMachine` recovers every string `x` from description `x`
in at most `x.length.size + 2` steps per query, so
`KT_{directCopyMachine}(x) ≤ |x| + |x|.size + 2`. -/
theorem ktComplexity_directCopyMachine_le (x : List Bool) :
    ktComplexity directCopyMachine x ≤ ((x.length + (x.length.size + 2) : ℕ) : ℕ∞) := by
  refine (ktComplexity_le_natCast_iff directCopyMachine x _).mpr ⟨x, x.length.size + 2, le_rfl, ?_⟩
  intro i hi
  have hlen : (encNat i).length ≤ x.length.size := by
    simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hi
  refine (HaltsWithWithin.mono (t := (encNat i).length + 2) (by omega) ?_)
  have hscan := directCopyMachine_scan x (encNat i) (encNat i).length le_rfl
  have hstep1 :
      runOracle directCopyMachine (fun _ => descOracle x) (encNat i) ((encNat i).length + 1) =
        { tapes := Cfg.mk (some true) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 []
          channels := fun _ => ⟨[], (x[i]?).toList, 0⟩ } := by
    rw [runOracle, Function.iterate_succ_apply', hscan]
    have hblank : (Cfg.mk (k := 0) (State := Bool) (input := encNat i)
        (some false) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp; omega))
    simp only [stepOracle, directCopyMachine, hblank, MultiTapeMachine.Config.receive,
      List.take_length, descOracle, ofBits_encNat]
    exact MultiTapeMachine.Config.ext (Cfg.ext_zero_tapes rfl rfl rfl)
      (funext fun u => by cases u; rfl)
  have hstep2 :
      runOracle directCopyMachine (fun _ => descOracle x) (encNat i) ((encNat i).length + 2) =
        { tapes := Cfg.mk none ⟨1 + (encNat i).length, by omega⟩
            Fin.elim0 Fin.elim0 (x[i]?).toList
          channels := fun _ => ⟨[], (x[i]?).toList, 0⟩ } := by
    rw [runOracle, Function.iterate_succ_apply', ← runOracle, hstep1]
    have hans : (MultiTapeMachine.Config.mk (k := 0) (State := Bool) (Oracle := Unit)
        (input := encNat i)
        (Cfg.mk (some true) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 [])
        (fun _ => ⟨[], (x[i]?).toList, 0⟩)).answerSymbols () = x[i]? := by
      simp only [MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol]
      cases hx : x[i]? <;> simp
    simp only [stepOracle, directCopyMachine, hans, MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext ?_ (funext fun _ => by simp)
    refine Cfg.ext_zero_tapes rfl ?_ ?_
    · simp [Action.apply]
    · simp [Action.apply]
  exact ⟨by rw [hstep2], by rw [hstep2]⟩

/-! ### Raw-oracle linear-time universality and non-vacuity witness -/

/-- Raw-oracle linear-time universality over deterministic binary `1`-work-tape single-oracle
`Turing.MultiTapeMachine`s.

**Model boundary notes:**
* **Raw vs. shifted oracle:** `M` is run with the **raw unshifted** oracle `descOracle (eM ++ w)`
  rather than the standard ABKMR shifted oracle `descOracle w`. Because subtracting `|eM|` online
  from a streamed little-endian query on 1 work tape cannot be done in finite state, this predicate
  is **incomparable** as a hardness premise with standard shifted ABKMR universality.
* **No `Finite State` constraint on `U`:** finiteness of `U`'s state space is intentionally not
  bundled here and must be provided separately where required (e.g. for `MKTP ∈ NP` or concrete
  finite-state universal-machine witnesses).
* **1-work-tape strictly linear overhead:** quantifies over `1`-work-tape machines `M` with
  linear time overhead `CM * T + CM` (excluding coarse `O(T log T)` simulators). -/
def IsRawLinearUniversal {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) : Prop :=
  ∀ (QM : Type) [Fintype QM] [DecidableEq QM]
    (M : MultiTapeMachine 1 Bool QM Unit Id),
    ∃ (eM : List Bool) (CM : ℕ),
      1 ≤ CM ∧
      ∀ (w : List Bool) (i T : ℕ) (out : List Bool),
        HaltsWithWithin M (fun _ => descOracle (eM ++ w)) i out T →
        HaltsWithWithin U (fun _ => descOracle (eM ++ w)) i out (CM * T + CM)

/-- A raw-linear-universal machine `U` inherits an explicit additive `KT` upper bound from any
finite-state `1`-work-tape single-oracle machine `M`. -/
theorem ktComplexity_le_of_isRawLinearUniversal {k : ℕ} {State : Type}
    {U : MultiTapeMachine k Bool State Unit Id} (hUniv : IsRawLinearUniversal U)
    (QM : Type) [Finite QM]
    (M : MultiTapeMachine 1 Bool QM Unit Id) :
    ∃ (eM : List Bool) (CM : ℕ),
      1 ≤ CM ∧
      ∀ (w x : List Bool) (T : ℕ),
        (∀ i ≤ x.length, HaltsWithWithin M (fun _ => descOracle (eM ++ w)) i (x[i]?).toList T) →
        ktComplexity U x ≤ (((eM ++ w).length + (CM * T + CM) : ℕ) : ℕ∞) := by
  classical
  let : Fintype QM := Fintype.ofFinite QM
  obtain ⟨eM, CM, hCM, hSim⟩ := hUniv QM M
  refine ⟨eM, CM, hCM, fun w x T hM => ?_⟩
  exact (ktComplexity_le_natCast_iff U x _).mpr
    ⟨eM ++ w, CM * T + CM, le_rfl, fun i hi => hSim w i T _ (hM i hi)⟩

private instance instFiniteMultiTapeMachineAction (m : ℕ) :
    Finite (MultiTapeMachine.Action 1 Bool (Fin m) Unit) :=
  Finite.of_injective
    (fun a : MultiTapeMachine.Action 1 Bool (Fin m) Unit =>
      match a with
      | .step act qSym aMove => Sum.inl (act, qSym, aMove)
      | .query o next => Sum.inr (o, next))
    fun a b h => by
      cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq] at h
      · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
      · obtain ⟨_, rfl⟩ := h; rfl

private instance instFiniteFinMultiTapeMachine (m : ℕ) :
    Finite (MultiTapeMachine 1 Bool (Fin m) Unit Id) :=
  Finite.of_injective
    (β := Fin m × (Fin m → Option Bool → (Fin 1 → Option Bool) → (Unit → Option Bool) →
      MultiTapeMachine.Action 1 Bool (Fin m) Unit))
    (fun M => (M.initial, M.tr))
    fun M₁ M₂ h => by
      cases M₁; cases M₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

private inductive RawUnivState : Type where
  | send (pos : ℕ) (rem : List Bool)
  | inspect (pos : ℕ)
  | sim (m : ℕ) (M : MultiTapeMachine 1 Bool (Fin m) Unit Id) (q : Fin m) (queried : Bool)

private def rawUnivMachine (dec : ℕ → Option (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id)) :
    MultiTapeMachine 1 Bool RawUnivState Unit Id where
  initial := .send 0 (Nat.bits 0)
  tr s inSym workSyms ansSym :=
    match s with
    | .send pos [] => .query () (.inspect pos)
    | .send pos (b :: bs) =>
      .step (Turing.Action.idle (some (.send pos bs))) (fun _ => some b) (fun _ => 0)
    | .inspect pos =>
      match ansSym () with
      | some true =>
        .step (Turing.Action.idle (some (.send (pos + 1) (pos + 1).bits)))
          (fun _ => none) (fun _ => 0)
      | _ =>
        match dec pos with
        | some ⟨m, M⟩ =>
          .step (Turing.Action.idle (some (.sim m M M.initial false)))
            (fun _ => none) (fun _ => 0)
        | none =>
          .step (Turing.Action.idle none) (fun _ => none) (fun _ => 0)
    | .sim m M q queried =>
      match M.tr q inSym workSyms (if queried then ansSym else fun _ => none) with
      | .step act qSym aMove =>
        .step { act with state := act.state.map (RawUnivState.sim m M · queried) } qSym aMove
      | .query o next => .query o (.sim m M next true)

private theorem rawUniv_send_loop
    (dec : ℕ → Option (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id))
    (h : Unit → List Bool → List Bool) {input : List Bool}
    (tapes : Cfg 1 Bool RawUnivState input) (pos : ℕ) (pref rem ans : List Bool) (ap : ℤ) :
    (stepOracle (rawUnivMachine dec) h)^[rem.length]
        { tapes := tapes.withState (some (.send pos rem))
          channels := fun _ => ⟨pref, ans, ap⟩ } =
      { tapes := tapes.withState (some (.send pos []))
        channels := fun _ => ⟨pref ++ rem, ans, ap⟩ } := by
  induction rem generalizing pref with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hstep :
        stepOracle (rawUnivMachine dec) h
            { tapes := tapes.withState (some (.send pos (b :: bs)))
              channels := fun _ => ⟨pref, ans, ap⟩ } =
          { tapes := tapes.withState (some (.send pos bs))
            channels := fun _ => ⟨pref ++ [b], ans, ap⟩ } := by
      simp only [stepOracle, Cfg.withState_state, rawUnivMachine, MultiTapeMachine.Config.step]
      refine MultiTapeMachine.Config.ext ?_ (funext fun _ => by simp)
      simp [Turing.Action.apply_idle, Cfg.withState]
    rw [hstep, ih (pref ++ [b]), List.append_assoc, List.singleton_append]

private def rawUnivPrefixSteps : ℕ → ℕ
  | 0 => 0
  | k + 1 => rawUnivPrefixSteps k + (k.bits.length + 2)

private theorem rawUniv_readPrefix
    (dec : ℕ → Option (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id))
    {code : ℕ} (w input : List Bool) (k : ℕ) (hk : k ≤ code) :
    ∃ (ans : List Bool) (ap : ℤ),
      runOracle (rawUnivMachine dec)
          (fun _ => descOracle (List.replicate code true ++ false :: w)) input
          (rawUnivPrefixSteps k) =
        { tapes := (Cfg.init (RawUnivState.send k k.bits) input)
          channels := fun _ => ⟨[], ans, ap⟩ } := by
  induction k with
  | zero =>
    exact ⟨[], 0, rfl⟩
  | succ k ih =>
    obtain ⟨ans, ap, hk_eq⟩ := ih (by omega)
    let d := List.replicate code true ++ false :: w
    have h1 :
        (stepOracle (rawUnivMachine dec) (fun _ => descOracle d))^[k.bits.length]
            { tapes := Cfg.init (RawUnivState.send k k.bits) input
              channels := fun _ => ⟨[], ans, ap⟩ } =
          { tapes := (Cfg.init (RawUnivState.send k k.bits) input).withState (some (.send k []))
            channels := fun _ => ⟨k.bits, ans, ap⟩ } := by
      simpa [Cfg.withState, Cfg.init] using rawUniv_send_loop dec (fun _ => descOracle d)
        (Cfg.init (RawUnivState.send k k.bits) input) k [] k.bits ans ap
    have hget : d[k]? = some true := by
      have hk_lt : k < (List.replicate code true).length := by simp; omega
      rw [List.getElem?_append_left hk_lt, List.getElem?_eq_getElem hk_lt, List.getElem_replicate]
    refine ⟨[true], 0, ?_⟩
    rw [runOracle, rawUnivPrefixSteps, Nat.add_comm (rawUnivPrefixSteps k),
      Function.iterate_add_apply, ← runOracle, hk_eq, Nat.add_comm k.bits.length 2,
      Function.iterate_add_apply, h1, Function.iterate_succ_apply, Function.iterate_one]
    have hq :
        stepOracle (rawUnivMachine dec) (fun _ => descOracle d)
            { tapes := (Cfg.init (RawUnivState.send k k.bits) input).withState (some (.send k []))
              channels := fun _ => ⟨k.bits, ans, ap⟩ } =
          { tapes := (Cfg.init (RawUnivState.send k k.bits) input).withState (some (.inspect k))
            channels := fun _ => ⟨[], [true], 0⟩ } := by
      simp only [stepOracle, Cfg.withState_state, rawUnivMachine, MultiTapeMachine.Config.receive,
        descOracle, ofBits_bits, hget, Option.toList_some]
      exact MultiTapeMachine.Config.ext (by simp [Cfg.withState]) (funext fun u => by cases u; rfl)
    rw [hq]
    simp only [stepOracle, Cfg.withState_state, rawUnivMachine,
      MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol,
      le_refl, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero,
      MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext ?_ (funext fun _ => by simp)
    simp [Turing.Action.apply_idle, Cfg.withState, Cfg.init]

private theorem rawUniv_sim_lockstep
    (dec : ℕ → Option (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id))
    (h : Unit → List Bool → List Bool) {input : List Bool}
    {m : ℕ} (M : MultiTapeMachine 1 Bool (Fin m) Unit Id)
    (cfgM : MultiTapeMachine.Config 1 Bool (Fin m) Unit input)
    (queried : Bool) (ans : List Bool) (ap : ℤ)
    (hch : queried = true → (cfgM.channels ()).answer = ans ∧ (cfgM.channels ()).answerPos = ap)
    (hinit_ans : queried = false → (cfgM.channels ()).answer = [])
    (T : ℕ) :
    ∃ (queried' : Bool) (ans' : List Bool) (ap' : ℤ),
      (stepOracle (rawUnivMachine dec) h)^[T]
          { tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
            channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } =
        { tapes := ((stepOracle M h)^[T] cfgM).tapes.mapState
            (Option.map (RawUnivState.sim m M · queried'))
          channels := fun _ =>
            ⟨(((stepOracle M h)^[T] cfgM).channels ()).queryBuffer, ans', ap'⟩ } := by
  induction T generalizing cfgM queried ans ap with
  | zero => exact ⟨queried, ans, ap, rfl⟩
  | succ T ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases hs : cfgM.tapes.state with
    | none =>
      have hU : stepOracle (rawUnivMachine dec) h
          { tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
            channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } =
          { tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
            channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } := by
        simp [stepOracle, Cfg.mapState, hs]
      have hM : stepOracle M h cfgM = cfgM := by simp [stepOracle, hs]
      rw [hU, hM]
      exact ih cfgM queried ans ap hch hinit_ans
    | some q =>
      have hans_eq :
          (if queried then
              ({ tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
                 channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } :
                MultiTapeMachine.Config 1 Bool RawUnivState Unit input).answerSymbols
            else fun _ => none) = cfgM.answerSymbols := by
        funext u; cases u
        cases queried with
        | false =>
          have ha := hinit_ans rfl
          simp [MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol, ha]
        | true =>
          obtain ⟨ha, hap⟩ := hch rfl
          simp [MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol,
            ha, hap]
      have hinput :
          (cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))).inputSymbol =
            cfgM.tapes.inputSymbol := rfl
      have hwork :
          (cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))).workTapeSymbols =
            cfgM.tapes.workTapeSymbols := rfl
      cases htr : M.tr q cfgM.tapes.inputSymbol cfgM.tapes.workTapeSymbols cfgM.answerSymbols with
      | step act qSym aMove =>
        have hM_step : stepOracle M h cfgM = cfgM.step act qSym aMove := by
          simp [stepOracle, hs, htr]
        have hU_step :
            stepOracle (rawUnivMachine dec) h
                { tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
                  channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } =
              { tapes := (cfgM.step act qSym aMove).tapes.mapState
                  (Option.map (RawUnivState.sim m M · queried))
                channels := fun _ =>
                  ⟨((cfgM.step act qSym aMove).channels ()).queryBuffer, ans, ap + aMove ()⟩ } := by
          have hst : (cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))).state =
              some (RawUnivState.sim m M q queried) := by simp [Cfg.mapState, hs]
          rw [stepOracle, hst]
          simp only [rawUnivMachine, hinput, hwork, hans_eq, htr, MultiTapeMachine.Config.step]
          refine MultiTapeMachine.Config.ext ?_ (funext fun u => by cases u; rfl)
          simp [Action.apply, Cfg.mapState]
        rw [hU_step, hM_step]
        refine ih (cfgM.step act qSym aMove) queried ans (ap + aMove ()) ?_ ?_
        · intro hq
          obtain ⟨ha, hap⟩ := hch hq
          exact ⟨ha, by simp [MultiTapeMachine.Config.step, hap]⟩
        · intro hq
          exact hinit_ans hq
      | query o next =>
        cases o
        have hM_step : stepOracle M h cfgM =
            cfgM.receive () next (h () (cfgM.channels ()).queryBuffer) := by
          simp [stepOracle, hs, htr]
        have hU_step :
            stepOracle (rawUnivMachine dec) h
                { tapes := cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))
                  channels := fun _ => ⟨(cfgM.channels ()).queryBuffer, ans, ap⟩ } =
              { tapes := (cfgM.receive () next (h () (cfgM.channels ()).queryBuffer)).tapes.mapState
                  (Option.map (RawUnivState.sim m M · true))
                channels := fun _ => ⟨[], h () (cfgM.channels ()).queryBuffer, 0⟩ } := by
          have hst : (cfgM.tapes.mapState (Option.map (RawUnivState.sim m M · queried))).state =
              some (RawUnivState.sim m M q queried) := by simp [Cfg.mapState, hs]
          rw [stepOracle, hst]
          simp only [rawUnivMachine, hinput, hwork, hans_eq, htr, MultiTapeMachine.Config.receive]
          refine MultiTapeMachine.Config.ext ?_ (funext fun u => by cases u; rfl)
          simp [Cfg.mapState]
        rw [hU_step, hM_step]
        refine ih (cfgM.receive () next (h () (cfgM.channels ()).queryBuffer)) true
          (h () (cfgM.channels ()).queryBuffer) 0 ?_ (fun h => by simp at h)
        intro _
        simp [MultiTapeMachine.Config.receive]

/-- **Non-vacuity of `IsRawLinearUniversal`:** there exists a `1`-work-tape single-oracle
`Turing.MultiTapeMachine` (with infinite state space, as permitted by `IsRawLinearUniversal`)
simulating every finite-state `1`-work-tape single-oracle machine with linear step overhead on the
same raw unshifted oracle `descOracle (eM ++ w)`. -/
theorem exists_isRawLinearUniversal :
    ∃ (State : Type) (U : MultiTapeMachine 1 Bool State Unit Id), IsRawLinearUniversal U := by
  classical
  have : Countable (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id) := inferInstance
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat
    (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id)
  let dec : ℕ → Option (Σ m : ℕ, MultiTapeMachine 1 Bool (Fin m) Unit Id) :=
    fun n => if h : ∃ x, enc x = n then some (Classical.choose h) else none
  have hdec : ∀ x, dec (enc x) = some x := fun x => by
    have hex : ∃ y, enc y = enc x := ⟨x, rfl⟩
    simp only [dec, hex, ↓reduceDIte, Option.some.injEq]
    exact henc (Classical.choose_spec hex)
  refine ⟨RawUnivState, rawUnivMachine dec, fun QM _ _ M => ?_⟩
  let e : QM ≃ Fin (Fintype.card QM) := Fintype.equivFin QM
  let M' : MultiTapeMachine 1 Bool (Fin (Fintype.card QM)) Unit Id :=
    { initial := e M.initial
      tr := fun q inSym workSyms ansSym =>
        (M.tr (e.symm q) inSym workSyms ansSym).mapState e }
  let code := enc ⟨Fintype.card QM, M'⟩
  let eM := List.replicate code true ++ [false]
  let P := rawUnivPrefixSteps code + (code.bits.length + 2)
  refine ⟨eM, P + 1, by omega, fun w i T out hM => ?_⟩
  have hmap_iter : ∀ n,
      (stepOracle M' (fun _ => descOracle (eM ++ w)))^[n] (M'.initialConfig (encNat i)) =
        ((stepOracle M (fun _ => descOracle (eM ++ w)))^[n] (M.initialConfig (encNat i))).mapState
          e := by
    intro n
    induction n with
    | zero =>
      refine MultiTapeMachine.Config.ext ?_ rfl
      simp [MultiTapeMachine.initialConfig, MultiTapeMachine.Config.mapState, Cfg.init,
        Cfg.mapState, M']
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set cfg := (stepOracle M (fun _ => descOracle (eM ++ w)))^[n] (M.initialConfig (encNat i))
      cases hs : cfg.tapes.state with
      | none => simp [stepOracle, MultiTapeMachine.Config.mapState, Cfg.mapState, hs]
      | some q =>
        have hst : (cfg.mapState e).tapes.state = some (e q) := by
          simp [MultiTapeMachine.Config.mapState, Cfg.mapState, hs]
        have hin : (cfg.mapState e).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
        have hwk : (cfg.mapState e).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols := rfl
        have han : (cfg.mapState e).answerSymbols = cfg.answerSymbols := rfl
        rw [stepOracle, stepOracle, hst, hs]
        simp only [M', Equiv.symm_apply_apply, hin, hwk, han]
        cases htr : M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
        | step act qSym aMove =>
          simpa [MultiTapeMachine.Action.mapState] using
            MultiTapeMachine.Config.mapState_step e cfg act qSym aMove
        | query o next =>
          exact MultiTapeMachine.Config.mapState_receive e cfg o next
            (descOracle (eM ++ w) (cfg.channels o).queryBuffer)
  have hM' : HaltsWithWithin M' (fun _ => descOracle (eM ++ w)) i out T := by
    have heq : runOracle M' (fun _ => descOracle (eM ++ w)) (encNat i) T =
        (runOracle M (fun _ => descOracle (eM ++ w)) (encNat i) T).mapState e := hmap_iter T
    refine ⟨?_, ?_⟩
    · rw [heq, MultiTapeMachine.Config.mapState_tapes_state, hM.1]; rfl
    · rw [heq, MultiTapeMachine.Config.mapState_tapes_output, hM.2]
  have heM_eq : eM ++ w = List.replicate code true ++ false :: w := by
    simp [eM]
  obtain ⟨ans₀, ap₀, hpref⟩ := rawUniv_readPrefix dec w (encNat i) code le_rfl
  rw [← heM_eq] at hpref
  have hget_false : (eM ++ w)[code]? = some false := by
    rw [heM_eq, List.getElem?_append_right (by simp)]
    simp
  have hP :
      runOracle (rawUnivMachine dec) (fun _ => descOracle (eM ++ w)) (encNat i) P =
        { tapes := (M'.initialConfig (encNat i)).tapes.mapState
            (Option.map (RawUnivState.sim (Fintype.card QM) M' · false))
          channels := fun _ => ⟨[], [false], 0⟩ } := by
    have hsend :
        (stepOracle (rawUnivMachine dec) (fun _ => descOracle (eM ++ w)))^[code.bits.length]
            { tapes := Cfg.init (RawUnivState.send code code.bits) (encNat i)
              channels := fun _ => ⟨[], ans₀, ap₀⟩ } =
          { tapes := (Cfg.init (RawUnivState.send code code.bits) (encNat i)).withState
              (some (.send code []))
            channels := fun _ => ⟨code.bits, ans₀, ap₀⟩ } := by
      simpa [Cfg.withState, Cfg.init] using
        rawUniv_send_loop dec (fun _ => descOracle (eM ++ w))
          (Cfg.init (RawUnivState.send code code.bits) (encNat i)) code [] code.bits ans₀ ap₀
    rw [runOracle, show P = rawUnivPrefixSteps code + (code.bits.length + 2) from rfl,
      Nat.add_comm (rawUnivPrefixSteps code), Function.iterate_add_apply, ← runOracle, hpref,
      Nat.add_comm code.bits.length 2, Function.iterate_add_apply, hsend,
      Function.iterate_succ_apply, Function.iterate_one]
    have hq :
        stepOracle (rawUnivMachine dec) (fun _ => descOracle (eM ++ w))
            { tapes := (Cfg.init (RawUnivState.send code code.bits) (encNat i)).withState
                (some (.send code []))
              channels := fun _ => ⟨code.bits, ans₀, ap₀⟩ } =
          { tapes := (Cfg.init (RawUnivState.send code code.bits) (encNat i)).withState
              (some (.inspect code))
            channels := fun _ => ⟨[], [false], 0⟩ } := by
      simp only [stepOracle, Cfg.withState_state, rawUnivMachine, MultiTapeMachine.Config.receive,
        descOracle, ofBits_bits, hget_false, Option.toList_some]
      exact MultiTapeMachine.Config.ext (by simp [Cfg.withState]) (funext fun u => by cases u; rfl)
    rw [hq]
    simp only [stepOracle, Cfg.withState_state, rawUnivMachine,
      MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol,
      le_refl, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero,
      show dec code = some ⟨Fintype.card QM, M'⟩ from hdec _,
      MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext ?_ (funext fun _ => by simp)
    simp [Turing.Action.apply_idle, Cfg.withState, Cfg.init, Cfg.mapState,
      MultiTapeMachine.initialConfig]
  obtain ⟨queried', ans', ap', hlock⟩ :=
    rawUniv_sim_lockstep dec (fun _ => descOracle (eM ++ w)) M' (M'.initialConfig (encNat i))
      false [false] 0 (fun h => by simp at h) (fun _ => rfl) T
  have hPT :
      HaltsWithWithin (rawUnivMachine dec) (fun _ => descOracle (eM ++ w)) i out (P + T) := by
    have hrun :
        runOracle (rawUnivMachine dec) (fun _ => descOracle (eM ++ w)) (encNat i) (P + T) =
          { tapes := (runOracle M' (fun _ => descOracle (eM ++ w)) (encNat i) T).tapes.mapState
              (Option.map (RawUnivState.sim (Fintype.card QM) M' · queried'))
            channels := fun _ =>
              ⟨((runOracle M' (fun _ => descOracle (eM ++ w)) (encNat i) T).channels
                  ()).queryBuffer,
                ans', ap'⟩ } := by
      rw [runOracle, Nat.add_comm P T, Function.iterate_add_apply, ← runOracle, hP]
      simpa [runOracle, MultiTapeMachine.initialConfig] using hlock
    refine ⟨?_, ?_⟩
    · rw [hrun]; simp only [Cfg.mapState, hM'.1, Option.map_none]
    · rw [hrun]; exact hM'.2
  have hle : P + T ≤ (P + 1) * T + (P + 1) := by
    have : T ≤ (P + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos P)
    omega
  exact hPT.mono hle

/-! ### `MKTP` instances, encoding, language, and boundary checks -/

/-- An instance `(word, threshold)` of the Minimum `KT`-Complexity Problem (`MKTP`). -/
structure Instance where
  /-- Target binary string `x`. -/
  word : List Bool
  /-- Upper-bound threshold `s` on `ktComplexity U word`. -/
  threshold : ℕ
  deriving DecidableEq

/-- Canonical encoding of `MKTP.Instance`: frames `word : List Bool` (`encBits`) followed by
`threshold : ℕ` in little-endian **binary** (`encNat`); since `language U` caps
`threshold ≤ word.length`, this is polynomial-time equivalent to unary encoding. -/
enc_structure enc : Instance where
  word : encBits, threshold : encNat

/-- Decision language for `MKTP_U`: `(x, s) ∈ language U` iff
`1 ≤ |x| ∧ 1 ≤ s ≤ |x| ∧ ktComplexity U x ≤ s`. -/
def language {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) : Set Instance :=
  { inst | 1 ≤ inst.word.length ∧ 1 ≤ inst.threshold ∧ inst.threshold ≤ inst.word.length ∧
      ktComplexity U inst.word ≤ (inst.threshold : ℕ∞) }

/-- Membership characterization for `MKTP.language U`. -/
theorem mem_language_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (inst : Instance) :
    inst ∈ language U ↔
      1 ≤ inst.word.length ∧ 1 ≤ inst.threshold ∧ inst.threshold ≤ inst.word.length ∧
      ktComplexity U inst.word ≤ (inst.threshold : ℕ∞) :=
  Iff.rfl

/-! ### Non-vacuity and boundary witnesses for `MKTP.language` -/

private def oneBitMachine : MultiTapeMachine 0 Bool Unit Unit Id where
  initial := ()
  tr _ inSym _ _ :=
    match inSym with
    | none =>
      .step { state := none, inputTape := 0, workTapes := Fin.elim0, output := some true }
        (fun _ => none) (fun _ => 0)
    | some _ =>
      .step { state := none, inputTape := 0, workTapes := Fin.elim0, output := none }
        (fun _ => none) (fun _ => 0)

private example : ⟨[true], 1⟩ ∈ language oneBitMachine := by
  rw [mem_language_iff, ktComplexity_le_natCast_iff]
  refine ⟨by decide, by decide, by decide, [], 1, by decide, fun i hi => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> exact ⟨rfl, rfl⟩

private example : ⟨[false], 1⟩ ∉ language oneBitMachine := by
  rw [mem_language_iff, ktComplexity_le_natCast_iff]
  rintro ⟨_, _, _, d, t, _, h⟩
  have h0 := h 0 (by decide)
  cases t with
  | zero => cases h0.1
  | succ t =>
    have h1 := runOracle_mono_halted oneBitMachine (fun _ => descOracle d) (input := encNat 0)
      (out := [true]) (t := 1) (t' := t + 1) (by omega) rfl rfl
    have heq : [true] = [false] := h1.2.symm.trans h0.2
    cases heq

private example : ⟨[], 0⟩ ∉ language oneBitMachine := by
  rw [mem_language_iff]; intro h; exact absurd h.1 (by decide)

private example : ⟨[true], 0⟩ ∉ language oneBitMachine := by
  rw [mem_language_iff]; intro h; exact absurd h.2.1 (by decide)

private example : ⟨[true], 2⟩ ∉ language oneBitMachine := by
  rw [mem_language_iff]; intro h; exact absurd h.2.2.1 (by decide)

end Cslib.Kolmogorov.MKTP
