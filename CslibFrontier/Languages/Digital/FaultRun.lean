/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Fault
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Faulty runs with a fault map per cycle

`Cslib.Digital.Netlist.faultyRun` runs a netlist (`Cslib.Digital.Netlist`) with a list of faults.
Here the run takes any **fault map per cycle** `m : ℕ → ℕ → Bool → Bool`: in cycle `t` the value
`v` of signal `j` becomes `m t j v` as soon as it is computed, as in
`Cslib.Digital.Netlist.faultySignals`. The states of the run are
`Cslib.Digital.Netlist.faultyStates` and the signals of each cycle
`Cslib.Digital.Netlist.faultyTrace`; with the map of a list of faults (`Cslib.Digital.Fault.tamper`)
they are `faultyRun` and `faultyValue` (`Cslib.Digital.Netlist.faultyRun_eq_faultyStates`), with
the identity they are `run` and `value`. Flipped nets, a predicate `F` on signal numbers, are the
map `Cslib.Digital.Netlist.flipMap F`.

**Congruence with free signals.** If every operand of a gate in a set `S` outside a set `B` is in
`S`, two cycles that agree on the inputs and flip-flop outputs of `S` outside `B`, on the fault
maps of `S` outside `B` and on the final values of `B`, agree on all of `S`
(`Cslib.Digital.Netlist.getD_faultySignals_congr`). Over time
(`Cslib.Digital.Netlist.faultyStates_congr_of_boundary`): if the gates and flip-flops of a set `D`
read only `D` and a boundary `B`, two runs that agree on the inputs and fault maps of `D` and on
`B` in all earlier cycles have the same flip-flops of `D`. With `D` the data part of a circuit and
`B` the control signals it reads, equal boundary traces give equal data.

**A closed prefix.** The first `ci` inputs, `cr` flip-flops and `cg` gates of a netlist form a
netlist of their own (`Cslib.Digital.Netlist.restrict`) when they read only one another
(`Cslib.Digital.Netlist.prefixClosed`, a `Bool`); its runs are those of the whole netlist on the
prefix (`Cslib.Digital.Netlist.getD_faultyTrace_restrict`), so a check of the prefix is a check of
the part of the whole netlist it describes.

## Main definitions

* `Cslib.Digital.Netlist.flipMap`, `Cslib.Digital.Netlist.faultyStates`,
  `Cslib.Digital.Netlist.faultyTrace`.
* `Cslib.Digital.Netlist.restrict`, `Cslib.Digital.Netlist.prefixClosed`.

## Main results

* `Cslib.Digital.Netlist.faultyRun_eq_faultyStates`, `Cslib.Digital.Netlist.faultyStates_id`.
* `Cslib.Digital.Netlist.faultyStates_eq_of_fixed`: a fixed point is kept.
* `Cslib.Digital.Netlist.getD_faultySignals_congr`,
  `Cslib.Digital.Netlist.faultyStates_congr_of_boundary`: congruence with free signals.
* `Cslib.Digital.Netlist.getD_faultyTrace_restrict`: the runs of a closed prefix.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- **Flipped nets**: the value of signal `j` is xored with `F j`. -/
def flipMap (F : ℕ → Bool) : ℕ → Bool → Bool := fun j v => v ^^ F j

@[simp] theorem flipMap_false : flipMap (fun _ => false) = fun _ v => v := by
  funext j v
  simp [flipMap]

/-! ### The gates with a fault map -/

@[simp] theorem length_faultyGate (m : ℕ → Bool → Bool) (vs : List Bool) (g : Op × List ℕ) :
    (faultyGate m vs g).length = vs.length + 1 := by
  simp [faultyGate]

@[simp] theorem length_foldl_faultyGate (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ)) :
    ∀ vs : List Bool, (gs.foldl (faultyGate m) vs).length = vs.length + gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih => intro vs; simp [ih]; omega

/-- The gates keep the values computed before them. -/
theorem getD_foldl_faultyGate_of_lt (m : ℕ → Bool → Bool) (gs : List (Op × List ℕ)) :
    ∀ (vs : List Bool) {j : ℕ}, j < vs.length →
      (gs.foldl (faultyGate m) vs).getD j false = vs.getD j false := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro vs j hj
    rw [List.foldl_cons, ih _ (by simp; omega), faultyGate, List.getD_append _ _ _ _ hj]

variable (N : Netlist)

@[simp] theorem length_faultySignals (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) : (N.faultySignals m u x).length = N.signalCount := by
  simp [faultySignals, signalCount]

/-- An input or flip-flop output of a faulty cycle. -/
theorem getD_faultySignals_of_lt (m : ℕ → Bool → Bool) (u : BitString N.inputs)
    (x : BitString N.regs) {j : ℕ} (hj : j < N.inputs + N.regs) :
    (N.faultySignals m u x).getD j false =
      if h : j < N.inputs then m j (u ⟨j, h⟩)
      else if h' : j - N.inputs < N.regs then m j (x ⟨j - N.inputs, h'⟩) else false := by
  rw [faultySignals, getD_foldl_faultyGate_of_lt _ _ _ (by simpa using hj),
    List.getD_ofFn_append]
  split_ifs with h1 h2
  · rfl
  · simp only
    congr 1
    omega
  · rfl

/-- One faulty step with the identity map is the step. -/
theorem faultyStep_id : N.faultyStep (fun _ v => v) = N.step := by
  funext u x i
  simp [faultyStep, step, faultySignals_id]

/-! ### Runs with a fault map per cycle -/

/-- **The states of a run** with the inputs `us t` and the fault map `m t` in cycle `t`, from the
state `x`. -/
def faultyStates (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.faultyStep (m t) (us t) (faultyStates m us x t)

/-- **The signals of cycle `t`** of a run with a fault map per cycle. -/
def faultyTrace (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs) (x : BitString N.regs)
    (t : ℕ) : List Bool :=
  N.faultySignals (m t) (us t) (N.faultyStates m us x t)

@[simp] theorem faultyStates_zero (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) : N.faultyStates m us x 0 = x := rfl

theorem faultyStates_succ (m : ℕ → ℕ → Bool → Bool) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t : ℕ) :
    N.faultyStates m us x (t + 1) = N.faultyStep (m t) (us t) (N.faultyStates m us x t) := rfl

/-- **The run with a list of faults** is the run with its map. -/
theorem faultyRun_eq_faultyStates (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) : N.faultyRun F us x = N.faultyStates (Fault.tamper F) us x := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (N.faultyStep _ _) ih

/-- The faulty values of a list of faults are the signals of the run with its map. -/
theorem faultyValue_eq_faultyTrace (F : List Fault) (us : ℕ → BitString N.inputs)
    (x : BitString N.regs) (t j : ℕ) :
    N.faultyValue F us x t j = (N.faultyTrace (Fault.tamper F) us x t).getD j false := by
  rw [faultyValue, faultyTrace, faultyRun_eq_faultyStates]

/-- **The run without faults** is the netlist's run. -/
theorem faultyStates_id (us : ℕ → BitString N.inputs) (x : BitString N.regs) :
    N.faultyStates (fun _ _ v => v) us x = N.run us x := by
  rw [← faultyRun_nil, faultyRun_eq_faultyStates]
  rfl

/-- The signals of the run without faults are the netlist's. -/
theorem faultyTrace_id (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    N.faultyTrace (fun _ _ v => v) us x t = N.signals (us t) (N.run us x t) := by
  rw [faultyTrace, faultyStates_id, faultySignals_id]

/-- **A fixed point is kept**: if from cycle `T` on the inputs and maps do not change and the
state of cycle `T` is a fixed point of the step, the state stays the same forever. -/
theorem faultyStates_eq_of_fixed {m : ℕ → ℕ → Bool → Bool} {us : ℕ → BitString N.inputs}
    {x : BitString N.regs} {T : ℕ} (hm : ∀ t, T ≤ t → m t = m T) (hu : ∀ t, T ≤ t → us t = us T)
    (hfix : N.faultyStep (m T) (us T) (N.faultyStates m us x T) = N.faultyStates m us x T) :
    ∀ t, T ≤ t → N.faultyStates m us x t = N.faultyStates m us x T := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, faultyStates_succ, ih (by omega), hm _ (by omega), hu _ (by omega), hfix]

/-- With a kept fixed point, the signals stay those of cycle `T`. -/
theorem faultyTrace_eq_of_fixed {m : ℕ → ℕ → Bool → Bool} {us : ℕ → BitString N.inputs}
    {x : BitString N.regs} {T : ℕ} (hm : ∀ t, T ≤ t → m t = m T) (hu : ∀ t, T ≤ t → us t = us T)
    (hfix : N.faultyStep (m T) (us T) (N.faultyStates m us x T) = N.faultyStates m us x T) :
    ∀ t, T ≤ t → N.faultyTrace m us x t = N.faultyTrace m us x T := by
  intro t ht
  rw [faultyTrace, faultyTrace, N.faultyStates_eq_of_fixed hm hu hfix t ht, hm t ht, hu t ht]

/-- **A run depends only on the past**: two runs whose maps and inputs agree before cycle `T`
have the same state in cycle `T`. -/
theorem faultyStates_congr_upTo {m m' : ℕ → ℕ → Bool → Bool} {us us' : ℕ → BitString N.inputs}
    {x : BitString N.regs} :
    ∀ T, (∀ t < T, m t = m' t ∧ us t = us' t) →
      N.faultyStates m us x T = N.faultyStates m' us' x T
  | 0, _ => rfl
  | T + 1, h => by
    rw [faultyStates_succ, faultyStates_succ,
      faultyStates_congr_upTo T (fun t ht => h t (by omega)), (h T (by omega)).1,
      (h T (by omega)).2]

/-- Two runs whose maps and inputs agree up to cycle `T` have the same signals in cycle `T`. -/
theorem faultyTrace_congr_upTo {m m' : ℕ → ℕ → Bool → Bool} {us us' : ℕ → BitString N.inputs}
    {x : BitString N.regs} (T : ℕ) (h : ∀ t ≤ T, m t = m' t ∧ us t = us' t) :
    N.faultyTrace m us x T = N.faultyTrace m' us' x T := by
  rw [faultyTrace, faultyTrace, N.faultyStates_congr_upTo T (fun t ht => h t (by omega)),
    (h T le_rfl).1, (h T le_rfl).2]

/-! ### Congruence with free signals -/

/-- The gates `gs` with fault maps: on a set `S` whose gates outside `B` read only `S`, two
evaluations that agree on `S` before the gates, on the maps of `S` outside `B` and on the final
values of `B`, agree on `S`. -/
theorem getD_foldl_faultyGate_congr (S B : ℕ → Prop) {m m' : ℕ → Bool → Bool}
    (gs : List (Op × List ℕ)) :
    ∀ vs vs' : List Bool, vs.length = vs'.length →
      (∀ i g, gs[i]? = some g → S (vs.length + i) → ¬ B (vs.length + i) → ∀ w ∈ g.2, S w) →
      (∀ j, S j → ¬ B j → vs.length ≤ j → m j = m' j) →
      (∀ j, S j → j < vs.length → vs.getD j false = vs'.getD j false) →
      (∀ j, B j → (gs.foldl (faultyGate m) vs).getD j false =
        (gs.foldl (faultyGate m') vs').getD j false) →
      ∀ j, S j → (gs.foldl (faultyGate m) vs).getD j false =
        (gs.foldl (faultyGate m') vs').getD j false := by
  induction gs with
  | nil =>
    intro vs vs' hlen _ _ hE _ j hj
    rcases Nat.lt_or_ge j vs.length with h | h
    · exact hE j hj h
    · rw [List.foldl_nil, List.foldl_nil, List.getD_eq_default _ _ h,
        List.getD_eq_default _ _ (hlen ▸ h)]
  | cons g gs ih =>
    intro vs vs' hlen hS hm hE hB
    refine ih _ _ (by simp [hlen]) (fun i g' hg hi hni => hS (i + 1) g' hg ?_ ?_)
      (fun j hj hnj hle => hm j hj hnj (by simp at hle; omega)) (fun j hj hlt => ?_) hB
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hi
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hni
    simp only [length_faultyGate] at hlt
    rcases Nat.lt_or_ge j vs.length with h | h
    · simp only [faultyGate]
      rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (hlen ▸ h)]
      exact hE j hj h
    have hj' : j = vs.length := by omega
    subst hj'
    by_cases hBj : B vs.length
    · have h1 := hB vs.length hBj
      rwa [List.foldl_cons, List.foldl_cons, getD_foldl_faultyGate_of_lt m gs _ (by simp),
        getD_foldl_faultyGate_of_lt m' gs _ (by simp; omega)] at h1
    simp only [faultyGate]
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (hlen ▸ le_rfl),
      ← hlen, Nat.sub_self]
    simp only [List.getD_cons_zero]
    rw [hm vs.length hj hBj le_rfl]
    congr 2
    funext a
    rcases ha : g.2[a.val]? with _ | w
    · rfl
    · have hw : S w := hS 0 g rfl (by simpa using hj) (by simpa using hBj) w
        (List.mem_of_getElem? ha)
      simp only [Option.elim]
      rcases Nat.lt_or_ge w vs.length with hw' | hw'
      · exact hE w hw hw'
      · rw [List.getD_eq_default _ _ hw', List.getD_eq_default _ _ (hlen ▸ hw')]

/-- **Congruence with free signals, in one cycle.** If every gate in `S` outside `B` reads only
signals of `S`, two faulty cycles agree on `S` when they agree on the inputs, flip-flop outputs
and fault maps of `S` outside `B` and on the values of `B`. -/
theorem getD_faultySignals_congr (S B : ℕ → Prop)
    (hS : ∀ i g, N.gates[i]? = some g → S (N.inputs + N.regs + i) →
      ¬ B (N.inputs + N.regs + i) → ∀ w ∈ g.2, S w)
    {m m' : ℕ → Bool → Bool} {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hm : ∀ j, S j → ¬ B j → m j = m' j)
    (hu : ∀ i : Fin N.inputs, S i → ¬ B i → u i = u' i)
    (hx : ∀ i : Fin N.regs, S (N.inputs + i) → ¬ B (N.inputs + i) → x i = x' i)
    (hB : ∀ j, B j →
      (N.faultySignals m u x).getD j false = (N.faultySignals m' u' x').getD j false) :
    ∀ j, S j → (N.faultySignals m u x).getD j false = (N.faultySignals m' u' x').getD j false := by
  refine getD_foldl_faultyGate_congr S B N.gates _ _ (by simp) (by simpa using hS)
    (fun j hj hnj _ => hm j hj hnj) (fun j hj hlt => ?_) hB
  simp only [List.length_append, List.length_ofFn] at hlt
  have e : ∀ (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs),
      (List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i)).getD j false =
        (N.faultySignals m u x).getD j false := fun m u x => by
    rw [faultySignals, getD_foldl_faultyGate_of_lt _ _ _ (by simpa using hlt)]
  rw [e, e]
  by_cases hBj : B j
  · exact hB j hBj
  rw [getD_faultySignals_of_lt _ _ _ _ hlt, getD_faultySignals_of_lt _ _ _ _ hlt]
  split_ifs with h1 h2
  · rw [hu ⟨j, h1⟩ hj hBj, hm j hj hBj]
  · have hj' : N.inputs + (j - N.inputs) = j := by omega
    rw [hx ⟨j - N.inputs, h2⟩ (by simpa [hj'] using hj) (by simpa [hj'] using hBj),
      hm j hj hBj]
  · rfl

/-- **Equal boundary traces give equal data states.** Let the gates and flip-flops of a set `D`
read only `D` and a boundary `B`. Two runs whose inputs, initial states and fault maps agree on
`D`, and whose signals agree on `B` in every cycle before `t`, have the same flip-flops of `D` in
cycle `t`. -/
theorem faultyStates_congr_of_boundary (D B : ℕ → Prop)
    (hD : ∀ i g, N.gates[i]? = some g → D (N.inputs + N.regs + i) → ∀ w ∈ g.2, D w ∨ B w)
    (hnext : ∀ i : Fin N.regs, D (N.inputs + i) → D (N.next.getD i 0) ∨ B (N.next.getD i 0))
    {m m' : ℕ → ℕ → Bool → Bool} {us us' : ℕ → BitString N.inputs} {x x' : BitString N.regs}
    (hm : ∀ t j, D j → ¬ B j → m t j = m' t j)
    (hu : ∀ t (i : Fin N.inputs), D i → ¬ B i → us t i = us' t i)
    (hx : ∀ i : Fin N.regs, D (N.inputs + i) → ¬ B (N.inputs + i) → x i = x' i) :
    ∀ t, (∀ t' < t, ∀ j, B j → (N.faultyTrace m us x t').getD j false =
        (N.faultyTrace m' us' x' t').getD j false) →
      ∀ i : Fin N.regs, D (N.inputs + i) → ¬ B (N.inputs + i) →
        N.faultyStates m us x t i = N.faultyStates m' us' x' t i := by
  intro t
  induction t with
  | zero => intro _; exact hx
  | succ t ih =>
    intro hB i hi _
    exact N.getD_faultySignals_congr (fun j => D j ∨ B j) B
      (fun k g hg hk hnk => hD k g hg (hk.resolve_right hnk))
      (m := m t) (m' := m' t) (u := us t) (u' := us' t)
      (x := N.faultyStates m us x t) (x' := N.faultyStates m' us' x' t)
      (fun j hj hnj => hm t j (hj.resolve_right hnj) hnj)
      (fun k hk hnk => hu t k (hk.resolve_right hnk) hnk)
      (fun k hk hnk => ih (fun t' ht' => hB t' (by omega)) k (hk.resolve_right hnk) hnk)
      (hB t (by omega)) _ (hnext i hi)

/-! ### A closed prefix -/

/-- Whether signal `w` of `N` is in the prefix of the first `ci` inputs, `cr` flip-flops and `cg`
gates. -/
def inPrefix (ci cr cg w : ℕ) : Bool :=
  w < ci || (N.inputs ≤ w && w < N.inputs + cr) ||
    (N.inputs + N.regs ≤ w && w < N.inputs + N.regs + cg)

/-- The number in the prefix netlist of the signal `w` of `N` (meaningful in the prefix). -/
def toPrefix (ci cr w : ℕ) : ℕ :=
  if w < N.inputs then w
  else if w < N.inputs + N.regs then w - N.inputs + ci
  else w - (N.inputs + N.regs) + ci + cr

/-- The signal of `N` with the number `j` in the prefix netlist. -/
def ofPrefix (ci cr j : ℕ) : ℕ :=
  if j < ci then j
  else if j < ci + cr then j - ci + N.inputs
  else j - (ci + cr) + (N.inputs + N.regs)

/-- **The prefix netlist**: the first `ci` inputs, `cr` flip-flops and `cg` gates of `N`,
renumbered. -/
def restrict (ci cr cg : ℕ) : Netlist where
  inputs := ci
  next := (N.next.take cr).map (N.toPrefix ci cr)
  gates := (N.gates.take cg).map fun g => (g.1, g.2.map (N.toPrefix ci cr))

/-- **The prefix is closed**: its gates read only signals of the prefix, and its flip-flops are
fed by signals of the prefix. -/
def prefixClosed (ci cr cg : ℕ) : Bool :=
  decide (ci ≤ N.inputs) && decide (cr ≤ N.regs) && decide (cg ≤ N.gates.length) &&
    (N.gates.take cg).all (fun g => g.2.all (N.inPrefix ci cr cg)) &&
    (N.next.take cr).all (N.inPrefix ci cr cg)

/-- The inputs of the prefix netlist. -/
def restrictU (ci cr cg : ℕ) (u : BitString N.inputs) : BitString (N.restrict ci cr cg).inputs :=
  fun i => if h : i.val < N.inputs then u ⟨i, h⟩ else false

theorem regs_restrict (ci cr cg : ℕ) : (N.restrict ci cr cg).regs = min cr N.regs := by
  simp [restrict, regs]

/-- The state of the prefix netlist. -/
def restrictX (ci cr cg : ℕ) (x : BitString N.regs) : BitString (N.restrict ci cr cg).regs :=
  fun i => x ⟨i, lt_of_lt_of_le i.isLt (by rw [regs_restrict]; exact min_le_right _ _)⟩

/-- The fault map of the prefix netlist. -/
def restrictM (ci cr : ℕ) (m : ℕ → Bool → Bool) : ℕ → Bool → Bool :=
  fun j => m (N.ofPrefix ci cr j)

section Prefix

variable {N} {ci cr cg : ℕ}

theorem prefixClosed_iff : N.prefixClosed ci cr cg = true ↔
    ci ≤ N.inputs ∧ cr ≤ N.regs ∧ cg ≤ N.gates.length ∧
      (∀ g ∈ N.gates.take cg, ∀ w ∈ g.2, N.inPrefix ci cr cg w = true) ∧
      ∀ w ∈ N.next.take cr, N.inPrefix ci cr cg w = true := by
  simp [prefixClosed, and_assoc]

theorem ofPrefix_toPrefix (hci : ci ≤ N.inputs) (_hcr : cr ≤ N.regs) {w : ℕ}
    (hw : N.inPrefix ci cr cg w = true) : N.ofPrefix ci cr (N.toPrefix ci cr w) = w := by
  simp only [inPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  unfold ofPrefix toPrefix
  split_ifs <;> omega

theorem toPrefix_lt_iff (hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs) {w k : ℕ}
    (hw : N.inPrefix ci cr cg w = true) (_hk : k ≤ cg) :
    N.toPrefix ci cr w < ci + cr + k ↔ w < N.inputs + N.regs + k := by
  simp only [inPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  unfold toPrefix
  split_ifs <;> omega

theorem ofPrefix_lt (hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs) {j k : ℕ} (hj : j < ci + cr + k) :
    N.ofPrefix ci cr j < N.inputs + N.regs + k := by
  unfold ofPrefix
  split_ifs <;> omega

/-- The gates of the prefix, after `k` of them: they compute the values of `N`'s gates. -/
private theorem getD_foldl_restrict (hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs)
    (m : ℕ → Bool → Bool) :
    ∀ (gs : List (Op × List ℕ)) (k : ℕ) (E E' : List Bool), E.length = ci + cr + k →
      E'.length = N.inputs + N.regs + k → k + gs.length ≤ cg →
      (∀ g ∈ gs, ∀ w ∈ g.2, N.inPrefix ci cr cg w = true) →
      (∀ j < E.length, E.getD j false = E'.getD (N.ofPrefix ci cr j) false) →
      ∀ j < E.length + gs.length,
        ((gs.map fun g => (g.1, g.2.map (N.toPrefix ci cr))).foldl
          (faultyGate (N.restrictM ci cr m)) E).getD j false =
          (gs.foldl (faultyGate m) E').getD (N.ofPrefix ci cr j) false := by
  intro gs
  induction gs with
  | nil =>
    intro k E E' _ _ _ _ hE j hj
    exact hE j (by simpa using hj)
  | cons g gs ih =>
    intro k E E' hE hE' hk hgs hEE j hj
    refine ih (k + 1) _ _ (by simp [hE]; omega) (by simp [hE']; omega) (by simp at hk; omega)
      (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) (fun j hj' => ?_) j
      (by simp at hj ⊢; omega)
    simp only [length_faultyGate] at hj'
    have hlt := ofPrefix_lt (N := N) hci hcr (k := k) (j := j)
    rcases Nat.lt_or_ge j E.length with h | h
    · simp only [faultyGate]
      rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (by rw [hE']; exact hlt (hE ▸ h))]
      exact hEE j h
    have hj : j = ci + cr + k := by omega
    have hof : N.ofPrefix ci cr j = E'.length := by
      rw [hj, hE']; unfold ofPrefix; split_ifs <;> omega
    simp only [faultyGate]
    rw [List.getD_append_right _ _ _ _ (by omega), hof, List.getD_append_right _ _ _ _ le_rfl,
      show j - E.length = 0 by omega, Nat.sub_self]
    simp only [List.getD_cons_zero, restrictM]
    rw [show E.length = j by omega, hof]
    congr 2
    funext a
    simp only [List.getElem?_map]
    rcases ha : g.2[a.val]? with _ | w
    · rfl
    · have hw := hgs g (List.mem_cons_self) w (List.mem_of_getElem? ha)
      simp only [Option.map_some, Option.elim]
      have hiff := toPrefix_lt_iff (N := N) hci hcr hw (k := k) (by simp at hk; omega)
      rcases Nat.lt_or_ge (N.toPrefix ci cr w) E.length with h1 | h1
      · rw [hEE _ h1, ofPrefix_toPrefix hci hcr hw]
      · rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ (by omega)]

/-- **The prefix netlist computes the prefix's signals**, in one faulty cycle. -/
theorem getD_faultySignals_restrict (h : N.prefixClosed ci cr cg = true) (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) {j : ℕ} (hj : j < ci + cr + cg) :
    ((N.restrict ci cr cg).faultySignals (N.restrictM ci cr m) (N.restrictU ci cr cg u)
      (N.restrictX ci cr cg x)).getD j false =
      (N.faultySignals m u x).getD (N.ofPrefix ci cr j) false := by
  obtain ⟨hci, hcr, hcg, hgs, -⟩ := prefixClosed_iff.1 h
  have hreg : (N.restrict ci cr cg).regs = cr := by rw [regs_restrict]; omega
  have hlen : (N.gates.take cg).length = cg := by simp; omega
  set E := List.ofFn (fun i => N.restrictM ci cr m i (N.restrictU ci cr cg u i)) ++
    List.ofFn fun i => N.restrictM ci cr m ((N.restrict ci cr cg).inputs + i)
      (N.restrictX ci cr cg x i) with hEdef
  set E' := List.ofFn (fun i => m i (u i)) ++ List.ofFn fun i => m (N.inputs + i) (x i)
    with hE'def
  have hE : E.length = ci + cr + 0 := by simp [E, hreg]; rfl
  have hE' : E'.length = N.inputs + N.regs + 0 := by simp [E']
  -- the inputs and flip-flop outputs of the prefix are those of `N`
  have hinit : ∀ j < E.length, E.getD j false = E'.getD (N.ofPrefix ci cr j) false := by
    intro j hj
    rw [hE] at hj
    have e1 : E.getD j false = ((N.restrict ci cr cg).faultySignals (N.restrictM ci cr m)
        (N.restrictU ci cr cg u) (N.restrictX ci cr cg x)).getD j false := by
      rw [faultySignals, getD_foldl_faultyGate_of_lt _ _ _ (by rw [hE]; omega)]
    have hlt : N.ofPrefix ci cr j < N.inputs + N.regs := by
      have := ofPrefix_lt (N := N) hci hcr (k := 0) hj; simpa using this
    have e2 : E'.getD (N.ofPrefix ci cr j) false =
        (N.faultySignals m u x).getD (N.ofPrefix ci cr j) false := by
      rw [faultySignals, getD_foldl_faultyGate_of_lt _ _ _ (by rw [hE']; omega)]
    rw [e1, e2, getD_faultySignals_of_lt _ _ _ _ (by rw [hreg]; exact hj),
      getD_faultySignals_of_lt _ _ _ _ hlt]
    by_cases h1 : j < ci
    · have hof : N.ofPrefix ci cr j = j := by simp [ofPrefix, h1]
      have h1' : j < (N.restrict ci cr cg).inputs := h1
      have h3 : N.ofPrefix ci cr j < N.inputs := by omega
      simp only [h1', h3, ↓reduceDIte, restrictU, restrictM, show j < N.inputs by omega]
      congr 2
      simp [hof]
    · have h1' : ¬ j < (N.restrict ci cr cg).inputs := h1
      have hof : N.ofPrefix ci cr j = j - ci + N.inputs := by
        unfold ofPrefix; split_ifs <;> omega
      have h2 : j - (N.restrict ci cr cg).inputs < (N.restrict ci cr cg).regs := by
        rw [hreg]; change j - ci < cr; omega
      have h3 : ¬ N.ofPrefix ci cr j < N.inputs := by omega
      have h4 : N.ofPrefix ci cr j - N.inputs < N.regs := by omega
      simp only [h1', h2, h3, h4, ↓reduceDIte, restrictX, restrictM]
      congr 2
      ext
      change j - ci = N.ofPrefix ci cr j - N.inputs
      omega
  have key := getD_foldl_restrict hci hcr m (N.gates.take cg) 0 E E' hE hE' (by omega) hgs
    hinit j (by rw [hE, hlen]; omega)
  have hsplit : N.faultySignals m u x = (N.gates.drop cg).foldl (faultyGate m)
      ((N.gates.take cg).foldl (faultyGate m) E') := by
    rw [faultySignals, ← List.foldl_append, List.take_append_drop]
  have hlt : N.ofPrefix ci cr j < ((N.gates.take cg).foldl (faultyGate m) E').length := by
    rw [length_foldl_faultyGate, hE', hlen]; exact ofPrefix_lt hci hcr hj
  rw [hsplit, getD_foldl_faultyGate_of_lt m (N.gates.drop cg) _ hlt, ← key]
  rfl

/-- **The prefix netlist steps as `N`** on the prefix's flip-flops. -/
theorem faultyStep_restrict (h : N.prefixClosed ci cr cg = true) (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) :
    (N.restrict ci cr cg).faultyStep (N.restrictM ci cr m) (N.restrictU ci cr cg u)
      (N.restrictX ci cr cg x) = N.restrictX ci cr cg (N.faultyStep m u x) := by
  obtain ⟨hci, hcr, -, -, hnext⟩ := prefixClosed_iff.1 h
  funext i
  have hi : i.val < cr := by
    have h1 := i.isLt
    have h2 := regs_restrict N ci cr cg
    omega
  have hiN : i.val < N.next.length := by change i.val < N.regs; omega
  have hw : N.inPrefix ci cr cg (N.next.getD i 0) = true :=
    hnext _ (by rw [List.getD_eq_getElem _ _ hiN]; exact List.mem_take_iff_getElem.2 ⟨i, by
      simp; omega, rfl⟩)
  have hC : (N.restrict ci cr cg).next.getD i 0 = N.toPrefix ci cr (N.next.getD i 0) := by
    simp only [restrict]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hiN]
    simp
  have hlt : N.toPrefix ci cr (N.next.getD i 0) < ci + cr + cg := by
    rw [toPrefix_lt_iff hci hcr hw le_rfl]
    simp only [inPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
    omega
  simp only [faultyStep, restrictX]
  rw [hC, getD_faultySignals_restrict h m u x hlt, ofPrefix_toPrefix hci hcr hw]

/-- **The runs of the prefix netlist are the prefix of the runs of `N`.** -/
theorem faultyStates_restrict (h : N.prefixClosed ci cr cg = true) (m : ℕ → ℕ → Bool → Bool)
    (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    (N.restrict ci cr cg).faultyStates (fun t => N.restrictM ci cr (m t))
      (fun t => N.restrictU ci cr cg (us t)) (N.restrictX ci cr cg x) t =
      N.restrictX ci cr cg (N.faultyStates m us x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [faultyStates_succ, faultyStates_succ, ih, faultyStep_restrict h]

/-- **The signals of the runs of the prefix netlist** are those of `N` on the prefix. -/
theorem getD_faultyTrace_restrict (h : N.prefixClosed ci cr cg = true) (m : ℕ → ℕ → Bool → Bool)
    (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) {j : ℕ}
    (hj : j < ci + cr + cg) :
    ((N.restrict ci cr cg).faultyTrace (fun t => N.restrictM ci cr (m t))
      (fun t => N.restrictU ci cr cg (us t)) (N.restrictX ci cr cg x) t).getD j false =
      (N.faultyTrace m us x t).getD (N.ofPrefix ci cr j) false := by
  rw [faultyTrace, faultyStates_restrict h, faultyTrace, getD_faultySignals_restrict h _ _ _ hj]

theorem toPrefix_ofPrefix (hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs) {j : ℕ}
    (_hj : j < ci + cr + cg) : N.toPrefix ci cr (N.ofPrefix ci cr j) = j := by
  unfold ofPrefix toPrefix
  split_ifs <;> omega

theorem inPrefix_ofPrefix (_hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs) {j : ℕ}
    (hj : j < ci + cr + cg) : N.inPrefix ci cr cg (N.ofPrefix ci cr j) = true := by
  simp only [inPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold ofPrefix
  split_ifs <;> omega

theorem le_ofPrefix (_hci : ci ≤ N.inputs) (_hcr : cr ≤ N.regs) {j : ℕ}
    (hj : ci + cr + cg ≤ j) : N.inputs + N.regs + cg ≤ N.ofPrefix ci cr j := by
  unfold ofPrefix
  split_ifs <;> omega

/-- In the prefix, `ofPrefix` hits a signal `w` of the prefix exactly at `toPrefix w`. -/
theorem ofPrefix_eq_iff (hci : ci ≤ N.inputs) (hcr : cr ≤ N.regs) {w : ℕ}
    (hw : N.inPrefix ci cr cg w = true) (j : ℕ) :
    N.ofPrefix ci cr j = w ↔ j = N.toPrefix ci cr w := by
  constructor
  · rintro rfl
    rcases Nat.lt_or_ge j (ci + cr + cg) with h | h
    · exact (toPrefix_ofPrefix hci hcr h).symm
    · have := le_ofPrefix (N := N) (cg := cg) hci hcr h
      simp only [inPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
      omega
  · rintro rfl
    exact ofPrefix_toPrefix hci hcr hw

/-- **The runs of a netlist equal to the prefix netlist** are those of `N` on the prefix, for
maps, inputs and state given pointwise. -/
theorem getD_faultyTrace_of_restrict {C : Netlist} (hC : N.restrict ci cr cg = C)
    (h : N.prefixClosed ci cr cg = true) {m : ℕ → ℕ → Bool → Bool} {us : ℕ → BitString N.inputs}
    {x : BitString N.regs} {mC : ℕ → ℕ → Bool → Bool} {usC : ℕ → BitString C.inputs}
    {xC : BitString C.regs} (hm : ∀ t j, mC t j = m t (N.ofPrefix ci cr j))
    (hu : ∀ t (i : Fin C.inputs) (hi : i.val < N.inputs), usC t i = us t ⟨i, hi⟩)
    (hx : ∀ (i : Fin C.regs) (hi : i.val < N.regs), xC i = x ⟨i, hi⟩) (t : ℕ) {j : ℕ}
    (hj : j < ci + cr + cg) :
    (C.faultyTrace mC usC xC t).getD j false =
      (N.faultyTrace m us x t).getD (N.ofPrefix ci cr j) false := by
  subst hC
  obtain ⟨hci, hcr, -, -, -⟩ := prefixClosed_iff.1 h
  have e1 : mC = fun t => N.restrictM ci cr (m t) := by funext t j; exact hm t j
  have e2 : usC = fun t => N.restrictU ci cr cg (us t) := by
    funext t i
    have hi : i.val < N.inputs := lt_of_lt_of_le i.isLt hci
    simp [restrictU, hi, hu t i hi]
  have e3 : xC = N.restrictX ci cr cg x := by
    funext i
    exact hx i _
  subst e1 e2 e3
  exact getD_faultyTrace_restrict h m us x t hj

end Prefix

/-! ### Clients -/

/-- Two inputs, two flip-flops; the first flip-flop stores `s₀ ∧ s₁` (gate `s₄`), the second
stores `s₄ ⊕ s₃` (gate `s₅`, reading the second flip-flop's output). -/
private def demo : Netlist := ⟨2, [4, 5], [(.and, [0, 1]), (.xor, [4, 3])]⟩

/-- The first input, the first flip-flop and the `AND` gate form a closed prefix only with the
second input: the gate reads it. -/
private example : demo.prefixClosed 1 1 1 = false ∧ demo.prefixClosed 2 1 1 = true := by
  decide +kernel

/-- The prefix of the two inputs, the first flip-flop and the `AND` gate. -/
private example : demo.restrict 2 1 1 = ⟨2, [3], [(.and, [0, 1])]⟩ := by decide +kernel

/-- A single flip of the first flip-flop's output, in cycle `0`, is the list of one fault. -/
private example (us : ℕ → BitString 2) (x : BitString 2) :
    demo.faultyRun [⟨2, 0, .flip⟩] us x = demo.faultyStates (Fault.tamper [⟨2, 0, .flip⟩]) us x :=
  demo.faultyRun_eq_faultyStates _ _ _

/-- The first flip-flop does not depend on the second one, whatever is flipped in the
`XOR` gate. -/
private example (us : ℕ → BitString 2) (x : BitString 2) (F F' : ℕ → ℕ → Bool)
    (hF : ∀ t j, j ≠ 3 → j ≠ 5 → F t j = F' t j) (t : ℕ) :
    demo.faultyStates (fun t => flipMap (F t)) us x t ⟨0, by decide⟩ =
      demo.faultyStates (fun t => flipMap (F' t)) us x t ⟨0, by decide⟩ := by
  refine demo.faultyStates_congr_of_boundary (fun j => j ≠ 3 ∧ j ≠ 5) (fun _ => False)
    (fun i g hg hi w hw => ?_) (fun i hi => ?_) (fun t j hj _ => ?_) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) t (fun _ _ _ h => h.elim) ⟨0, by decide⟩ (by decide) (by simp)
  · left
    rcases i with _ | _ | i
    · simp only [demo, List.getElem?_cons_zero, Option.some.injEq] at hg
      subst hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega
    · exact absurd hi.2 (by decide)
    · simp [demo] at hg
  · left
    obtain ⟨k, hk⟩ := i
    obtain rfl : k = 0 := by
      by_contra hne
      obtain rfl : k = 1 := by change k < 2 at hk; omega
      exact hi.1 rfl
    change (4 : ℕ) ≠ 3 ∧ (4 : ℕ) ≠ 5
    decide
  · unfold flipMap
    rw [hF t j hj.1 hj.2]

end Cslib.Digital.Netlist
