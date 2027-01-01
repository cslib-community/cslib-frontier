/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.BlockReplay
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Foundations.Data.List.Last

/-!
# Guessing blocks of certificates on a native alternating machine

In the `GuessVerify` frame, each cell that will receive a certificate bit initially stores its
owner. Three machine steps process the cell: move from its tag, read the owner, and write the
chosen bit. Only the write depends on the choice. The tape then contains the same verifier input
as in ordinary guess-then-verify. For `L` bits, scanning and the terminator cost `3 * L + 1`
steps, and rewinding from the terminator costs `2 * L + 2` steps.

## Main results

* `Turing.MultiTapeATM.certificateBlocks_spec`: given deterministic preparation and verification,
  this machine plays the block game within `tprep + 5 * widths.sum + 3 + tverify` steps on every
  branch.
* `Turing.MultiTapeATM.computableInPolyTime_certificateBlockFrame`: the preparation word for fixed
  polynomial block widths is computable in polynomial time.

The prepared word and every filled frame have the same length `2 * widths.sum + 1 + input.length`.
A verifier timed on the filled word therefore has one polynomial input-size bound for all choices,
not just for accepting transcripts.

## Switch invariant

For every finite coin word `coins`, let `init := atm.toPTM.toNTM.initCfg input` and let
`c j := atm.toPTM.stepCoins (coins.take j) init`.
For `j ≤ coins.length`, a nondecreasing ghost index `phase : ℕ → ℕ` has `phase 0 = 0`,
`phase j ≤ widths.length - 1`, and
`atm.universal s = certificateBlockOwner first (phase j)` whenever `c j` has state `some s`.
The index is not part of the machine state.

In preparation the index is zero. At guess offset `d ≤ 3 * widths.sum`, let `p = (d + 1) / 3`.
If `p = 0`, retain zero; otherwise use the block containing cell `p - 1`, counting zero-width
blocks in its index. The write state is the first state assigned the current cell's block;
the following tag and read retain it. The cell just written is never read again in this scan.
At the terminator the index is still that of the last written cell (or zero if there was none).
The terminator step hands off to rewind, where the index becomes `widths.length - 1` and stays
there through verification and halt. Thus a jump past zero-width blocks can cost at most its
increase, including a jump to rewind past trailing empty blocks.

To bound `atm.switchCount (atm.universal atm.toPTM.initial) coins init`, charge the change
at each visited running state to the increase from the preceding index, starting at index zero
with the initial state's owner. The empty-word equation also inspects the current state: ending
the coin prefix at the first state of a new owner still counts the switch. Halt has no owner and
contributes no switch, including on padded coin words. A later rejecting output cannot erase a
switch already counted. The argument needs only the preparation equation, not acceptance or even
termination of the verifier.
-/

public section

namespace Turing.MultiTapeATM

open MultiTapeTM GuessVerify Cslib.Complexity

/-- The owner of block `i`, starting at `first`; `true` means universal. -/
def certificateBlockOwner : Bool → ℕ → Bool
  | first, 0 => first
  | first, i + 1 => certificateBlockOwner (!first) i

/-- The owner markers for alternating blocks of the given widths. A zero-width block contributes
no cells but still changes the owner of the following block. -/
def certificateBlockMarkers : Bool → List ℕ → List Bool
  | _, [] => []
  | first, n :: ns => List.replicate n first ++ certificateBlockMarkers (!first) ns

/-- Assign each writable cell its original block index. The indices are nondecreasing even when
there are empty blocks, and taking their owners gives the prepared marker word. -/
private theorem certificateBlockMarkers_ranked (first : Bool) (widths : List ℕ) :
    ∃ indices : List ℕ,
      indices.Pairwise (· ≤ ·) ∧ (∀ i ∈ indices, i < widths.length) ∧
      indices.map (certificateBlockOwner first) = certificateBlockMarkers first widths := by
  induction widths generalizing first with
  | nil => exact ⟨[], .nil, by simp, rfl⟩
  | cons n ns ih =>
    obtain ⟨js, horder, hbounds, howners⟩ := ih (!first)
    refine ⟨List.replicate n 0 ++ js.map Nat.succ, List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp
    · exact List.pairwise_map.mpr (horder.imp fun h => Nat.succ_le_succ h)
    · intro i hi j _
      rw [(List.mem_replicate.mp hi).2]
      exact Nat.zero_le j
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · simp [(List.mem_replicate.mp hj).2]
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        exact Nat.succ_lt_succ (hbounds i hi)
    · simpa only [List.map_append, List.map_replicate, List.map_map, Function.comp_def,
        certificateBlockOwner, certificateBlockMarkers] using
        congrArg (List.replicate n first ++ ·) howners

private theorem switchCount_le_of_rankedPrefix {k : ℕ} {S : Type} {input : List Bool}
    (atm : MultiTapeATM k Bool S) (owner : ℕ → Bool) (coins : List Bool)
    (c : Cfg k Bool S input) (rank : ℕ → ℕ) (base top : ℕ)
    (hstart : base ≤ rank 0) (hmono : Monotone rank)
    (hbound : ∀ j ≤ coins.length, rank j ≤ top)
    (howner : ∀ j ≤ coins.length, ∀ q,
      (atm.toPTM.stepCoins (coins.take j) c).state = some q → atm.universal q = owner (rank j)) :
    atm.switchCount (owner base) coins c ≤ top - base := by
  have charge (i j : ℕ) (hij : i ≤ j) :
      (if owner j = owner i then 0 else 1) ≤ j - i := by
    by_cases h : i = j
    · subst j
      simp
    · have hlt : i < j := lt_of_le_of_ne hij h
      split <;> omega
  induction coins generalizing c rank base with
  | nil =>
    cases hs : c.state with
    | none => simp [switchCount, hs]
    | some q =>
      have hq := howner 0 (Nat.zero_le _) q (by simpa using hs)
      have htop := hbound 0 (Nat.zero_le _)
      simpa only [switchCount, hs, hq] using
        (charge base (rank 0) hstart).trans (Nat.sub_le_sub_right htop base)
  | cons b w ih =>
    cases hs : c.state with
    | none => simp [switchCount, hs]
    | some q =>
      have hq := howner 0 (Nat.zero_le _) q (by simpa using hs)
      have htop := hbound 0 (Nat.zero_le _)
      have htail := ih (c := atm.next b c) (rank := fun j => rank (j + 1))
        (base := rank 0) (hmono (Nat.zero_le _))
        (fun _ _ hij => hmono (Nat.add_le_add_right hij 1))
        (fun j hj => hbound (j + 1) (by simpa only [List.length_cons] using Nat.succ_le_succ hj))
        (fun j hj q' hs' => howner (j + 1)
          (by simpa only [List.length_cons] using Nat.succ_le_succ hj) q'
          (by simpa only [List.take_succ_cons, atm.stepCoins_cons] using hs'))
      simp only [switchCount, hs, hq]
      have hcharge := charge base (rank 0) hstart
      omega

private theorem stepCoins_eq_trace {k : ℕ} {S : Type} {input : List Bool}
    (atm : MultiTapeATM k Bool S) (trace : ℕ → Cfg k Bool S input) (coins : List Bool)
    (hnext : ∀ j < coins.length, ∀ b, atm.next b (trace j) = trace (j + 1)) :
    atm.toPTM.stepCoins coins (trace 0) = trace coins.length := by
  induction coins generalizing trace with
  | nil => rfl
  | cons b coins ih =>
    rw [atm.stepCoins_cons, hnext 0 (by simp) b]
    exact ih (fun j => trace (j + 1)) fun j hj b' =>
      hnext (j + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hj) b'

section Phases

variable {k : ℕ} {S₁ S₂ : Type} {B : Fin k} {prep : MultiTapeTM k Bool S₁}
  {verify : MultiTapeTM k Bool S₂} {input : List Bool} {first last : Bool}

private noncomputable def atFrame (B : Fin k) (verify : MultiTapeTM k Bool S₂)
    (input done todo : List Bool) (state : GuessState) (offset : ℕ) :
    Cfg k Bool (S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂) input :=
  lift S₁ B verify (cfg B (some state) (delimit (done ++ todo) ++ input) (2 * done.length + offset))

private theorem next_marker_tag (done todo : List Bool) (previous u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.tag previous) 0) =
    atFrame B verify input done (u :: todo) (.read previous) 1 := by
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  apply congrArg (lift S₁ B verify)
  rw [MultiTapeTM.step_of_state rfl]
  simp only [guess, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, cfg, Function.update_self,
    tapeOfList_ofNat, Nat.add_zero, getElem?_delimit_append_cons]
  tm_step

private theorem next_marker_read (done todo : List Bool) (previous u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.read previous) 1) =
    atFrame B verify input done (u :: todo) (.move u) 1 := by
  have hread : (delimit (done ++ u :: todo) ++ input)[2 * done.length + 1]? = some u := by
    rw [delimit_append_cons, List.append_assoc,
      List.getElem?_append_right (by rw [length_flatMap_pair]; omega), length_flatMap_pair]
    simp
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  apply congrArg (lift S₁ B verify)
  rw [MultiTapeTM.step_of_state rfl]
  simp only [guess, MultiTapeTM.tr_ofTr, Cfg.workTapeSymbols, cfg, Function.update_self,
    tapeOfList_ofNat, hread]
  tm_step

private theorem next_marker_write (done todo : List Bool) (u b : Bool) :
    (guessVerify B prep verify (.markers first last)).next b
      (atFrame B verify input done (u :: todo) (.move u) 1) =
    atFrame B verify input (done ++ [b]) todo (.tag u) 0 := by
  unfold atFrame
  rw [next_lift (by simp [cfg]) _ (.markers first last)]
  let w := delimit (done ++ u :: todo) ++ input
  have hstep : (guess B b (.markers first last)).step
      (cfg (input := input) B (some (.move u)) w (2 * done.length + 1)) =
      cfg B (some (.tag u)) (w.set (2 * done.length + 1) b) (2 * done.length + 1 + 1) := by
    rw [MultiTapeTM.step_of_state rfl]
    simp only [guess, MultiTapeTM.tr_ofTr, cfg]
    tm_step [tapeOfList_set w (lt_length_delimit_append_cons done todo input u)]
  rw [hstep, show w.set (2 * done.length + 1) b = delimit (done ++ b :: todo) ++ input from
    set_delimit_append_cons done todo input u b,
    show 2 * done.length + 1 + 1 = 2 * (done ++ [b]).length + 0 by
      simp only [List.length_append, List.length_singleton]
      omega]
  simp only [List.append_assoc, List.singleton_append]

/-- Three coins per marker fill a prefix of the frame and retain its last owner, or the
incoming owner for an empty prefix. If no markers remain, one more coin enters rewind. -/
private theorem stepCoins_markerPrefix (markers rest done : List Bool) (previous : Bool)
    (coins : List Bool) (hlen : coins.length = 3 * markers.length) :
    let atm := guessVerify B prep verify (.markers first last)
    let start := atFrame B verify input done (markers ++ rest) (.tag previous) 0
    ∃ filled : List Bool, filled.length = markers.length ∧
      atm.toPTM.stepCoins coins start =
        atFrame B verify input (done ++ filled) rest (.tag (markers.getLastD previous)) 0 ∧
      (rest = [] → ∀ b : Bool, atm.toPTM.stepCoins (coins ++ [b]) start =
        lift S₁ B verify (cfg B none (delimit (done ++ filled) ++ input)
          (2 * (done ++ filled).length))) := by
  have hscan (ms : List Bool) : ∀ (done : List Bool) (previous : Bool) (coins : List Bool),
      coins.length = 3 * ms.length →
      ∃ filled : List Bool, filled.length = ms.length ∧
        (guessVerify B prep verify (.markers first last)).toPTM.stepCoins coins
          (atFrame B verify input done (ms ++ rest) (.tag previous) 0) =
        atFrame B verify input (done ++ filled) rest (.tag (ms.getLastD previous)) 0 := by
    induction ms with
    | nil =>
      intro done previous coins hc
      obtain rfl : coins = [] := List.length_eq_zero_iff.mp (by simpa using hc)
      refine ⟨[], rfl, ?_⟩
      simp only [MultiTapePTM.stepCoins_nil, List.nil_append, List.append_nil, List.getLastD_nil]
    | cons u ms ih =>
      intro done previous coins hc
      rcases coins with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b, coins⟩⟩⟩ <;>
        simp only [List.length_cons, List.length_nil] at hc <;> try omega
      obtain ⟨filled, hlen', hrun⟩ := ih (done ++ [b]) u coins (by omega)
      refine ⟨b :: filled, by simp only [List.length_cons, hlen'], ?_⟩
      simpa only [List.cons_append, MultiTapeATM.stepCoins_cons, next_marker_tag,
        next_marker_read, next_marker_write, List.getLastD_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using hrun
  dsimp only
  obtain ⟨filled, hlen', hrun⟩ := hscan markers done previous coins hlen
  refine ⟨filled, hlen', hrun, ?_⟩
  rintro rfl b
  rw [MultiTapePTM.stepCoins_append, hrun, MultiTapeATM.stepCoins_cons, MultiTapePTM.stepCoins_nil]
  simpa only [atFrame, List.append_nil, Nat.add_zero] using
    next_lift_halt (B := B) (prep := prep) (verify := verify) (input := input)
      (done ++ filled) (markers.getLastD previous) b (.markers first last)

private theorem markerScan_owner (markers coins : List Bool)
    (hlen : coins.length ≤ 3 * markers.length)
    {q : S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂}
    (hs : ((guessVerify B prep verify (.markers first last)).toPTM.stepCoins coins
      (atFrame B verify input [] markers (.tag first) 0)).state = some q) :
    (guessVerify B prep verify (.markers first last)).universal q =
      (markers.take ((coins.length + 1) / 3)).getLastD first := by
  let atm := guessVerify B prep verify (.markers first last)
  let i := coins.length / 3
  have hlo : 3 * i ≤ coins.length := by dsimp [i]; omega
  have hhi : coins.length < 3 * i + 3 := by dsimp [i]; omega
  have hi : i ≤ markers.length := by omega
  obtain ⟨filled, _, hscan, _⟩ := stepCoins_markerPrefix
    (B := B) (prep := prep) (verify := verify) (input := input) (first := first) (last := last)
    (markers.take i) (markers.drop i) [] first (coins.take (3 * i))
    (by rw [List.length_take_of_le hlo, List.length_take_of_le hi])
  simp only [List.take_append_drop, List.nil_append] at hscan
  rw [← List.take_append_drop (3 * i) coins, MultiTapePTM.stepCoins_append, hscan] at hs
  cases htail : coins.drop (3 * i) with
  | nil =>
    have hleft : coins.length - 3 * i = 0 := by
      rw [← List.length_drop, htail, List.length_nil]
    simp only [htail, MultiTapePTM.stepCoins_nil] at hs
    change some (.inr (.inl (.tag ((markers.take i).getLastD first)))) = some q at hs
    cases hs
    rw [show (coins.length + 1) / 3 = i by omega]
    rfl
  | cons b tail =>
    have hleft : coins.length - 3 * i = tail.length + 1 := by
      rw [← List.length_drop, htail, List.length_cons]
    have hi' : i < markers.length := by omega
    rw [htail, List.drop_eq_getElem_cons hi', MultiTapeATM.stepCoins_cons, next_marker_tag] at hs
    cases tail with
    | nil =>
      rw [MultiTapePTM.stepCoins_nil] at hs
      change some (.inr (.inl (.read ((markers.take i).getLastD first)))) = some q at hs
      cases hs
      rw [show (coins.length + 1) / 3 = i by simp only [List.length_nil] at hleft; omega]
      rfl
    | cons b' tail =>
      simp only [List.length_cons] at hleft
      obtain rfl : tail = [] := List.length_eq_zero_iff.mp (by omega)
      rw [MultiTapeATM.stepCoins_cons, next_marker_read, MultiTapePTM.stepCoins_nil] at hs
      change some (.inr (.inl (.move markers[i]))) = some q at hs
      cases hs
      rw [show (coins.length + 1) / 3 = i + 1 by omega,
        List.take_succ_eq_append_getElem hi', List.getLastD_append]
      rfl

private theorem markerRewind_owner (markers coins : List Bool)
    (hlen : 3 * markers.length < coins.length)
    {q : S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂}
    (hs : ((guessVerify B prep verify (.markers first last)).toPTM.stepCoins coins
      (atFrame B verify input [] markers (.tag first) 0)).state = some q) :
    (guessVerify B prep verify (.markers first last)).universal q = last := by
  let atm := guessVerify B prep verify (.markers first last)
  let n := 3 * markers.length
  have hn : n < coins.length := hlen
  obtain ⟨filled, _, _, henter⟩ := stepCoins_markerPrefix
    (B := B) (prep := prep) (verify := verify) (input := input) (first := first) (last := last)
    markers [] [] first (coins.take n) (List.length_take_of_le hn.le)
  have hstart := henter rfl coins[n]
  simp only [List.append_nil, List.nil_append] at hstart
  rw [← List.take_succ_eq_append_getElem hn] at hstart
  rw [← List.take_append_drop (n + 1) coins, MultiTapePTM.stepCoins_append, hstart] at hs
  let c : Cfg k Bool (RewindWorkState ⊕ S₂) input :=
    cfg B (some (rewindVerify B verify).q₀) (delimit filled ++ input) (2 * filled.length)
  let trace (j : ℕ) := (machine B prep verify false (.markers first last)).step^[j]
    ((c.mapState (Option.map .inr)).mapState (Option.map .inr))
  change (atm.toPTM.stepCoins (coins.drop (n + 1)) (trace 0)).state = some q at hs
  rw [stepCoins_eq_trace atm trace _ (fun j _ b =>
    next_iterate_mapState_inr (B := B) (prep := prep) (verify := verify) c j b
      (.markers first last))] at hs
  change ((machine B prep verify false (.markers first last)).runFrom
    ((c.mapState (Option.map .inr)).mapState (Option.map .inr))
    (coins.drop (n + 1)).length).state = some q at hs
  rw [machine, runFrom_combine_right, runFrom_combine_right] at hs
  let suffix := (rewindVerify B verify).runFrom c (coins.drop (n + 1)).length
  change Option.map Sum.inr (Option.map Sum.inr suffix.state) = some q at hs
  obtain ⟨mid, hmid, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp hmid
  rfl

private theorem certificateBlockMarkers_prefixRanks (first : Bool) (widths : List ℕ) :
    let markers := certificateBlockMarkers first widths
    ∃ rankAt : ℕ → ℕ, rankAt 0 = 0 ∧ Monotone rankAt ∧
      (∀ j, rankAt j ≤ widths.length - 1) ∧
      ∀ p ≤ markers.length,
        (markers.take p).getLastD first = certificateBlockOwner first (rankAt p) := by
  dsimp only
  let top := widths.length - 1
  let markers := certificateBlockMarkers first widths
  obtain ⟨indices, horder, hbounds, howners⟩ := certificateBlockMarkers_ranked first widths
  have hlen : indices.length = markers.length := by
    simpa only [List.length_map] using congrArg List.length howners
  let rankAt : ℕ → ℕ
    | 0 => 0
    | i + 1 => indices.getD i top
  have hget_out (i : ℕ) (hi : indices.length ≤ i) : indices.getD i top = top := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]
  have hget_le (i : ℕ) : indices.getD i top ≤ top := by
    by_cases hi : i < indices.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hlt := hbounds _ (List.getElem_mem hi)
      dsimp [top]
      omega
    · rw [hget_out i (by omega)]
  have hrankAt_bound (p : ℕ) : rankAt p ≤ top := by
    cases p with
    | zero => exact Nat.zero_le _
    | succ i => exact hget_le i
  have hrankAt_mono : Monotone rankAt := by
    intro p q hpq
    cases p with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases q with
      | zero => omega
      | succ j =>
        change indices.getD i top ≤ indices.getD j top
        by_cases hj : j < indices.length
        · have hi : i < indices.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hj, Option.getD_some]
          rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hij
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp horder i j hi hj hij
        · rw [hget_out j (by omega)]
          exact hget_le i
  refine ⟨rankAt, rfl, hrankAt_mono, hrankAt_bound, ?_⟩
  intro p hp
  change p ≤ markers.length at hp
  cases p with
  | zero => rfl
  | succ i =>
    have hm : i < markers.length := by omega
    have hi : i < indices.length := by omega
    change (markers.take (i + 1)).getLastD first = _
    rw [List.take_succ_eq_append_getElem hm, List.getLastD_append]
    change markers[i] = certificateBlockOwner first (indices.getD i top)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have h := congrArg (fun xs : List Bool => xs[i]?) howners
    change (indices.map (certificateBlockOwner first))[i]? = markers[i]? at h
    simpa only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hm,
      Option.map_some, Option.some.injEq] using h.symm

private theorem certificateBlocks_rankedPrefix (first : Bool) (widths : List ℕ) {tprep : ℕ}
    (hprep : prep.runFrom (Cfg.init prep.q₀ input) tprep = wordsCfg input none
      (Function.update (fun _ => []) B (delimit (certificateBlockMarkers first widths) ++ input))
      []) :
    let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
    let atm := guessVerify B prep verify mode
    let init := atm.toPTM.toNTM.initCfg input
    ∃ rank : ℕ → ℕ, rank 0 = 0 ∧ Monotone rank ∧ (∀ j, rank j ≤ widths.length - 1) ∧
      ∀ (coins : List Bool) (j : ℕ), j ≤ coins.length → ∀ q,
        (atm.toPTM.stepCoins (coins.take j) init).state = some q →
        atm.universal q = certificateBlockOwner first (rank j) := by
  dsimp only
  let top := widths.length - 1
  let mode := GuessMode.markers first (certificateBlockOwner first top)
  let atm := guessVerify B prep verify mode
  let init := atm.toPTM.toNTM.initCfg input
  let markers := certificateBlockMarkers first widths
  obtain ⟨rankAt, hzero, hrankAt_mono, hrankAt_bound, hownerAt⟩ :=
    certificateBlockMarkers_prefixRanks first widths
  change ∀ p ≤ markers.length,
    (markers.take p).getLastD first = certificateBlockOwner first (rankAt p) at hownerAt
  obtain ⟨u, huLe, hu⟩ := exists_haltsAt (tm := prep) (cfg := Cfg.init prep.q₀ input)
    (t := tprep) (by rw [hprep]; rfl)
  obtain ⟨hdet, hstart⟩ := prepare_spec (verify := verify) hu
    ((hu.runFrom_eq huLe).symm.trans hprep) mode
  change (machine B prep verify false mode).runFrom init u =
    atFrame B verify input [] markers (.tag first) 0 at hstart
  have prepReplay (w : List Bool) (hw : w.length ≤ u) :
      atm.toPTM.stepCoins w init = (machine B prep verify false mode).runFrom init w.length :=
    stepCoins_eq_trace atm (fun j => (machine B prep verify false mode).step^[j] init) w
      fun j hj b => hdet j (hj.trans_le hw) b
  let rewindAt := u + (3 * markers.length + 1)
  let rank (j : ℕ) := if rewindAt ≤ j then top else rankAt ((j - u + 1) / 3)
  have hbound (j : ℕ) : rank j ≤ top := by
    by_cases hj : rewindAt ≤ j
    · simp only [rank, ite_eq_left hj, le_refl]
    · simpa only [rank, ite_eq_right hj] using hrankAt_bound ((j - u + 1) / 3)
  refine ⟨rank, ?_, ?_, hbound, ?_⟩
  · have hn : ¬ rewindAt ≤ 0 := by dsimp [rewindAt]; omega
    simp only [rank, ite_eq_right hn, show (0 - u + 1) / 3 = 0 by omega, hzero]
  · intro j j' hj
    by_cases hj' : rewindAt ≤ j'
    · simpa only [rank, ite_eq_left hj'] using hbound j
    · simp only [rank, ite_eq_right (show ¬ rewindAt ≤ j by omega), ite_eq_right hj']
      exact hrankAt_mono (by omega)
  · intro coins j hj q hq
    let w := coins.take j
    have hw : w.length = j := List.length_take_of_le hj
    change (atm.toPTM.stepCoins w init).state = some q at hq
    by_cases hbefore : j < u
    · rw [prepReplay w (by omega), hw] at hq
      have hrun : (machine B prep verify false mode).runFrom init j =
          (prep.runFrom (Cfg.init prep.q₀ input) j).mapState
            (handOver ((guess B false mode).seq (rewindVerify B verify)).q₀) :=
        hu.runFrom_combine_left (handOver_some _) hbefore.le
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hu.not_halted hbefore)
      simp only [hrun, Cfg.mapState, hs, handOver_some] at hq
      cases hq
      change first = certificateBlockOwner first (rank j)
      simp only [rank, ite_eq_right (show ¬ rewindAt ≤ j by dsimp [rewindAt]; omega),
        show (j - u + 1) / 3 = 0 by omega, hzero, certificateBlockOwner]
    · have hplen : (w.take u).length = u := List.length_take_of_le (by omega)
      have hwlen : (w.drop u).length = j - u := by rw [List.length_drop, hw]
      rw [← List.take_append_drop u w, MultiTapePTM.stepCoins_append,
        prepReplay (w.take u) (by omega), hplen, hstart] at hq
      by_cases hrewind : rewindAt ≤ j
      · simpa only [rank, ite_eq_left hrewind] using
          markerRewind_owner markers (w.drop u) (by dsimp [rewindAt] at hrewind; omega) hq
      · have hscan := markerScan_owner markers (w.drop u)
          (by dsimp [rewindAt] at hrewind; omega) hq
        have hseen : (j - u + 1) / 3 ≤ markers.length := by
          dsimp [rewindAt] at hrewind
          omega
        rw [hwlen, hownerAt _ hseen] at hscan
        simpa only [rank, ite_eq_right hrewind] using hscan

/-- Every branch of the certificate machine has at most `widths.length - 1` owner changes.
An empty block may be skipped, and coins after halt do not change the count. -/
theorem certificateBlocks_switchCount_le (first : Bool) (widths : List ℕ) {tprep : ℕ}
    (hprep : prep.runFrom (Cfg.init prep.q₀ input) tprep = wordsCfg input none
      (Function.update (fun _ => []) B (delimit (certificateBlockMarkers first widths) ++ input))
      []) :
    let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
    let atm := guessVerify B prep verify mode
    ∀ coins, atm.switchCount (atm.universal atm.toPTM.initial) coins
      (atm.toPTM.toNTM.initCfg input) ≤ widths.length - 1 := by
  dsimp only
  let atm := guessVerify B prep verify
    (.markers first (certificateBlockOwner first (widths.length - 1)))
  obtain ⟨rank, _, hmono, hbound, howner⟩ :=
    certificateBlocks_rankedPrefix (verify := verify) first widths hprep
  intro coins
  change atm.switchCount (certificateBlockOwner first 0) coins
    (atm.toPTM.toNTM.initCfg input) ≤ widths.length - 1
  simpa only [Nat.sub_zero] using
    switchCount_le_of_rankedPrefix atm (certificateBlockOwner first) coins
      (atm.toPTM.toNTM.initCfg input) rank 0 (widths.length - 1) (Nat.zero_le _) hmono
      (fun j _ => hbound j) (howner coins)

private theorem acceptsWithin_markerBlock (r : ℕ) (u : Bool) (todo : List Bool) (n : ℕ) :
    ∀ (done : List Bool) (previous : Bool),
    (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * r + n)
      (atFrame B verify input done (List.replicate r u ++ todo) (.tag previous) 0) ↔
    if u then ∀ z : List Bool, z.length = r →
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (atFrame B verify input (done ++ z) todo (.tag (if r = 0 then previous else u)) 0)
    else ∃ z : List Bool, z.length = r ∧
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (atFrame B verify input (done ++ z) todo (.tag (if r = 0 then previous else u)) 0) := by
  induction r with
  | zero =>
    intro done previous
    cases u <;> simp [List.length_eq_zero_iff]
  | succ r ih =>
    intro done previous
    rw [show 3 * (r + 1) + n = 3 * r + n + 1 + 1 + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, Nat.succ_ne_zero, ↓reduceIte]
    rw [acceptsWithin_succ_of_next_eq (next_marker_tag _ _ _ _),
      acceptsWithin_succ_of_next_eq (next_marker_read _ _ _ _)]
    have hs : (atFrame B verify input done (u :: (List.replicate r u ++ todo))
        (.move u) 1 : Cfg k Bool (S₁ ⊕ GuessState ⊕ RewindWorkState ⊕ S₂) input).state =
        some (.inr (.inl (.move u))) := rfl
    have hnext (b : Bool) := ih (done ++ [b]) u
    simp only [ite_self, List.append_assoc, List.singleton_append] at hnext
    cases u
    · rw [acceptsWithin_succ_of_existential _ hs rfl]
      simp only [next_marker_write, hnext, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨b, z, hz, h⟩
        exact ⟨b :: z, by simp [hz], h⟩
      · rintro ⟨z, hz, h⟩
        obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
        exact ⟨b, z, by simpa using hz, h⟩
    · rw [acceptsWithin_succ_of_universal _ hs rfl]
      simp only [next_marker_write, hnext, ↓reduceIte]
      constructor
      · intro h z hz
        obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
        exact h b z (by simpa using hz)
      · exact fun h b z hz => h (b :: z) (by simp [hz])

private theorem acceptsWithin_certificateBlocks (widths : List ℕ) (n : ℕ) :
    ∀ (done : List Bool) (u previous : Bool),
    (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * widths.sum + 1 + n)
      (atFrame B verify input done (certificateBlockMarkers u widths) (.tag previous) 0) ↔
    Alternation (!u) widths fun z =>
      (guessVerify B prep verify (.markers first last)).AcceptsWithin n
        (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ z) ++ input)
          (2 * (done.length + widths.sum)))) := by
  induction widths with
  | nil =>
    intro done u previous
    rw [show 3 * ([] : List ℕ).sum + 1 + n = n + 1 from Nat.add_comm 1 n, alternation_nil]
    simpa only [atFrame, certificateBlockMarkers, List.append_nil, List.sum_nil, Nat.add_zero] using
      acceptsWithin_succ_of_next_eq (n := n) (next_lift_halt (B := B) (prep := prep)
        (verify := verify) (input := input) done previous (mode := .markers first last))
  | cons r rs ih =>
    intro done u previous
    simp only [certificateBlockMarkers, List.sum_cons]
    rw [show 3 * (r + rs.sum) + 1 + n = 3 * r + (3 * rs.sum + 1 + n) by omega,
      acceptsWithin_markerBlock]
    have hrest (z : List Bool) (hz : z.length = r) :
        (guessVerify B prep verify (.markers first last)).AcceptsWithin (3 * rs.sum + 1 + n)
          (atFrame B verify input (done ++ z) (certificateBlockMarkers (!u) rs)
            (.tag (if r = 0 then previous else u)) 0) ↔
        Alternation u rs fun v =>
          (guessVerify B prep verify (.markers first last)).AcceptsWithin n
            (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ (z ++ v)) ++ input)
              (2 * (done.length + (r + rs.sum))))) := by
      have hlen : (done ++ z).length + rs.sum = done.length + (r + rs.sum) := by
        rw [List.length_append, hz, Nat.add_assoc]
      simpa only [Bool.not_not, List.append_assoc, hlen] using
        ih (done ++ z) (!u) (if r = 0 then previous else u)
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, alternation_true_cons]
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, (hrest z hz).mp h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, (hrest z hz).mpr h⟩⟩
    · simp only [↓reduceIte, Bool.not_true, alternation_false_cons]
      exact ⟨fun h z hz => (hrest z hz).mp (h z hz), fun h z hz => (hrest z hz).mpr (h z hz)⟩

private theorem haltsWithin_markers (markers : List Bool) (n : ℕ) :
    ∀ (done : List Bool) (previous : Bool),
    (guessVerify B prep verify (.markers first last)).HaltsWithin (3 * markers.length + 1 + n)
      (atFrame B verify input done markers (.tag previous) 0) ↔
    ∀ z : List Bool, z.length = markers.length →
      (guessVerify B prep verify (.markers first last)).HaltsWithin n
        (lift S₁ B verify (cfg (input := input) B none (delimit (done ++ z) ++ input)
          (2 * (done.length + markers.length)))) := by
  induction markers with
  | nil =>
    intro done previous
    rw [show 3 * ([] : List Bool).length + 1 + n = n + 1 from Nat.add_comm 1 n,
      haltsWithin_succ]
    simp only [atFrame, List.append_nil, add_zero, next_lift_halt, forall_const,
      List.length_nil, List.length_eq_zero_iff, forall_eq]
  | cons u todo ih =>
    intro done previous
    rw [List.length_cons, show 3 * (todo.length + 1) + 1 + n =
      (3 * todo.length + 1 + n) + 1 + 1 + 1 by omega]
    simp only [haltsWithin_succ, next_marker_tag, next_marker_read, forall_const,
      next_marker_write, ih]
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
      show done.length + 1 + todo.length = done.length + (todo.length + 1) by omega]
    constructor
    · intro h z hz
      obtain ⟨b, z, rfl⟩ := List.exists_cons_of_length_eq_add_one hz
      exact h b z (by simpa using hz)
    · exact fun h b z hz => h (b :: z) (by simp [hz])

/-- The prepared marker schedule has exactly as many cells as the eventual certificate. -/
theorem length_certificateBlockMarkers (first : Bool) (widths : List ℕ) :
    (certificateBlockMarkers first widths).length = widths.sum := by
  induction widths generalizing first with
  | nil => rfl
  | cons r rs ih =>
    simp only [certificateBlockMarkers, List.length_append, List.length_replicate, ih,
      List.sum_cons]

/-- Given deterministic preparation of the owner markers and deterministic verification on the
filled frame, the native machine plays the certificate game. The clock comes from the same
machine and bounds both accepting and rejecting branches. No source-model or polynomial-time
realization of the deterministic phases is asserted here. -/
theorem certificateBlocks_spec (first : Bool) (widths : List ℕ) {tprep tverify : ℕ}
    {V : List Bool → Bool}
    (hprep : prep.runFrom (Cfg.init prep.q₀ input) tprep = wordsCfg input none
      (Function.update (fun _ => []) B (delimit (certificateBlockMarkers first widths) ++ input))
      [])
    (hverify : ∀ z : List Bool, z.length = widths.sum →
      let out := verify.runFrom (wordsCfg input (some verify.q₀)
        (Function.update (fun _ => []) B (delimit z ++ input)) []) tverify
      out.state = none ∧ out.output = [V z]) :
    let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
    let atm := guessVerify B prep verify mode
    let init := atm.toPTM.toNTM.initCfg input
    ∃ T ≤ tprep + (5 * widths.sum + 3 + tverify),
      atm.HaltsWithin T init ∧
      (atm.AcceptsWithin T init ↔ Alternation (!first) widths fun z => V z = true) := by
  dsimp only
  let mode := GuessMode.markers first (certificateBlockOwner first (widths.length - 1))
  obtain ⟨u, huLe, hu⟩ := exists_haltsAt (tm := prep) (cfg := Cfg.init prep.q₀ input)
    (t := tprep) (by
      rw [hprep]
      rfl)
  obtain ⟨hdet, hstart⟩ := prepare_spec (verify := verify) hu
    ((hu.runFrom_eq huLe).symm.trans hprep) mode
  change _ = atFrame B verify input [] (certificateBlockMarkers first widths) (.tag first) 0
    at hstart
  refine ⟨u + (3 * widths.sum + 1 + (2 * widths.sum + 2 + tverify)), by omega, ?_, ?_⟩
  · rw [haltsWithin_add_iff_of_next_eq hdet, hstart]
    have hguess := haltsWithin_markers (B := B) (prep := prep) (verify := verify) (input := input)
      (first := first)
      (last := certificateBlockOwner first (widths.length - 1))
      (certificateBlockMarkers first widths) (2 * widths.sum + 2 + tverify) [] first
    rw [length_certificateBlockMarkers] at hguess
    refine hguess.mpr fun z hz => ?_
    simpa only [List.nil_append, List.length_nil, zero_add, hz] using
      haltsWithin_lift_none (S₁ := S₁) (prep := prep)
        (two_mul_length_le_length_delimit_append z input) (hverify z hz).1 mode
  · rw [acceptsWithin_add_iff_of_next_eq hdet, hstart]
    refine (acceptsWithin_certificateBlocks (B := B) (prep := prep) (verify := verify)
      (input := input) (first := first) (last := certificateBlockOwner first (widths.length - 1))
      widths _ [] first first).trans ?_
    apply alternation_congr_of_length
    intro z hz
    simpa only [List.nil_append, List.length_nil, zero_add, hz, (hverify z hz).2,
      List.singleton_inj] using
      acceptsWithin_lift_none (S₁ := S₁) (prep := prep)
        (two_mul_length_le_length_delimit_append z input) (hverify z hz).1 mode

-- Even without a writable cell, the terminator switches from the first owner to the last.
private example :
    let widths : List ℕ := [0, 0]
    let atm := guessVerify B prep verify
      (.markers false (certificateBlockOwner false (widths.length - 1)))
    let start := atFrame (S₁ := S₁) B verify input []
      (certificateBlockMarkers false widths) (.tag false) 0
    atm.switchCount false [false] start = 1 := by
  let atm := guessVerify B prep verify (.markers false true)
  let c := atFrame (S₁ := S₁) B verify input [] [] (.tag false) 0
  let d := lift S₁ B verify (cfg (input := input) B none (delimit [] ++ input) 0)
  change atm.switchCount false [false] c = 1
  have hc : c.state = some (.inr (.inl (.tag false))) := rfl
  have hd : d.state = some (.inr (.inr (rewindVerify B verify).q₀)) := rfl
  have hnext : atm.next false c = d :=
    next_lift_halt (B := B) (prep := prep) (verify := verify) (input := input)
      [] false false (.markers false true)
  have hcOwner : atm.universal (.inr (.inl (.tag false))) = false := rfl
  have hdOwner : atm.universal (.inr (.inr (rewindVerify B verify).q₀)) = true := rfl
  simpa only [switchCount, hc, hcOwner, hnext, hd, hdOwner] using
    (show (if false = false then 0 else 1) + (if true = false then 0 else 1) = (1 : ℕ) by decide)

end Phases

/-- Compute the prepared word `delimit markers ++ enc a` in polynomial time. Each polynomial in
`ps` gives one block width at the encoded input length; `first` is the first block's owner
(`true` for universal), even if its width is zero. -/
theorem computableInPolyTime_certificateBlockFrame {α : Type} (enc : α ↪ List Bool)
    (first : Bool) (ps : List (Polynomial ℕ)) :
    ComputableInPolyTime
      (fun a => delimit (certificateBlockMarkers first (ps.map fun p => p.eval (enc a).length))
        ++ enc a) enc encBits := by
  open ComputableInPolyTime in
  have hmarkers (ps : List (Polynomial ℕ)) :
      ∀ u : Bool, ComputableInPolyTime
        (fun a => certificateBlockMarkers u (ps.map fun p => p.eval (enc a).length))
        enc encBits := by
    induction ps with
    | nil => exact fun _ => const []
    | cons p ps ih =>
      intro u
      have hwidth := (unary_eval p).comp (encoding_length enc)
      simpa only [List.map_cons, certificateBlockMarkers, Function.comp_apply] using
        bitsAppend ((bitsReplicate u).comp hwidth) (ih (!u))
  exact ((hmarkers ps first).prod ComputableInPolyTime.id').of_enc_eq fun _ => rfl

end Turing.MultiTapeATM
