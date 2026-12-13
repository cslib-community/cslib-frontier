/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Moves
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.Rows
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Lists
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.Run
public import CslibFrontier.Foundations.Data.List.Weighted
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.DSteps
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.ListPrograms
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Typed
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Tactic.Linarith

/-!
# Scripts, building-block programs, and group scripts for GROUP

This file defines the script syntax and building-block programs for the evaluator `GROUP` of
[AnthropicVPVNP2026] (Appendix J.3, proof of Theorem J.3), together with the script generated for
a group of parties (`groupScript`):

* script syntax, tree encodings, and instruction costs (`Body`, `Instruction`, `scriptEnc`,
  `putCost`, `Body.cost`, `Instruction.cost`);
* finite-control weighted transducers over interpreter terms (`Transducer.Choice`,
  `Transducer.State`, `Transducer.run`, `Transducer.exists_formula_run`);
* trie storage of bit-string units (`padTake`, `putUnits`, `putStrings`, `StoreBound`,
  `exists_formula_putStrings`);
* tape-letter segmentation (`flagAllows`, `tapeCuts`, `cutTapes`, `exists_formula_cutTapes`);
* role programs (`roleTable`, `roleSem`, `exists_formula_roleSem`) and base-party block/input
  programs (`simTable`, `simSem`, `inputOutputs`, `packSem`, `exists_formula_block`,
  `exists_formula_input`);
* the script of a group (`Cell`, `baseParties`, `allRoles`, `groupRoles`, `indicesBelow`,
  `rowFlag`, `baseBody`, `baseInstructions`, `roleInstruction`, `endInstructions`, `groupScript`).

## Main definitions

* `Body`, `Instruction`, `wordsEnc`, `keysEnc`, `Body.enc`, `Instruction.enc`, `scriptEnc`,
  `putCost`, `Body.cost`, `Instruction.cost`: script syntax, encodings, and costs.
* `Transducer.Choice`, `Transducer.State`, `Transducer.State.enc`, `Transducer.Choice.apply`,
  `Transducer.step`, `Transducer.run`: finite-control transducers.
* `padTake`, `putUnits`, `putStrings`, `StoreBound`: trie unit storage and width invariant.
* `flagAllows`, `cuts`, `cutsClose`, `cutsTake`, `tapeCuts`, `CutItem`, `CutItem.enc`, `cutTape`,
  `cutTapes`: cutting tape letters into partner segments.
* `termOf`, `slotList`, `channelList`, `slotIndex`, `RoleChoice`, `roleTable`, `roleSem`:
  role-level transducer and trie semantics.
* `channelSide`, `tapes`, `tapeCount`, `outputSide`, `Outputs`, `letterCode`, `letterPush`,
  `separator`, `simTable`, `simSem`, `inputOutputs`, `writeItems`, `readItems`, `cutPut`,
  `packSem`: base-party simulation and packing semantics.
* `Cell`, `Cell.equivProd`, `baseParties`, `allRoles`, `groupRoles`, `indicesBelow`, `rowFlag`,
  `baseBody`, `baseInstructions`, `roleInstruction`, `endInstructions`, `groupScript`: cells and
  scripts of a group.

## Main results

* `Transducer.exists_formula_run`, `Transducer.mem_run_induction`,
  `Transducer.weightedSum_run_succ`, `Transducer.exists_length_le_of_mem_run`: transducer
  compilation and run invariants.
* `StoreBound.nil`, `StoreBound.tset`, `StoreBound.tget`, `StoreBound.of_mem_putStrings`,
  `exists_formula_putStrings`: trie unit-width preservation and compilation.
* `length_le_of_mem_cutTapes`, `exists_formula_cutTapes`: tape segmentation compilation.
* `val_termOf`, `exists_formula_roleSem`: role program compilation.
* `StoreBound.of_mem_packSem`, `exists_formula_block`, `exists_formula_input`: base-party block
  and input program compilation.
* `nodup_baseParties`, `mem_allRoles`, `pairwise_allRoles`, `mem_groupRoles`,
  `pairwise_groupRoles`, `nodup_groupRoles`, `nodup_indicesBelow`: list invariants for group
  scripts.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the evaluator described in the
proof of Theorem J.3 (pp. 53–54). Ported from the source modules `Nc.Grp.Script`, `Nc.Grp.Trans`,
`Nc.Grp.PutDef`, `Nc.Grp.Put`, `Nc.Grp.GroupProg`, `Nc.Grp.Seg`, `Nc.Grp.Role`, `Nc.Grp.RoleProg`,
`Nc.Grp.Base`, `Nc.Grp.BaseProg`, `Nc.Grp.Pack`, and `Nc.Grp.GrpSteps`.
-/

/-! ## Scripts of the program GROUP -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

/-- What a base party writes and reads. -/
structure Body where
  /-- For every tape, in a fixed order of the tapes, the flags of the partners in reverse order:
  `0` if the partner gets no letter of the tape, `1` if it gets some, anything else if it may get
  any number. -/
  flags : List (List ℕ)
  /-- For every partner, the keys of the units of the string to the partner. -/
  writeKeys : List (List (List Bool))
  /-- For every partner, the keys of the units of the string from the partner. -/
  readKeys : List (List (List Bool))

/-- The instructions of a script. -/
inductive Instruction where
  /-- A block of the automaton from the state with number `q` to the state with number `q'`. -/
  | block (q q' : ℕ) (B : Body)
  /-- An input part: the codes of its letters, in reverse order. -/
  | input (part : List (List Bool)) (B : Body)
  /-- The contents at two keys agree. -/
  | agree (k k' : List Bool)
  /-- The contents at a key are `w`. -/
  | fixed (k w : List Bool)
  /-- The role with number `j` of a list of roles of laws, for `t` units. `slots`: for every slot
  the keys of the units given, in reverse order (bits missing to `t` units are read as zeros);
  `keys`: for every channel the keys of the new units. -/
  | role (j t : ℕ) (slots keys : List (List (List Bool)))

/-- A list of bit lists as a tree. -/
@[expose] def wordsEnc (l : List (List Bool)) : Tree := listT (l.map ofBits)

/-- A list of lists of keys as a tree. -/
@[expose] def keysEnc (l : List (List (List Bool))) : Tree := listT (l.map wordsEnc)

/-- A body as a tree. -/
@[expose] def Body.enc (B : Body) : Tree :=
  .cons (listT (B.flags.map fun l => listT (l.map num))) (.cons (keysEnc B.writeKeys)
    (keysEnc B.readKeys))

/-- An instruction as a tree: its number, which for a role is `4` plus the number of the role,
and its data. -/
@[expose] def Instruction.enc : Instruction → Tree
  | block q q' B => .cons (num 0) (.cons (.cons (num q) (num q')) B.enc)
  | input part B => .cons (num 1) (.cons (wordsEnc part) B.enc)
  | agree k k' => .cons (num 2) (.cons (ofBits k) (ofBits k'))
  | fixed k w => .cons (num 3) (.cons (ofBits k) (ofBits w))
  | role j t slots keys => .cons (num (4 + j)) (.cons (num t) (.cons (keysEnc slots)
      (keysEnc keys)))

/-- The argument of GROUP: `T` and `ub` in binary (most significant bit first), and the
instructions. -/
@[expose] def scriptEnc (bT bub : List Bool) (l : List Instruction) : Tree :=
  .cons (.cons (ofBits bT) (ofBits bub)) (listT (l.map Instruction.enc))

/-- The cost of writing units of `ub` bits at the keys of lists of keys. -/
@[expose] def putCost (ub : ℕ) (kss : List (List (List Bool))) : ℕ :=
  (kss.map fun ks => (ks.map fun k => ub + k.length + 1).sum + 1).sum

/-- The cost of a body. -/
@[expose] def Body.cost (ub : ℕ) (B : Body) : ℕ :=
  (B.flags.map List.length).sum + B.writeKeys.length + putCost ub B.writeKeys +
    putCost ub B.readKeys + 1

/-- The cost of an instruction, for `T` steps of the automaton and units of `ub` bits. -/
@[expose] def Instruction.cost (T ub : ℕ) : Instruction → ℕ
  | block _ _ B => T + B.cost ub
  | input part B => part.length + B.cost ub
  | agree k k' => k.length + k'.length + ub + 1
  | fixed k w => k.length + w.length + ub + 1
  | role _ t slots keys => t * (ub + 1) + putCost ub slots + putCost ub keys + 1

@[simp] theorem hd_wordsEnc (l : List (List Bool)) : (wordsEnc l).hd = ofBits (l.headD []) := by
  cases l <;> rfl

@[simp] theorem tl_wordsEnc (l : List (List Bool)) : (wordsEnc l).tl = wordsEnc l.tail := by
  cases l <;> rfl

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## Transducers of the group program -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

namespace Transducer

/-- A choice of a transducer with `nC` controls and `nO` output lists of letters in `Λ`. -/
structure Choice (nC nO : ℕ) (Λ : Type) where
  /-- The weight, a term in the named constants. -/
  weight : WE
  /-- The next control. -/
  next : Fin nC
  /-- The words that are pushed on the output lists. -/
  push : Fin nO → List Λ

/-- A state of a transducer with `nC` controls, `nI` input lists of bits and `nO` output lists of
letters in `Λ`. -/
structure State (nC nI nO : ℕ) (Λ : Type) where
  /-- The control. -/
  control : Fin nC
  /-- The input lists. -/
  inputs : Fin nI → List Bool
  /-- The output lists. -/
  outputs : Fin nO → List Λ

variable {A : Type} [CommRing A] {θ : List Bool → A} {Λ : Type} {nC nI nO : ℕ}

/-- A state as a tree: the control as a number, the list of the input lists, and the list of the
output lists, whose letters are encoded by `eL`. -/
@[expose] def State.enc (eL : Λ → Tree) (s : State nC nI nO Λ) : Tree :=
  .cons (num s.control) (.cons (listT (List.ofFn fun i => ofBits (s.inputs i)))
    (listT (List.ofFn fun j => listT ((s.outputs j).map eL))))

/-- The state after a choice: the first bit of every input list is removed, and the words of the
choice are pushed on the output lists. -/
@[expose] def Choice.apply (o : Choice nC nO Λ) (s : State nC nI nO Λ) : State nC nI nO Λ where
  control := o.next
  inputs i := (s.inputs i).tail
  outputs j := o.push j ++ s.outputs j

/-- One step of the transducer with the table `tab`: the choices at the control and the first bits
of the input lists, with the values of their weights. -/
@[expose] def step (θ : List Bool → A) (tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ))
    (s : State nC nI nO Λ) : List (A × State nC nI nO Λ) :=
  (tab s.control fun i => (s.inputs i).headD false).map fun o => (o.weight.val θ, o.apply s)

/-- A run of `k` steps. -/
@[expose] def run (θ : List Bool → A) (tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ))
    (k : ℕ) (s : State nC nI nO Λ) : List (A × State nC nI nO Λ) :=
  (List.replicate k ()).weightedFoldl (fun _ s => step θ tab s) s

variable {tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ)}

theorem run_zero (s : State nC nI nO Λ) : run θ tab 0 s = [(1, s)] := rfl

theorem run_succ (k : ℕ) (s : State nC nI nO Λ) :
    run θ tab (k + 1) s = (step θ tab s).weightedBind (run θ tab k) := rfl

/-- One more step of a run, from a state at which the table lists the choices `ch z` of a finite
type: the sum over these choices of their weight times the run after them. -/
theorem weightedSum_run_succ {Z : Type} [Fintype Z] (ch : Z → Choice nC nO Λ)
    {s : State nC nI nO Λ}
    (hs : tab s.control (fun i => (s.inputs i).headD false) =
      (Finset.univ : Finset Z).toList.map ch)
    (k : ℕ) (G : State nC nI nO Λ → A) :
    (run θ tab (k + 1) s).weightedSum G =
      ∑ z, (ch z).weight.val θ * (run θ tab k ((ch z).apply s)).weightedSum G := by
  rw [run_succ, List.weightedSum_weightedBind, step, hs, List.map_map, List.weightedSum,
    List.map_map]
  exact Finset.sum_map_toList _ _

/-- An invariant of the steps, with a counter of the steps, holds at every outcome of a run. -/
theorem mem_run_induction {Inv : ℕ → State nC nI nO Λ → Prop} {k m : ℕ} {s : State nC nI nO Λ}
    (h : ∀ s m, Inv m s → ∀ q ∈ step θ tab s, Inv (m + 1) q.2) (hs : Inv m s) :
    ∀ q ∈ run θ tab k s, Inv (m + k) q.2 := by
  have := List.mem_weightedFoldl_induction (xs := List.replicate k ()) (fun _ _ => h) hs
  rwa [List.length_replicate] at this

variable (eL : Λ → Tree)

/-- An input list of a state. -/
private theorem gives_input (s : State nC nI nO Λ) (i : Fin nI) :
    Gives θ (nthF i (.hd (.tl .id))) (s.enc eL) (ofBits (s.inputs i)) (3 + nI) :=
  nthF_gives_ofFn (o := fun i => ofBits (s.inputs i)) i (Gives.id _).tl.hd

/-- An output list of a state. -/
private theorem gives_output (s : State nC nI nO Λ) (j : Fin nO) :
    Gives θ (nthF j (.tl (.tl .id))) (s.enc eL) (listT ((s.outputs j).map eL)) (3 + nO) :=
  nthF_gives_ofFn (o := fun j => listT ((s.outputs j).map eL)) j (Gives.id _).tl.tl

/-- A formula for one choice. -/
private theorem exists_formula_choice (o : Choice nC nO Λ) : ∃ F κ, ∀ s : State nC nI nO Λ,
    Does θ F (s.enc eL) [(o.weight.val θ, (o.apply s).enc eL)] κ :=
  ⟨.ite o.weight.fm .fail (.cons (.quote (num o.next)) (.cons
    (listF (List.ofFn fun i : Fin nI => .tl (nthF i (.hd (.tl .id)))))
    (listF (List.ofFn fun j : Fin nO => pushF ((o.push j).map eL) (nthF j (.tl (.tl .id))))))),
    _, fun s => by
    have h1 : Gives θ (listF (List.ofFn fun i : Fin nI => .tl (nthF i (.hd (.tl .id)))))
        (s.enc eL) (listT (List.ofFn fun i => ofBits (s.inputs i).tail)) _ :=
      listF_gives fun i => tl_ofBits _ ▸ (gives_input eL s i).tl
    have h2 : Gives θ
        (listF (List.ofFn fun j : Fin nO => pushF ((o.push j).map eL) (nthF j (.tl (.tl .id)))))
        (s.enc eL) (listT (List.ofFn fun j => listT ((o.push j ++ s.outputs j).map eL))) _ :=
      listF_gives fun j => List.map_append ▸
        (pushF_gives ((o.push j).map eL) (gives_output eL s j)).mono
          (Nat.add_le_add_left (Finset.le_sup (f := fun j => 2 * ((o.push j).map eL).length)
            (Finset.mem_univ j)) _)
    exact (Does.ite_nil (o.weight.does (s.enc eL))
      ((Gives.quote _ _).cons (h1.cons h2))).of_eq (by simp [State.enc, Choice.apply])⟩

/-- A formula for the choices of a list. -/
private theorem exists_formula_choices (os : List (Choice nC nO Λ)) :
    ∃ F κ, ∀ s : State nC nI nO Λ,
      Does θ F (s.enc eL) (os.map fun o => (o.weight.val θ, (o.apply s).enc eL)) κ := by
  induction os with
  | nil => exact ⟨.fail, 0, fun s => Does.fail _⟩
  | cons o os ih =>
    obtain ⟨F, κ, h⟩ := ih
    obtain ⟨G, κ', h'⟩ := exists_formula_choice (θ := θ) (nI := nI) eL o
    exact ⟨.ite .guess G F, max κ' κ + 2, fun s => Does.either (h' s) (h s)⟩

/-- A formula for one step. -/
private theorem exists_formula_step (tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ)) :
    ∃ F κ, ∀ s : State nC nI nO Λ,
      Does θ F (s.enc eL) ((step θ tab s).map (Prod.map id (State.enc eL))) κ := by
  choose F κ h using fun z : Fin nC × (Fin nI → Bool) =>
    exists_formula_choices (θ := θ) (nI := nI) eL (tab z.1 z.2)
  refine ⟨switchF (.hd .id) (List.ofFn fun c : Fin nC =>
    dispF nI (fun i => .hd (nthF i (.hd (.tl .id)))) fun v => F (c, v)),
    (nC + 1) * (2 + nC + 1) + (nI * (3 + nI + 1 + 1) + Finset.univ.sup κ), fun s => ?_⟩
  have h1 := dispF_does (g := fun i => .hd (nthF i (.hd (.tl .id))))
    (k := fun v => F (s.control, v)) (v := fun i => (s.inputs i).headD false)
    (fun i => hd_ofBits _ ▸ (gives_input eL s i).hd)
    ((h (s.control, fun i => (s.inputs i).headD false) s).mono
      (Finset.le_sup (Finset.mem_univ _)))
  refine ((switchF_does (Gives.id (s.enc eL)).hd (by simp) h1).of_eq ?_).mono
    (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _)
  simp [step, Function.comp_def]

/-- **One formula runs a transducer**: at the pair of the number `k` of steps and a state, its
weighted list of values is the list of the encodings of the outcomes of the run of `k` steps, and
its cost is linear in `k`. -/
theorem exists_formula_run (tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ)) :
    ∃ F κ, ∀ (k : ℕ) (s : State nC nI nO Λ),
      Does θ F (.cons (num k) (s.enc eL)) ((run θ tab k s).map (Prod.map id (State.enc eL)))
        (κ * (k + 1)) := by
  obtain ⟨F, κ, h⟩ := exists_formula_step (θ := θ) eL tab
  refine ⟨foldF (lett (.tl .id) F) (.tl .id) (.hd .id), κ + 60, fun k s => ?_⟩
  have h1 : Gives θ (.hd .id) (.cons (num k) (s.enc eL))
      (listT ((List.replicate k ()).map fun _ => .nil)) 2 := by
    rw [List.map_replicate, ← num_eq_listT_replicate]
    exact (Gives.id _).hd
  refine (foldF_does_enc (enc := State.enc eL) (f := fun _ s => step θ tab s)
    (Inv := fun _ _ => True) (d := fun _ => κ + 4) (Gives.id _).tl h1
    (fun _ _ s _ _ => ⟨(Does.of_gives (Gives.id _).tl (h s)).mono (by omega), fun _ _ => trivial⟩)
    trivial).mono ?_
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  ring_nf
  omega

/-- The output lists of a run from empty output lists grow by a constant a step. -/
theorem exists_length_le_of_mem_run (tab : Fin nC → (Fin nI → Bool) → List (Choice nC nO Λ)) :
    ∃ κ, ∀ (k : ℕ) (s : State nC nI nO Λ), (∀ j, s.outputs j = []) →
      ∀ q ∈ run θ tab k s, ∀ j, (q.2.outputs j).length ≤ κ * k := by
  let g : Fin nC × (Fin nI → Bool) → ℕ := fun z =>
    ((tab z.1 z.2).map fun o => Finset.univ.sup fun j => (o.push j).length).foldr max ⊥
  have hg : ∀ c v, ∀ o ∈ tab c v, ∀ j, (o.push j).length ≤ Finset.univ.sup g :=
    fun c v o ho j => (List.le_max_of_le (List.mem_map_of_mem ho)
      (Finset.le_sup (f := fun j => (o.push j).length) (Finset.mem_univ j))).trans
      (Finset.le_sup (f := g) (Finset.mem_univ (c, v)))
  refine ⟨Finset.univ.sup g, fun k s hs q hq j => ?_⟩
  simpa using mem_run_induction (m := 0)
    (Inv := fun m s => ∀ j, (s.outputs j).length ≤ Finset.univ.sup g * m)
    (fun s m hm q hq j => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      have := hg _ _ o ho j
      have := hm j
      simp only [Choice.apply, List.length_append, Nat.mul_succ]
      omega) (fun j => by simp [hs j]) q hq j

end Transducer

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## Writing the units of strings into a trie -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- The first `ub` bits of a string, filled up with zeros. -/
@[expose] def padTake (ub : ℕ) (r : List Bool) : List Bool :=
  r.take ub ++ List.replicate (ub - r.length) false

/-- Write the units of the string `r` at the keys: every key gets the next `ub` bits, filled up
with zeros (`padTake`); the result is empty if the string runs out before the keys or the keys
before the string. -/
@[expose] def putUnits (ub : ℕ) : List (List Bool) → List Bool → Tree → List Tree
  | [], r, t => if r = [] then [t] else []
  | k :: ks, r, t =>
    if r = [] then [] else putUnits ub ks (r.drop ub) (tset k (ofBits (padTake ub r)) t)

/-- Write the strings `strs` at the lists of keys `kss`, one after the other; a missing string is
empty. -/
@[expose] def putStrings (ub : ℕ) : List (List (List Bool)) → List (List Bool) → Tree →
    List Tree
  | [], _, t => [t]
  | ks :: kss, strs, t =>
    (putUnits ub ks (strs.headD []) t).flatMap (putStrings ub kss strs.tail)

/-- Every entry of the trie `t` is a list of at most `ub` bits. -/
@[expose] def StoreBound (ub : ℕ) (t : Tree) : Prop :=
  ∀ k, ∃ w : List Bool, tget k t = ofBits w ∧ w.length ≤ ub

private theorem length_padTake (ub : ℕ) (r : List Bool) : (padTake ub r).length = ub := by
  simp only [padTake, List.length_append, List.length_take, List.length_replicate]; omega

theorem StoreBound.nil (ub : ℕ) : StoreBound ub .nil := fun _ => ⟨[], tget_nil _, Nat.zero_le _⟩

theorem StoreBound.tset {ub : ℕ} {t : Tree} (h : StoreBound ub t) (k w : List Bool)
    (hw : w.length ≤ ub) : StoreBound ub (tset k (ofBits w) t) := fun k' => by
  rw [tget_tset]
  split_ifs
  exacts [⟨w, rfl, hw⟩, h k']

/-- The entries of a bounded trie are bit lists. -/
theorem StoreBound.tget {ub : ℕ} {t : Tree} (h : StoreBound ub t) (k : List Bool) :
    Interpreter.tget k t = ofBits (Interpreter.tget k t).path ∧
      (Interpreter.tget k t).path.length ≤ ub := by
  obtain ⟨w, h1, h2⟩ := h k
  simpa [h1] using h2

private theorem StoreBound.of_mem_putUnits {ub : ℕ} {ks : List (List Bool)} {r : List Bool}
    {t t' : Tree} (h : StoreBound ub t) (ht' : t' ∈ putUnits ub ks r t) : StoreBound ub t' := by
  induction ks generalizing r t with
  | nil => by_cases hr : r = [] <;> simp_all [putUnits]
  | cons k ks ih =>
    simp only [putUnits] at ht'
    split_ifs at ht'
    exacts [absurd ht' List.not_mem_nil, ih (h.tset k _ (length_padTake _ _).le) ht']

theorem StoreBound.of_mem_putStrings {ub : ℕ} {kss : List (List (List Bool))}
    {strs : List (List Bool)} {t t' : Tree} (h : StoreBound ub t)
    (ht' : t' ∈ putStrings ub kss strs t) : StoreBound ub t' := by
  induction kss generalizing strs t with
  | nil => exact (List.mem_singleton.1 ht') ▸ h
  | cons ks kss ih =>
    obtain ⟨t1, h1, h2⟩ := List.mem_flatMap.1 ht'
    exact ih (h.of_mem_putUnits h1) h2

/-! ### The programs -/

private theorem padTake_succ (ub : ℕ) (r : List Bool) :
    padTake (ub + 1) r = r.headD false :: padTake ub r.tail := by
  cases r <;> simp [padTake, List.replicate_succ]

/-- Take the bits of a unit: the argument is (yardstick element, (rest, unit so far)). -/
private def unitStep : Fm :=
  .cons (.tl (.hd (.tl .id))) (.cons (.hd (.hd (.tl .id))) (.tl (.tl .id)))

/-- The unit at the front of a string, reversed, and the rest of the string. -/
private theorem unit_gives {s y : Fm} {x : Tree} {cs cy ub : ℕ} {r : List Bool}
    (hs : Gives θ s x (ofBits r) cs) (hy : Gives θ y x (num ub) cy) :
    Gives θ (foldF unitStep (.cons s (.quote .nil)) y) x
      (.cons (ofBits (r.drop ub)) (ofBits (padTake ub r).reverse)) (cs + cy + ub * 50 + 40) := by
  have h := foldF_gives_enc (θ := θ) (encE := fun _ : Unit => (.nil : Tree))
    (enc := fun s : List Bool × List Bool => .cons (ofBits s.1) (ofBits s.2)) (s₀ := (r, []))
    (g := fun _ s => (s.1.tail, s.1.headD false :: s.2)) (Inv := fun _ _ => True)
    (d := fun _ => 20) (step := unitStep) (xs := List.replicate ub ()) (hs.cons (Gives.quote _ _))
    (by simpa [← num_eq_listT_replicate] using hy) (fun _ _ s _ _ => by
      have g : Gives θ (.hd (.tl .id)) (.cons .nil (.cons (ofBits s.1) (ofBits s.2))) (ofBits s.1)
        3 := (Gives.id _).tl.hd
      exact ⟨((tl_ofBits s.1 ▸ g.tl).cons ((hd_ofBits s.1 ▸ g.hd).cons
        (Gives.id _).tl.tl)).mono (by omega), trivial⟩) trivial
  have e (ub : ℕ) (r acc : List Bool) : (List.replicate ub ()).foldl
      (fun s _ => (s.1.tail, s.1.headD false :: s.2)) (r, acc) =
        (r.drop ub, (padTake ub r).reverse ++ acc) := by
    induction ub generalizing r acc with
    | zero => simp [padTake]
    | succ ub ih =>
      rw [List.replicate_succ, List.foldl_cons, ih, padTake_succ]
      simp
  rw [e, List.append_nil] at h
  exact h.mono (by simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]; omega)

/-- Write one unit: the argument is (key, (yardstick, (rest, trie))). -/
private def putStep : Fm := .ite (.hd (.tl (.tl .id)))
  (lett (.cons .id (foldF unitStep (.cons (.hd (.tl (.tl .id))) (.quote .nil)) (.hd (.tl .id))))
    (.cons (.hd (.tl (.hd .id))) (.cons (.hd (.tl .id)) (setF (.hd (.hd .id))
      (foldF .id (.quote (ofBits [])) (.tl (.tl .id))) (.tl (.tl (.tl (.hd .id))))))))
  .fail

variable (A) in
/-- One unit, on the rest of the string and the trie. -/
private def putOne (ub : ℕ) (k : List Bool) (s : List Bool × Tree) :
    List (A × (List Bool × Tree)) :=
  if s.1 = [] then [] else [(1, (s.1.drop ub, tset k (ofBits (padTake ub s.1)) s.2))]

private theorem putStep_does (ub : ℕ) (k : List Bool) (s : List Bool × Tree) :
    Does θ putStep (.cons (ofBits k) (.cons (num ub) (.cons (ofBits s.1) s.2)))
      ((putOne A ub k s).map (Prod.map id fun s => .cons (num ub) (.cons (ofBits s.1) s.2)))
      (400 * (ub + k.length + 1)) := by
  obtain ⟨r, t⟩ := s
  cases r with
  | nil => exact (Does.ite_false (Gives.id _).tl.tl.hd (Does.fail _)).mono (by omega)
  | cons b r =>
    have h1 := unit_gives (θ := θ) (r := b :: r) (Gives.id (.cons (ofBits k)
      (.cons (num ub) (.cons (ofBits (b :: r)) t)))).tl.tl.hd (Gives.id _).tl.hd
    have h2 := Gives.letk h1 ((Gives.id _).hd.tl.hd.cons ((Gives.id _).tl.hd.cons
      (setF_gives (Gives.id _).hd.hd (rev_gives_ofBits (Gives.quote (ofBits []) _)
        (Gives.id _).tl.tl) (Gives.id _).hd.tl.tl.tl)))
    simp only [hd_cons, tl_cons, List.reverse_reverse, List.append_nil, path_ofBits] at h2
    exact (Does.ite_true (Gives.id _).tl.tl.hd (by simp [ofBits]) h2).mono
      (by simp only [List.length_reverse, length_padTake, len_ofBits]; omega)

/-- Write the units of a string: the argument is (yardstick, (keys, (string, trie))). -/
private def putF : Fm := lett (foldF putStep (.cons (.hd .id) (.tl (.tl .id))) (.hd (.tl .id)))
  (.ite (.hd (.tl .id)) .fail (.tl (.tl .id)))

private theorem putF_does (ub : ℕ) (keys : List (List Bool)) (r : List Bool) (t : Tree) :
    Does θ putF (.cons (num ub) (.cons (wordsEnc keys) (.cons (ofBits r) t)))
      ((putUnits ub keys r t).map ((1 : A), ·))
      (430 * (keys.map fun k => ub + k.length + 1).sum + 100) := by
  have h1 := foldF_does_enc (θ := θ) (encE := ofBits) (xs := keys)
    (x := .cons (num ub) (.cons (wordsEnc keys) (.cons (ofBits r) t)))
    (enc := fun s : List Bool × Tree => .cons (num ub) (.cons (ofBits s.1) s.2)) (s₀ := (r, t))
    (f := putOne A ub) (Inv := fun _ _ => True) (d := fun k => 400 * (ub + k.length + 1))
    ((Gives.id _).hd.cons (Gives.id _).tl.tl) (Gives.id _).tl.hd
    (fun k _ s _ _ => ⟨putStep_does ub k s, fun _ _ => trivial⟩) trivial
  have h2 := Does.lett_enc (G := .ite (.hd (.tl .id)) .fail (.tl (.tl .id)))
    (f := fun s : List Bool × Tree => if s.1 = [] then [((1 : A), s.2)] else []) (d := 20) h1
    fun ⟨a, r, t⟩ _ => by
      cases r with
      | nil => exact (Does.ite_false (Gives.id _).tl.hd (Gives.id _).tl.tl).mono (by omega)
      | cons b r => exact (Does.ite_true (Gives.id _).tl.hd (by simp [ofBits])
          (Does.fail _)).mono (by omega)
  have e (keys : List (List Bool)) (r : List Bool) (t : Tree) :
      (keys.weightedFoldl (putOne A ub) (r, t)).weightedBind
        (fun s => if s.1 = [] then [((1 : A), s.2)] else []) =
        (putUnits ub keys r t).map (1, ·) := by
    induction keys generalizing r t with
    | nil => by_cases h : r = [] <;> simp [h, putUnits]
    | cons k ks ih =>
      by_cases h : r = []
      · simp [h, putUnits, putOne, List.weightedBind]
      · simp only [List.weightedFoldl_cons, putOne, putUnits, h, ↓reduceIte,
          List.weightedBind_singleton_one, ih]
  rw [e] at h2
  have := (List.sum_le_sum (l := keys) (f := fun k => 400 * (ub + k.length + 1) + 30)
    (g := fun k => 430 * (ub + k.length + 1)) fun k _ => by omega).trans_eq
    (List.sum_map_mul_left ..)
  exact h2.mono (by omega)

/-- Write one string of several: the argument is (keys, (yardstick, (strings, trie))). -/
private def putsStep : Fm := .cons (.hd (.tl .id)) (.cons (.tl (.hd (.tl (.tl .id))))
  (lett (.cons (.hd (.tl .id)) (.cons (.hd .id) (.cons (.hd (.hd (.tl (.tl .id))))
    (.tl (.tl (.tl .id)))))) putF))

/-- **One formula writes several strings.** Its argument is (`num ub`, (lists of keys, (strings,
trie))). -/
theorem exists_formula_putStrings : ∃ F, ∀ (ub : ℕ) (kss : List (List (List Bool)))
    (strs : List (List Bool)) (t : Tree),
    Does θ F (.cons (num ub) (.cons (keysEnc kss) (.cons (wordsEnc strs) t)))
      ((putStrings ub kss strs t).map ((1 : A), ·)) (600 * (putCost ub kss + 1)) := by
  refine ⟨lett (foldF putsStep (.cons (.hd .id) (.tl (.tl .id))) (.hd (.tl .id))) (.tl (.tl .id)),
    fun ub kss strs t => ?_⟩
  have h1 := foldF_does_enc (θ := θ) (encE := wordsEnc) (xs := kss)
    (enc := fun s : List (List Bool) × Tree => .cons (num ub) (.cons (wordsEnc s.1) s.2))
    (s₀ := (strs, t)) (f := fun ks s => (putUnits ub ks (s.1.headD []) s.2).map fun t =>
      ((1 : A), (s.1.tail, t))) (Inv := fun _ _ => True)
    (d := fun ks => 430 * (ks.map fun k => ub + k.length + 1).sum + 140)
    (x := .cons (num ub) (.cons (keysEnc kss) (.cons (wordsEnc strs) t)))
    ((Gives.id _).hd.cons (Gives.id _).tl.tl) (Gives.id _).tl.hd (fun ks _ s _ _ => by
      set y := Tree.cons (wordsEnc ks) (.cons (num ub) (.cons (wordsEnc s.1) s.2))
      have g : Gives θ (.hd (.tl (.tl .id))) y (wordsEnc s.1) 4 := (Gives.id _).tl.tl.hd
      have e := Does.of_gives ((Gives.id y).tl.hd.cons ((Gives.id y).hd.cons
        ((hd_wordsEnc s.1 ▸ g.hd).cons (Gives.id y).tl.tl.tl)))
        (putF_does (θ := θ) (A := A) ub ks (s.1.headD []) s.2)
      exact ⟨((Does.cons (Gives.id y).tl.hd (Does.cons (tl_wordsEnc s.1 ▸ g.tl) e)).of_eq
        (by simp [y, Function.comp_def])).mono (by omega), fun _ _ => trivial⟩) trivial
  have h2 := Does.lett_enc (G := .tl (.tl .id))
    (f := fun s : List (List Bool) × Tree => [((1 : A), s.2)]) (d := 3) h1
    fun _ _ => (Gives.id _).tl.tl
  have e (kss : List (List (List Bool))) (strs : List (List Bool)) (t : Tree) :
      (kss.weightedFoldl (fun ks s => (putUnits ub ks (s.1.headD []) s.2).map fun t =>
        ((1 : A), (s.1.tail, t))) (strs, t)).weightedBind (fun s => [((1 : A), s.2)]) =
        (putStrings ub kss strs t).map (1, ·) := by
    induction kss generalizing strs t with
    | nil => simp [putStrings]
    | cons ks kss ih =>
      rw [List.weightedFoldl_cons, List.weightedBind_assoc, List.weightedBind_map_one]
      simp only [ih, putStrings, List.map_flatMap]
  rw [e] at h2
  have := (List.sum_le_sum (l := kss)
    (f := fun ks => 430 * (ks.map fun k => ub + k.length + 1).sum + 140 + 30)
    (g := fun ks => 600 * ((ks.map fun k => ub + k.length + 1).sum + 1)) fun k _ => by omega
    ).trans_eq (List.sum_map_mul_left ..)
  exact h2.mono (by simp only [putCost]; omega)

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## Cutting the letters of a tape into segments -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- Whether a flag allows a segment: the flag `0` that nothing has been taken, the flag `1` that
something has been taken, and every other flag anything. -/
@[expose] def flagAllows : ℕ → Bool → Bool
  | 0, taken => !taken
  | 1, taken => taken
  | _, _ => true

/-- All ways to cut the letters `rest` with the separator `sep`. The partner at hand has the flag
`f`, `tk` says whether a letter has been taken for it, and `cur` is its string so far; `fs` and
`as` are the flags and the strings from the later tapes of the partners before it, and `out` are
the finished strings of the partners behind it. -/
def cuts (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ)
    (as rest out : List (List Bool)) : List (List (List Bool)) :=
  (if flagAllows f tk then
    match fs with
    | [] => if rest = [] then [cur :: out] else []
    | f' :: fs' => cuts sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)
  else []) ++
  match rest with
  | [] => []
  | a :: r => cuts sep f true (a ++ cur) fs as r out
termination_by fs.length + rest.length

/-- The cuts after the segment of the partner at hand is closed. -/
@[expose] def cutsClose (sep cur : List Bool) (fs : List ℕ) (as rest out : List (List Bool)) :
    List (List (List Bool)) :=
  match fs with
  | [] => if rest = [] then [cur :: out] else []
  | f' :: fs' => cuts sep f' false (sep ++ as.headD []) fs' as.tail rest (cur :: out)

/-- The cuts after a letter is taken for the partner at hand. -/
@[expose] def cutsTake (sep : List Bool) (f : ℕ) (cur : List Bool) (fs : List ℕ)
    (as rest out : List (List Bool)) : List (List (List Bool)) :=
  match rest with
  | [] => []
  | a :: r => cuts sep f true (a ++ cur) fs as r out

theorem cuts_eq (sep : List Bool) (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ)
    (as rest out : List (List Bool)) : cuts sep f tk cur fs as rest out =
      (if flagAllows f tk then cutsClose sep cur fs as rest out else []) ++
        cutsTake sep f cur fs as rest out := by
  rw [cuts.eq_def]
  cases fs <;> cases rest <;> rfl

/-- All ways to cut the letters `l` of a tape, for partners with the flags `fl` and the strings
`accs` from the later tapes; none if there is no partner. -/
@[expose] def tapeCuts (sep : List Bool) (fl : List ℕ) (accs l : List (List Bool)) :
    List (List (List Bool)) :=
  match fl with
  | [] => []
  | f :: fs => cuts sep f false (sep ++ accs.headD []) fs accs.tail l []

/-- A tape to be cut. -/
structure CutItem where
  /-- The flags of the partners, the last partner first. -/
  flags : List ℕ
  /-- The letters, in reverse order. -/
  letters : List (List Bool)

/-- A `CutItem` as a tree. -/
@[expose] def CutItem.enc (it : CutItem) : Tree :=
  .cons (listT (it.flags.map num)) (wordsEnc it.letters)

variable (A) in
/-- The cuts of one tape as a weighted list with weights `1`, the strings of the partners in the
order of their flags. -/
@[expose] def cutTape (sep : List Bool) (it : CutItem) (accs : List (List Bool)) :
    List (A × List (List Bool)) :=
  (tapeCuts sep it.flags accs it.letters).map fun out => ((1 : A), out.reverse)

variable (A) in
/-- The cuts of a list of tapes, the last tape first. -/
@[expose] def cutTapes (sep : List Bool) (items : List CutItem) (accs : List (List Bool)) :
    List (A × List (List Bool)) :=
  items.weightedFoldl (cutTape A sep) accs

/-- Every cut has one string for every partner. -/
private theorem length_of_mem_cuts {sep cur : List Bool} {f : ℕ} {tk : Bool} {fs : List ℕ}
    {as rest out l : List (List Bool)} (h : l ∈ cuts sep f tk cur fs as rest out) :
    l.length = fs.length + out.length + 1 := by
  fun_induction cuts sep f tk cur fs as rest out with
  | case1 f tk cur fs as rest out ihClose ihTake =>
    rw [List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases fs with
        | nil =>
          change l ∈ (if rest = [] then [cur :: out] else []) at h
          split at h
          · simp [List.mem_singleton.1 h]
          · exact (List.not_mem_nil h).elim
        | cons =>
          have := ihClose h
          simp only [List.length_cons] at this ⊢
          omega
      · exact (List.not_mem_nil h).elim
    · cases rest with
      | nil => exact (List.not_mem_nil h).elim
      | cons => exact ihTake h

/-- Every outcome of the cuts of a list of tapes has at most `N` strings if every tape has at most
`N` partners and there are at most `N` strings at the beginning. -/
theorem length_le_of_mem_cutTapes {sep : List Bool} {items : List CutItem}
    {accs : List (List Bool)} {N : ℕ} (h : ∀ it ∈ items, it.flags.length ≤ N)
    (ha : accs.length ≤ N) : ∀ r ∈ cutTapes A sep items accs, r.2.length ≤ N := by
  intro r hr
  simpa using List.mem_weightedFoldl_induction (Inv := fun _ s => s.length ≤ N) (m := 0)
    (fun it hit s _ _ q hq => by
      obtain ⟨out, hout, rfl⟩ := List.mem_map.1 hq
      have h1 := h it hit
      unfold tapeCuts at hout
      split at hout
      · exact absurd hout List.not_mem_nil
      · rename_i f fs hfl
        have := length_of_mem_cuts hout
        rw [hfl] at h1
        simp only [List.length_reverse, List.length_cons, List.length_nil] at this h1 ⊢
        omega) ha r hr

/-! ### The program -/

/-- The state of the cutting program. -/
private def segState (f : ℕ) (tk : Bool) (cur : List Bool) (fs : List ℕ)
    (as rest out : List (List Bool)) : Tree :=
  listT [num f, bit tk, ofBits cur, listT (fs.map num), wordsEnc as, wordsEnc rest, wordsEnc out]

/-- A field of the state, in the argument (program, state). -/
private abbrev fld (i : ℕ) : Fm := nthF i (.tl .id)

/-- Close the segment: go on with the next partner, or stop if there is none and no letter is
left. -/
private def closeF (sep : List Bool) : Fm :=
  .ite (fld 3) (.run (.hd .id) (.cons (.hd .id) (listF [.hd (fld 3), .quote .nil,
      appF (.quote (ofBits sep)) (.hd (fld 4)), .tl (fld 3), .tl (fld 4), fld 5,
      .cons (fld 2) (fld 6)])))
    (.ite (fld 5) .fail (.cons (fld 2) (fld 6)))

/-- Take a letter. -/
private def takeF : Fm :=
  .ite (fld 5) (.run (.hd .id) (.cons (.hd .id) (listF [fld 0, .quote one,
    appF (.hd (fld 5)) (fld 2), fld 3, fld 4, .tl (fld 5), fld 6]))) .fail

/-- The cutting program: close the segment if the flag allows it, or take a letter. -/
private def segB (sep : List Bool) : Fm :=
  .ite .guess (.ite (fld 0) (.ite (.tl (fld 0)) (closeF sep) (.ite (fld 1) (closeF sep) .fail))
    (.ite (fld 1) .fail (closeF sep))) takeF

/-- **The cutting program makes all cuts**, at a cost linear in the number of letters and
partners. -/
private theorem segB_does {sep : List Bool} {c : ℕ} (hsep : sep.length ≤ c) (n : ℕ) :
    ∀ f tk cur fs as rest out, fs.length + rest.length = n → (∀ a ∈ rest, a.length ≤ c) →
      Does θ (segB sep) (.cons (segB sep).code (segState f tk cur fs as rest out))
        ((cuts sep f tk cur fs as rest out).map fun o => ((1 : A), wordsEnc o))
        ((62 * c + 300) * (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f tk cur fs as rest out hn hc
  set x := Tree.cons (segB sep).code (segState f tk cur fs as rest out)
  have hx : Gives θ .id x x 1 := Gives.id x
  have g0 : Gives θ (fld 0) x (num f) 3 := nthF_gives 0 hx.tl
  have g1 : Gives θ (fld 1) x (bit tk) 4 := nthF_gives 1 hx.tl
  have g2 : Gives θ (fld 2) x (ofBits cur) 5 := nthF_gives 2 hx.tl
  have g3 : Gives θ (fld 3) x (listT (fs.map num)) 6 := nthF_gives 3 hx.tl
  have g4 : Gives θ (fld 4) x (wordsEnc as) 7 := nthF_gives 4 hx.tl
  have g5 : Gives θ (fld 5) x (wordsEnc rest) 8 := nthF_gives 5 hx.tl
  have g6 : Gives θ (fld 6) x (wordsEnc out) 9 := nthF_gives 6 hx.tl
  -- a recursive call
  have hrec : ∀ f tk cur fs' as rest' out, fs'.length + rest'.length < n →
      (∀ a ∈ rest', a.length ≤ c) → Does θ (Fm.ofTree (segB sep).code)
        (.cons (segB sep).code (segState f tk cur fs' as rest' out))
        ((cuts sep f tk cur fs' as rest' out).map fun o => ((1 : A), wordsEnc o))
        ((62 * c + 300) * n) := fun f tk cur fs' as rest' out h1 h2 => by
    rw [Fm.ofTree_code]
    exact (ih _ h1 f tk cur fs' as rest' out rfl h2).mono (Nat.mul_le_mul_left _ h1)
  have hclose : Does θ (closeF sep) x
      ((cutsClose sep cur fs as rest out).map fun o => ((1 : A), wordsEnc o))
      ((62 * c + 300) * n + 62 * c + 200) := by
    cases fs with
    | nil =>
      cases rest with
      | nil => exact (Does.ite_false g3 (Does.ite_false g5 (g2.cons g6))).mono (by omega)
      | cons a r => exact (Does.ite_false g3 (Does.ite_true g5 (by simp [wordsEnc, listT])
          (Does.fail x))).mono (by omega)
    | cons f' fs' =>
      have e : Gives θ (appF (.quote (ofBits sep)) (.hd (fld 4))) x (ofBits (sep ++ as.headD []))
          _ := appF_gives_ofBits (Gives.quote _ x) (hd_wordsEnc as ▸ g4.hd)
      refine (Does.ite_true g3 (by simp [listT]) (Does.run hx.hd (hx.hd.cons (g3.hd.cons
        ((Gives.quote _ x).cons (e.cons (g3.tl.cons ((tl_wordsEnc as ▸ g4.tl).cons
        (g5.cons ((g2.cons g6).cons (Gives.quote _ x))))))))) (hrec f' false
        (sep ++ as.headD []) fs' as.tail rest (cur :: out)
        (by simp only [List.length_cons] at hn; omega) hc))).mono (by omega)
  have htake : Does θ takeF x ((cutsTake sep f cur fs as rest out).map fun o =>
      ((1 : A), wordsEnc o)) ((62 * c + 300) * n + 62 * c + 200) := by
    cases rest with
    | nil => exact (Does.ite_false g5 (Does.fail x)).mono (by omega)
    | cons a r =>
      have ha := hc a List.mem_cons_self
      refine (Does.ite_true g5 (by simp [wordsEnc, listT]) (Does.run hx.hd (hx.hd.cons (g0.cons
        ((Gives.quote _ x).cons ((appF_gives_ofBits g5.hd g2).cons (g3.cons (g4.cons
        (g5.tl.cons (g6.cons (Gives.quote _ x))))))))) (hrec f true (a ++ cur) fs as r out
        (by simp only [List.length_cons] at hn; omega)
        fun b hb => hc b (List.mem_cons_of_mem _ hb)))).mono (by omega)
  have hflag : Does θ (.ite (fld 0) (.ite (.tl (fld 0)) (closeF sep) (.ite (fld 1) (closeF sep)
      .fail)) (.ite (fld 1) .fail (closeF sep))) x
      ((if flagAllows f tk then cutsClose sep cur fs as rest out else []).map fun o =>
        ((1 : A), wordsEnc o)) ((62 * c + 300) * n + 62 * c + 230) := by
    rcases f with _ | _ | f <;> cases tk
    · exact (Does.ite_false g0 (Does.ite_false g1 hclose)).mono (by omega)
    · exact (Does.ite_false g0 (Does.ite_true g1 (by simp [bit, one]) (Does.fail x))).mono
        (by omega)
    · exact (Does.ite_true g0 (by simp [num]) (Does.ite_false g0.tl (Does.ite_false g1
        (Does.fail x)))).mono (by omega)
    · exact (Does.ite_true g0 (by simp [num]) (Does.ite_false g0.tl (Does.ite_true g1
        (by simp [bit, one]) hclose))).mono (by omega)
    all_goals exact (Does.ite_true g0 (by simp [num]) (Does.ite_true g0.tl (by simp [num])
      hclose)).mono (by omega)
  refine ((Does.either hflag htake).of_eq ?_).mono ?_
  · rw [cuts_eq, List.map_append]
  · rw [Nat.mul_succ]
    omega

/-- One tape: the argument is (item, strings from the later tapes). -/
private def tapeF (sep : List Bool) : Fm :=
  .ite (.hd (.hd .id)) (lett (lett (.cons (.quote (segB sep).code) (listF [.hd (.hd (.hd .id)),
      .quote .nil, appF (.quote (ofBits sep)) (.hd (.tl .id)), .tl (.hd (.hd .id)), .tl (.tl .id),
      .tl (.hd .id), .quote .nil])) (segB sep)) (foldF .id (.quote .nil) .id)) .fail

private theorem tapeF_does {sep : List Bool} {c : ℕ} (hsep : sep.length ≤ c) (it : CutItem)
    (accs : List (List Bool)) (hc : ∀ a ∈ it.letters, a.length ≤ c) :
    Does θ (tapeF sep) (.cons it.enc (wordsEnc accs))
      ((cutTape A sep it accs).map (Prod.map id wordsEnc))
      ((62 * c + 700) * (it.flags.length + it.letters.length + 1)) := by
  obtain ⟨fl, l⟩ := it
  set x := Tree.cons (CutItem.enc ⟨fl, l⟩) (wordsEnc accs)
  have hx : Gives θ .id x x 1 := Gives.id x
  dsimp only at hc ⊢
  cases fl with
  | nil => exact ((Does.ite_false hx.hd.hd (Does.fail x)).of_eq rfl).mono (by nlinarith)
  | cons f fs =>
    have e1 : Gives θ (.cons (.quote (segB sep).code) (listF [.hd (.hd (.hd .id)), .quote .nil,
        appF (.quote (ofBits sep)) (.hd (.tl .id)), .tl (.hd (.hd .id)), .tl (.tl .id),
        .tl (.hd .id), .quote .nil])) x (.cons (segB sep).code
          (segState f false (sep ++ accs.headD []) fs accs.tail l [])) (62 * c + 100) :=
      ((Gives.quote _ x).cons (hx.hd.hd.hd.cons ((Gives.quote _ x).cons
        ((appF_gives_ofBits (Gives.quote _ x) (hd_wordsEnc accs ▸ hx.tl.hd)).cons
        (hx.hd.hd.tl.cons ((tl_wordsEnc accs ▸ hx.tl.tl).cons (hx.hd.tl.cons
        ((Gives.quote _ x).cons (Gives.quote _ x))))))))).mono (by omega)
    have e2 := Does.of_gives e1 (segB_does (θ := θ) (A := A) hsep _ f false _ fs accs.tail l []
      rfl hc)
    have e3 := Does.lett_enc_enc (l := (cuts sep f false (sep ++ accs.headD []) fs accs.tail l
      []).map ((1 : A), ·)) (enc := wordsEnc) (f := fun o => [((1 : A), o.reverse)])
      (enc' := wordsEnc) (G := foldF .id (.quote .nil) .id) (d := (fs.length + 1) * 31 + 22)
      (by simpa [Function.comp_def] using e2) fun b hb => by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hb
        have h := rev_gives (θ := θ) (Gives.quote (listT []) (wordsEnc o)) (Gives.id _)
        simp only [wordsEnc, List.append_nil, ← List.map_reverse, List.length_map,
          length_of_mem_cuts ho, List.length_nil] at h ⊢
        exact h.mono (by omega)
    refine ((Does.ite_true hx.hd.hd (by simp [x, CutItem.enc, listT]) e3).of_eq ?_).mono ?_
    · simp [cutTape, tapeCuts, List.weightedBind, List.flatMap_map, ← List.map_eq_flatMap,
        Function.comp_def]
    · simp only [List.length_cons]
      nlinarith

/-- **One formula makes the cuts of a list of tapes.** Its argument is the pair of the list of the
items of the tapes, the last tape first, and the strings of the partners from the later tapes. -/
theorem exists_formula_cutTapes (sep : List Bool) : ∃ F, ∀ (c N : ℕ) (items : List CutItem)
    (accs : List (List Bool)), sep.length ≤ c →
      (∀ it ∈ items, it.flags.length + it.letters.length ≤ N ∧ ∀ a ∈ it.letters, a.length ≤ c) →
      Does θ F (.cons (listT (items.map CutItem.enc)) (wordsEnc accs))
        ((cutTapes A sep items accs).map (Prod.map id wordsEnc))
        ((62 * c + 800) * (items.length * (N + 1) + 1)) := by
  refine ⟨foldF (tapeF sep) (.tl .id) (.hd .id), fun c N items accs hsep hc => ?_⟩
  have h := foldF_does_enc (θ := θ) (encE := CutItem.enc) (enc := wordsEnc) (f := cutTape A sep)
    (x := .cons (listT (items.map CutItem.enc)) (wordsEnc accs)) (xs := items)
    (Inv := fun _ _ => True)
    (d := fun it => (62 * c + 700) * (it.flags.length + it.letters.length + 1))
    (Gives.id _).tl (Gives.id _).hd (fun it _ accs hit _ =>
      ⟨tapeF_does hsep it accs (hc it hit).2, fun _ _ => trivial⟩) trivial
  refine h.mono ?_
  have h1 : (items.map fun it =>
      (62 * c + 700) * (it.flags.length + it.letters.length + 1) + 30).sum ≤
      items.length * ((62 * c + 700) * (N + 1) + 30) :=
    List.sum_map_le_length_mul fun it hit =>
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by have := (hc it hit).1; omega)) 30
  have h2 : items.length * ((62 * c + 700) * (N + 1) + 30) ≤
      (62 * c + 800) * (items.length * (N + 1)) := by nlinarith
  rw [mul_add_one]
  omega

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## The program of a role -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- A term whose value is `a`, if there is one, and otherwise an arbitrary term. -/
noncomputable def termOf (θ : List Bool → A) (a : A) : WE :=
  @Classical.epsilon WE ⟨.zero⟩ fun e => e.val θ = a

theorem val_termOf {a : A} (h : ∃ e : WE, e.val θ = a) : (termOf θ a).val θ = a :=
  Classical.epsilon_spec h

section Role

variable (L : Cut.Law A) (p : L.Role)

/-- The slots of a role, as a list. -/
@[expose] noncomputable def slotList : List (L.SlotAt p) := Finset.univ.toList

/-- The channels of a role, as a list. -/
@[expose] noncomputable def channelList : List (L.ChannelAt p) := Finset.univ.toList

/-- The position of a slot in `slotList`. -/
@[expose] noncomputable def slotIndex (e : L.SlotAt p) : Fin (slotList L p).length :=
  ⟨(slotList L p).idxOf e, List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))⟩

/-- What a role guesses in one block: an index of the law and a string on every channel. -/
abbrev RoleChoice : Type := Σ i : L.Index, ∀ ν : L.ChannelAt p, BitString (L.length i ν)

variable (θ) in
/-- The table of a role as a transducer with one control, an input list for every slot and an
output list for every channel: a choice is a `RoleChoice`, whose weight is a term (`termOf`) for
the entry of the table at the bits read and the guessed strings, and which pushes, on every
channel, the label of the index followed by the string on the channel, reversed. -/
@[expose] noncomputable def roleTable (_ : Fin 1) (v : Fin (slotList L p).length → Bool) :
    List (Transducer.Choice 1 (channelList L p).length Bool) :=
  (Finset.univ : Finset (RoleChoice L p)).toList.map fun z =>
    ⟨termOf θ (L.table p z.1 (fun e => v (slotIndex L p e)) z.2), 0,
      fun j => (List.ofFn (L.label z.1) ++ List.ofFn (z.2 ((channelList L p).get j))).reverse⟩

variable (θ) in
/-- What a role does with a trie whose entry at a key `k` has the bits `ct k`: if no unit at the
keys of the slots is empty, the transducer of the role runs for `tt * ub` steps on the streams of
the slots, and the strings that it emits, reversed and closed by the bit `1`, are written at the
keys of the channels; if a unit is empty, nothing. -/
@[expose] noncomputable def roleSem (ub : ℕ) (ct : List Bool → List Bool) (tt : ℕ)
    (slots keys : List (List (List Bool))) (t : Tree) : List (A × Tree) :=
  if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then
    (Transducer.run θ (roleTable θ L p) (tt * ub)
      ⟨0, fun i => (slots.map fun es => es.reverse.flatMap ct).getD i [], fun _ => []⟩).weightedBind
      fun s => (putStrings ub keys (List.ofFn fun j => (s.outputs j).reverse ++ [true]) t).map
        ((1 : A), ·)
  else []

end Role

/-! ### Streams -/

/-- Put the unit at a key in front of a stream: the argument is (key, (trie, stream)). -/
private def streamStep : Fm := .ite (getF (.hd .id) (.hd (.tl .id)))
  (.cons (.hd (.tl .id)) (appF (getF (.hd .id) (.hd (.tl .id))) (.tl (.tl .id)))) .fail

/-- The stream of the units at a list of keys: the argument is (trie, keys). -/
private def streamF : Fm :=
  lett (foldF streamStep (.cons (.hd .id) (.quote .nil)) (.tl .id)) (.tl .id)

/-- The stream of the units at the keys of one slot of several: the argument is (keys, (trie,
streams)). -/
private def streamsStep : Fm :=
  .cons (.hd (.tl .id)) (.cons (lett (.cons (.hd (.tl .id)) (.hd .id)) streamF) (.tl (.tl .id)))

/-- The streams of the slots: the argument is (trie, lists of keys). -/
private def streamsF : Fm := lett (foldF streamsStep (.cons (.hd .id) (.quote .nil)) (.tl .id))
  (foldF .id (.quote .nil) (.tl .id))

private theorem foldl_append_flatMap (ct : List Bool → List Bool) (es : List (List Bool)) :
    ∀ acc, es.foldl (fun acc k => ct k ++ acc) acc = es.reverse.flatMap ct ++ acc := by
  intro acc
  rw [List.foldl_eq_foldr_reverse, List.foldr_append_eq_append, List.flatMap_def]

private theorem streamF_does {ub : ℕ} {t : Tree} (ht : StoreBound ub t) (es : List (List Bool)) :
    Does θ streamF (.cons t (wordsEnc es))
      ((if ∀ k ∈ es, (tget k t).path ≠ [] then
        [((1 : A), es.reverse.flatMap fun k => (tget k t).path)] else []).map (Prod.map id ofBits))
      (400 * (es.map fun k => ub + k.length + 1).sum + 60) := by
  have h1 := foldF_does_enc (θ := θ) (encE := ofBits) (xs := es) (x := .cons t (wordsEnc es))
    (enc := fun acc => .cons t (ofBits acc)) (s₀ := [])
    (f := fun k acc => if (tget k t).path ≠ [] then [((1 : A), (tget k t).path ++ acc)] else [])
    (Inv := fun _ _ => True) (d := fun k => 370 * (ub + k.length + 1)) (step := streamStep)
    ((Gives.id _).hd.cons (Gives.quote _ _)) (Gives.id _).tl (fun k _ acc _ _ => by
      set y := Tree.cons (ofBits k) (.cons t (ofBits acc))
      have g := getF_gives (θ := θ) (p := ofBits k) (t := t) (Gives.id y).hd (Gives.id y).tl.hd
      simp only [path_ofBits, len_ofBits] at g
      rw [(ht.tget k).1] at g
      have hk := (ht.tget k).2
      refine ⟨?_, fun _ _ => trivial⟩
      by_cases h : (tget k t).path = []
      · rw [h] at g
        exact ((Does.ite_false g (Does.fail y)).of_eq (by simp [h])).mono (by omega)
      · exact ((Does.ite_true g (by cases e : (tget k t).path <;> simp_all [ofBits])
          ((Gives.id y).tl.hd.cons (appF_gives_ofBits g (Gives.id y).tl.tl))).of_eq
          (by simp [h, y])).mono (by omega)) trivial
  rw [List.weightedFoldl_ite (fun k => (tget k t).path ≠ []) (fun k acc => (tget k t).path ++ acc),
    foldl_append_flatMap, List.append_nil] at h1
  have h2 := Does.lett_enc_enc (G := .tl .id) (f := fun acc => [((1 : A), acc)]) (enc' := ofBits)
    (d := 2) h1 fun _ _ => (Gives.id _).tl
  refine (h2.of_eq (by split_ifs <;> simp [List.weightedBind])).mono ?_
  have := List.sum_le_sum (l := es) (f := fun k => 370 * (ub + k.length + 1) + 30)
    (g := fun k => 400 * (ub + k.length + 1)) fun k _ => by omega
  rw [List.sum_map_mul_left] at this
  omega

/-- The streams of the slots. -/
private theorem streamsF_does {ub : ℕ} {t : Tree} (ht : StoreBound ub t)
    (slots : List (List (List Bool))) :
    Does θ streamsF (.cons t (keysEnc slots))
      ((if ∀ es ∈ slots, ∀ k ∈ es, (tget k t).path ≠ [] then [((1 : A), slots.map fun es =>
        es.reverse.flatMap fun k => (tget k t).path)] else []).map (Prod.map id wordsEnc))
      (500 * (putCost ub slots + 1)) := by
  set ct := fun k => (tget k t).path
  have h1 := foldF_does_enc (θ := θ) (encE := wordsEnc) (xs := slots)
    (x := .cons t (keysEnc slots)) (enc := fun acc => .cons t (wordsEnc acc)) (s₀ := [])
    (f := fun es acc => if ∀ k ∈ es, ct k ≠ [] then [((1 : A), es.reverse.flatMap ct :: acc)]
      else []) (Inv := fun _ _ => True)
    (d := fun es => 400 * (es.map fun k => ub + k.length + 1).sum + 100) (step := streamsStep)
    ((Gives.id _).hd.cons (Gives.quote _ _)) (Gives.id _).tl (fun es _ acc _ _ => by
      set y := Tree.cons (wordsEnc es) (.cons t (wordsEnc acc))
      refine ⟨((Does.cons (Gives.id y).tl.hd (Does.cons (Does.of_gives ((Gives.id y).tl.hd.cons
        (Gives.id y).hd) (streamF_does ht es)) (Gives.id y).tl.tl)).of_eq ?_).mono (by omega),
        fun _ _ => trivial⟩
      split_ifs <;> simp [y, ct, wordsEnc, listT]) trivial
  rw [List.weightedFoldl_ite] at h1
  have e : ∀ (l : List (List (List Bool))) acc,
      l.foldl (fun acc es => es.reverse.flatMap ct :: acc) acc =
        (l.map fun es => es.reverse.flatMap ct).reverse ++ acc := fun l => by
    induction l <;> simp_all
  rw [e, List.append_nil] at h1
  have h2 := Does.lett_enc_enc (G := foldF .id (.quote .nil) (.tl .id))
    (f := fun acc => [((1 : A), acc.reverse)]) (enc' := wordsEnc) (d := slots.length * 31 + 25) h1
    fun b hb => by
      have hl : b.2.length = slots.length := by split_ifs at hb <;> simp_all
      have := rev_gives (θ := θ) (xs := b.2.map ofBits) (Gives.quote (listT [])
        (.cons t (wordsEnc b.2))) (Gives.id _).tl
      rw [List.append_nil, ← List.map_reverse, List.length_map, hl] at this
      exact this.mono (by omega)
  refine (h2.of_eq (by split_ifs <;> simp [List.weightedBind])).mono ?_
  have h3 := List.sum_le_sum (l := slots)
    (f := fun es => 400 * (es.map fun k => ub + k.length + 1).sum + 100 + 30)
    (g := fun es => 400 * ((es.map fun k => ub + k.length + 1).sum + 1)) fun k _ => by omega
  have h4 := List.length_le_sum_of_one_le (slots.map fun es =>
    (es.map fun k => ub + k.length + 1).sum + 1) (by simp)
  simp only [List.sum_map_mul_left, List.length_map, putCost] at h3 h4 ⊢
  omega

/-! ### The number of steps and the end -/

/-- The number `tt * ub` of steps: the argument is (`num ub`, (trie, (`num tt`, …))). -/
private def yardF : Fm := .tl (foldF (.cons (.hd (.tl .id)) (appF (.hd (.tl .id)) (.tl (.tl .id))))
  (.cons (.hd .id) (.quote .nil)) (.hd (.tl (.tl .id))))

private theorem yardF_gives (ub tt : ℕ) (t y : Tree) :
    Gives θ yardF (.cons (num ub) (.cons t (.cons (num tt) y))) (num (tt * ub))
      (tt * (62 * ub + 100) + 60) := by
  have hy : Gives θ (.hd (.tl (.tl .id))) (.cons (num ub) (.cons t (.cons (num tt) y))) (num tt)
    4 := (Gives.id _).tl.tl.hd
  have h := foldF_gives_enc (θ := θ) (encE := fun _ : Unit => (.nil : Tree))
    (enc := fun k : ℕ => .cons (num ub) (num k)) (s₀ := 0) (g := fun _ k => ub + k)
    (Inv := fun _ _ => True) (d := fun _ => 62 * ub + 60) (xs := List.replicate tt ())
    (step := .cons (.hd (.tl .id)) (appF (.hd (.tl .id)) (.tl (.tl .id))))
    (x := .cons (num ub) (.cons t (.cons (num tt) y))) ((Gives.id _).hd.cons (Gives.quote _ _))
    (by simpa [← num_eq_listT_replicate] using hy) (fun _ _ k _ _ => by
      have ga : Gives θ (.hd (.tl .id)) (.cons .nil (.cons (num ub) (num k)))
          (listT (List.replicate ub .nil)) 3 :=
        num_eq_listT_replicate ub ▸ (Gives.id _).tl.hd
      have gb : Gives θ (.tl (.tl .id)) (.cons .nil (.cons (num ub) (num k)))
          (listT (List.replicate k .nil)) 3 :=
        num_eq_listT_replicate k ▸ (Gives.id _).tl.tl
      have g := appF_gives ga gb
      rw [← List.replicate_add, ← num_eq_listT_replicate, List.length_replicate] at g
      exact ⟨((Gives.id _).tl.hd.cons g).mono (by omega), trivial⟩) trivial
  have e : ∀ tt m, (List.replicate tt ()).foldl (fun k _ => ub + k) m = tt * ub + m := fun tt => by
    induction tt with
    | zero => simp
    | succ tt ih => intro m; rw [List.replicate_succ, List.foldl_cons, ih]; ring
  rw [e, add_zero] at h
  refine h.tl.mono ?_
  simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
  nlinarith

/-- The arguments of the writing of the strings that a role emits: the argument is ((`num ub`,
(trie, (`num tt`, (slots, keys)))), state of the transducer). -/
private def endF : Fm := .cons (.hd (.hd .id)) (.cons (.tl (.tl (.tl (.tl (.hd .id)))))
  (.cons (mapF (foldF .id (.quote (ofBits [true])) (.tl .id)) (.quote .nil) (.tl (.tl (.tl .id))))
    (.hd (.tl (.hd .id)))))

private theorem endF_gives {nC nI nO m : ℕ} (ub : ℕ) (t y sl ks : Tree)
    (s : Transducer.State nC nI nO Bool) (hm : ∀ j, (s.outputs j).length ≤ m) :
    Gives θ endF (.cons (.cons (num ub) (.cons t (.cons y (.cons sl ks)))) (s.enc bit))
      (.cons (num ub) (.cons ks (.cons (wordsEnc (List.ofFn fun j => (s.outputs j).reverse ++
        [true])) t))) (nO * (31 * m + 70) + 50) := by
  have h := mapF_gives (θ := θ) (step := foldF .id (.quote (ofBits [true])) (.tl .id))
    (g := fun y => ofBits (y.path.reverse ++ [true])) (d := fun _ => 31 * m + 30)
    (Gives.quote .nil (.cons (.cons (num ub) (.cons t (.cons y (.cons sl ks)))) (s.enc bit)))
    (Gives.id _).tl.tl.tl fun z hz => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      have := rev_gives_ofBits (θ := θ) (Gives.quote (ofBits [true]) _)
        (listT_ofBits (s.outputs j) ▸ (Gives.id (.cons .nil (listT ((s.outputs j).map bit)))).tl)
      rw [listT_ofBits, path_ofBits]
      exact this.mono (by have := hm j; omega)
  simp only [wordsEnc, List.map_ofFn, Function.comp_def, listT_ofBits, path_ofBits] at h ⊢
  refine ((Gives.id _).hd.hd.cons ((Gives.id _).hd.tl.tl.tl.tl.cons (h.cons
    (Gives.id _).hd.tl.hd))).mono ?_
  simp only [List.ofFn_const, List.sum_replicate, smul_eq_mul]
  nlinarith

/-! ### The role -/

/-- **One formula plays a role.** Its argument is (`num ub`, (trie, (`num tt`, (keys of the slots,
keys of the channels)))); the trie holds units of at most `ub` bits. -/
theorem exists_formula_roleSem (L : Cut.Law A) (p : L.Role) : ∃ F κ, ∀ (ub tt : ℕ)
    (slots keys : List (List (List Bool))) (t : Tree), StoreBound ub t →
      slots.length = (slotList L p).length →
      Does θ F (.cons (num ub) (.cons t (.cons (num tt) (.cons (keysEnc slots) (keysEnc keys)))))
        (roleSem θ L p ub (fun k => (tget k t).path) tt slots keys t)
        (κ * (tt * (ub + 1) + putCost ub slots + putCost ub keys + 1)) := by
  obtain ⟨R, κ, hR⟩ := Transducer.exists_formula_run (θ := θ) bit (roleTable θ L p)
  obtain ⟨κ', hκ'⟩ := Transducer.exists_length_le_of_mem_run (θ := θ) (roleTable θ L p)
  obtain ⟨P, hP⟩ := exists_formula_putStrings (A := A) (θ := θ)
  set nO := (channelList L p).length
  refine ⟨lett (.cons .id (lett (.cons yardF (.cons (.quote (num 0)) (.cons (lett (.cons (.hd
    (.tl .id)) (.hd (.tl (.tl (.tl .id))))) streamsF) (.quote (listT (List.replicate nO .nil))))))
    R)) (lett endF P), κ + nO * (31 * κ' + 100) + 2000, fun ub tt slots keys t ht hsl => ?_⟩
  set x := Tree.cons (num ub) (.cons t (.cons (num tt) (.cons (keysEnc slots) (keysEnc keys))))
  set ct := fun k => (tget k t).path
  set bs := slots.map fun es => es.reverse.flatMap ct
  let s₀ : Transducer.State 1 (slotList L p).length nO Bool :=
    ⟨0, fun i => bs.getD i [], fun _ => []⟩
  have hs₀ : s₀.enc bit = .cons (num 0) (.cons (wordsEnc bs) (listT (List.replicate nO .nil))) := by
    have e : (List.ofFn fun i : Fin (slotList L p).length => ofBits (bs.getD i [])) =
        bs.map ofBits := List.ext_getElem (by simp [bs, hsl]) fun i h1 h2 => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
    simp only [Transducer.State.enc, s₀, e, List.map_nil, List.ofFn_const]
    rfl
  have h1 := Does.cons (yardF_gives (θ := θ) ub tt t _) (Does.cons (Gives.quote (num 0) x)
    (Does.cons (Does.of_gives ((Gives.id x).tl.hd.cons (Gives.id x).tl.tl.tl.hd)
      (streamsF_does (A := A) ht slots)) (Gives.quote (listT (List.replicate nO .nil)) x)))
  have h2 := Does.lett_enc_enc (G := R) (enc := fun s => .cons (num (tt * ub)) (s.enc bit))
    (l := if ∀ es ∈ slots, ∀ k ∈ es, ct k ≠ [] then [((1 : A), s₀)] else [])
    (f := Transducer.run θ (roleTable θ L p) (tt * ub)) (enc' := Transducer.State.enc bit)
    (d := κ * (tt * ub + 1)) (h1.of_eq (by split_ifs <;> simp [hs₀, bs, ct])) fun b _ => hR _ b.2
  have h3 := Does.letk_enc (G := lett endF P) (f := fun s => (putStrings ub keys
    (List.ofFn fun j => (s.outputs j).reverse ++ [true]) t).map ((1 : A), ·))
    (d := nO * (31 * (κ' * (tt * ub)) + 70) + 50 + 600 * (putCost ub keys + 1) + 2) h2
    fun b hb => by
      obtain ⟨a, ha, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 hb
      have ha2 : a.2 = s₀ := by split_ifs at ha <;> simp_all
      rw [ha2] at hr
      exact Does.of_gives
        (endF_gives ub t _ _ _ r.2 (fun j => hκ' (tt * ub) s₀ (fun _ => rfl) r hr j))
        (hP ub keys _ t)
  refine (h3.of_eq ?_).mono ?_
  · simp only [roleSem]
    split_ifs
    · rw [List.weightedBind_singleton_one]
    · rfl
  · have hN1 : tt * ub ≤ tt * (ub + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hN2 : tt * (62 * ub + 100) ≤ 100 * (tt * (ub + 1)) := by nlinarith
    set N := tt * (ub + 1) + putCost ub slots + putCost ub keys + 1 with hN
    have b2 : κ' * (tt * ub) ≤ κ' * N := Nat.mul_le_mul_left _ (by omega)
    have b3 : κ * (tt * ub + 1) ≤ κ * N := Nat.mul_le_mul_left _ (by omega)
    have b4 : nO * (31 * (κ' * (tt * ub)) + 70) ≤ nO * (31 * (κ' * N) + 100 * N) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (κ + nO * (31 * κ' + 100) + 2000) * N =
        κ * N + nO * (31 * (κ' * N) + 100 * N) + 2000 * N := by ring
    rw [e]
    omega

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## The program of a base party -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cslib.Circuits.Arithmetic.Separation.Interpreter
  Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

/-- The tape of a channel and its side; the input channel is the side `true` of `none`. -/
@[expose] def channelSide {S : Type} : Tape.Ch S Unit → Option S × Bool
  | .tp s b => (some s, b)
  | .inp _ => (none, true)

/-- The code of a letter. -/
@[expose] def letterCode {Γ : Type} {c : ℕ} (cb : Option Γ → Fin c → Bool) (a : Γ) : List Bool :=
  List.ofFn (cb (some a))

/-- The separator: the code of `none`. -/
@[expose] def separator {Γ : Type} {c : ℕ} (cb : Option Γ → Fin c → Bool) : List Bool :=
  List.ofFn (cb none)

section Tapes

variable (S : Type) [Fintype S]

/-- The tapes, `none` being the input, in a fixed order. -/
@[expose] noncomputable def tapes : List (Option S) := Finset.univ.toList

/-- The number of tapes, with the input. -/
noncomputable abbrev tapeCount : ℕ := (tapes S).length

/-- Output lists of a simulation: one for every side of every tape, the sides `false` first. -/
abbrev Outputs : Type := Fin (tapeCount S + tapeCount S) → List (List Bool)

variable {S}

/-- Output lists as a tree. -/
private noncomputable def Outputs.enc (o : Outputs S) : Tree :=
  listT (List.ofFn fun j => wordsEnc (o j))

/-- The tape and the side of an output list. -/
@[expose] noncomputable def outputSide (j : Fin (tapeCount S + tapeCount S)) : Option S × Bool :=
  Fin.addCases (fun i => ((tapes S).get i, false)) (fun i => ((tapes S).get i, true)) j

/-- The tapes to cut for the strings that a base party writes: for every tape, the last first, the
flags of its row and the letters on its side `false`. -/
@[expose] noncomputable def writeItems (flags : List (List ℕ)) (o : Outputs S) : List CutItem :=
  List.ofFn fun i : Fin (tapeCount S) => ⟨flags.getD i.rev [], o (Fin.castAdd _ i.rev)⟩

/-- The tapes to cut for the strings that a base party reads: for every tape, the last first, the
flag `2` for each of `m` partners and the letters on its side `true`. -/
@[expose] noncomputable def readItems (m : ℕ) (o : Outputs S) : List CutItem :=
  List.ofFn fun i : Fin (tapeCount S) => ⟨List.replicate m 2, o (Fin.natAdd _ i.rev)⟩

variable (A) in
/-- Cut the letters of the tapes `items` for `m` partners, each starting from the closing bit `1`,
and write the strings that the partners get, in their order, at the lists of keys `kss`. -/
@[expose] def cutPut (sep : List Bool) (ub : ℕ) (items : List CutItem) (m : ℕ)
    (kss : List (List (List Bool))) (t : Tree) : List (A × Tree) :=
  (cutTapes A sep items (List.replicate m [true])).weightedBind fun s =>
    (putStrings ub kss s.reverse t).map ((1 : A), ·)

variable (A) in
/-- What a base party with the output lists `o` does with a trie: it writes the units of the
strings to its partners, then those of the strings from its partners. -/
@[expose] noncomputable def packSem (sep : List Bool) (ub : ℕ) (B : Body) (o : Outputs S)
    (t : Tree) : List (A × Tree) :=
  (cutPut A sep ub (writeItems B.flags o) B.writeKeys.length B.writeKeys t).weightedBind fun t1 =>
    cutPut A sep ub (readItems B.writeKeys.length o) B.writeKeys.length B.readKeys t1

theorem StoreBound.of_mem_packSem {sep : List Bool} {ub : ℕ} {B : Body} {o : Outputs S}
    {t : Tree} {q : A × Tree} (h : StoreBound ub t) (hq : q ∈ packSem A sep ub B o t) :
    StoreBound ub q.2 := by
  have hcp : ∀ {items m kss t} {q : A × Tree}, StoreBound ub t →
      q ∈ cutPut A sep ub items m kss t → StoreBound ub q.2 := fun ht hq => by
    obtain ⟨a, -, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 hq
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hr
    exact ht.of_mem_putStrings ht'
  obtain ⟨a, ha, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 hq
  exact hcp (q := r) (hcp h ha) hr

variable [DecidableEq S]

/-- The output lists of an input part with the codes `part` of its letters: they are on the side
`false` of the input. -/
@[expose] noncomputable def inputOutputs (part : List (List Bool)) : Outputs S :=
  fun j => if outputSide j = (none, false) then part else []

end Tapes

section Automaton

variable {Γ S Q : Type} [Fintype Γ] [Fintype S] [DecidableEq S] [Fintype Q] {c : ℕ}

/-- What a letter of the automaton pushes on an output list: its code, if the output list is the
side of its channel, and nothing otherwise or for the idle letter. -/
@[expose] noncomputable def letterPush (cb : Option Γ → Fin c → Bool) :
    Tape.Letter S Unit Γ → Fin (tapeCount S + tapeCount S) → List (List Bool)
  | none, _ => []
  | some (ch, a), j => if channelSide ch = outputSide j then [letterCode cb a] else []

variable (θ) in
/-- The automaton `mu` as a transducer whose controls are the numbers of the states: a choice is a
letter and a next state, whose weight is a term (`termOf`) for the entry of the matrix of the
letter, and which pushes what the letter pushes. -/
@[expose] noncomputable def simTable (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (q : Fin (Fintype.card Q)) (_ : Fin 0 → Bool) :
    List (Transducer.Choice (Fintype.card Q) (tapeCount S + tapeCount S) (List Bool)) :=
  (Finset.univ : Finset (Tape.Letter S Unit Γ × Q)).toList.map fun z =>
    ⟨termOf θ (mu z.1 ((Fintype.equivFin Q).symm q) z.2), Fintype.equivFin Q z.2, letterPush cb z.1⟩

variable (θ) in
/-- The simulation of `T` steps of the automaton from the state with number `q`, ending in the
state with number `q'`: the weighted list of the output lists. -/
@[expose] noncomputable def simSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) (T : ℕ) (q q' : Fin (Fintype.card Q)) :
    List (A × Outputs S) :=
  (Transducer.run θ (simTable θ mu cb) T ⟨q, Fin.elim0, fun _ => []⟩).weightedBind fun s =>
    if s.control = q' then [(1, s.outputs)] else []

/-! ### The programs -/

private theorem exists_formula_simSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) : ∃ F κ, ∀ (T : ℕ) (q q' : Fin (Fintype.card Q)),
      Does θ F (.cons (num T) (.cons (num q) (num q')))
        ((simSem θ mu cb T q q').map (Prod.map id Outputs.enc)) (κ * (T + 1)) := by
  obtain ⟨R, κ, hR⟩ := Transducer.exists_formula_run (θ := θ) ofBits (simTable θ mu cb)
  set n := tapeCount S + tapeCount S
  refine ⟨lett (.cons .id (lett (.cons (.hd .id) (.cons (.hd (.tl .id)) (.cons (.quote .nil)
    (.quote (listT (List.replicate n .nil)))))) R))
    (.ite (eqF (.hd (.tl .id)) (.tl (.tl (.hd .id)))) (.tl (.tl (.tl .id))) .fail),
    κ + 120 * Fintype.card Q + 300, fun T q q' => ?_⟩
  set x := Tree.cons (num T) (.cons (num q) (num q'))
  let s₀ : Transducer.State (Fintype.card Q) 0 n (List Bool) := ⟨q, Fin.elim0, fun _ => []⟩
  have hs₀ : s₀.enc ofBits = .cons (num q) (.cons .nil (listT (List.replicate n .nil))) := by
    simp only [Transducer.State.enc, s₀, List.ofFn_zero, List.map_nil, List.ofFn_const]; rfl
  have h1 : Gives θ (.cons (.hd .id) (.cons (.hd (.tl .id)) (.cons (.quote .nil)
      (.quote (listT (List.replicate n .nil)))))) x (.cons (num T) (s₀.enc ofBits)) 20 :=
    hs₀ ▸ ((Gives.id x).hd.cons ((Gives.id x).tl.hd.cons ((Gives.quote _ x).cons
      (Gives.quote _ x)))).mono (by omega)
  refine ((Does.letk_enc (Does.of_gives h1 (hR T s₀)) (f := fun s =>
    (if s.control = q' then [((1 : A), s.outputs)] else []).map (Prod.map id Outputs.enc))
    (d := 120 * Fintype.card Q + 100) fun b _ => ?_).of_eq
    (List.map_weightedBind _ _ _).symm).mono ?_
  · set y := Tree.cons x (b.2.enc ofBits)
    have e := eqF_gives (θ := θ) (u := num b.2.control) (v := num q') (Gives.id y).tl.hd
      (Gives.id y).hd.tl.tl
    rw [size_num] at e
    have hs := b.2.control.isLt
    by_cases h : b.2.control = q'
    · refine ((Does.ite_true e (by simp [h, bit, one]) (Gives.id y).tl.tl.tl).of_eq ?_).mono
        (by omega)
      simp only [h, ↓reduceIte, List.map_cons, List.map_nil]; rfl
    · have hne : num (b.2.control : ℕ) ≠ num q' := fun h' =>
        h (Fin.ext (by simpa using congrArg len h'))
      exact ((Does.ite_false (by simpa [hne, bit] using e) (Does.fail y)).of_eq
        (by simp [h])).mono (by omega)
  · nlinarith

private theorem exists_length_le_simSem (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) : ∃ κ, ∀ (T : ℕ) (q q' : Fin (Fintype.card Q)),
      ∀ r ∈ simSem θ mu cb T q q', ∀ j, (r.2 j).length ≤ κ * T ∧ ∀ a ∈ r.2 j, a.length ≤ c := by
  obtain ⟨κ, hκ⟩ := Transducer.exists_length_le_of_mem_run (θ := θ) (simTable θ mu cb)
  refine ⟨κ, fun T q q' r hr j => ?_⟩
  obtain ⟨s, hs, z, hz, rfl⟩ := List.mem_weightedBind_iff.1 hr
  have h2 := Transducer.mem_run_induction (θ := θ) (tab := simTable θ mu cb) (m := 0) (k := T)
    (Inv := fun _ s => ∀ j, ∀ a ∈ s.outputs j, a.length ≤ c) (s := ⟨q, Fin.elim0, fun _ => []⟩)
    (fun s m hm q hq j a ha => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hq
      obtain ⟨⟨z, q⟩, -, rfl⟩ := List.mem_map.1 ho
      rcases List.mem_append.1 ha with ha | ha
      · rcases z with _ | ⟨ch, x⟩
        · simp [letterPush] at ha
        · obtain ⟨-, rfl⟩ : channelSide ch = outputSide j ∧ a = letterCode cb x := by
            simpa [letterPush] using ha
          simp [letterCode]
      · exact hm j a ha) (fun j a ha => by simp at ha) s hs
  obtain ⟨-, rfl⟩ : s.2.control = q' ∧ z = (1, s.2.outputs) := by simpa using hz
  exact ⟨hκ T _ (fun _ => rfl) s hs j, h2 j⟩

/-- The cut items of a list of items. -/
private theorem listF_items_gives {n c : ℕ} {f g : Fin n → Fm} {x : Tree} (it : Fin n → CutItem)
    (hf : ∀ i, Gives θ (f i) x (listT ((it i).flags.map num)) c)
    (hg : ∀ i, Gives θ (g i) x (wordsEnc (it i).letters) c) :
    Gives θ (listF (List.ofFn fun i => .cons (f i) (g i))) x
      (listT ((List.ofFn it).map CutItem.enc)) (n * (2 * c + 2) + 1) := by
  rw [List.map_ofFn]
  exact listF_gives fun i => ((hf i).cons (hg i)).mono (by omega)

/-- A list of copies of a constant, one for every list of keys. -/
private theorem mapF_const_gives {k : Fm} {x v : Tree} {ck : ℕ} {kss : List (List (List Bool))}
    (hk : Gives θ k x (keysEnc kss) ck) :
    Gives θ (mapF (.quote v) (.quote .nil) k) x (listT (List.replicate kss.length v))
      (ck + 41 * kss.length + 21) := by
  have h := mapF_gives (θ := θ) (g := fun _ => v) (d := fun _ => 1) (Gives.quote .nil x) hk
    fun _ _ => Gives.quote _ _
  simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
    smul_eq_mul] at h
  exact h.mono (by omega)

/-- Cut and write: the argument is (items, (initial strings, (`num ub`, (lists of keys,
trie)))). -/
private theorem exists_formula_cutPut (sep : List Bool) : ∃ F, ∀ (c N m ub : ℕ)
    (items : List CutItem) (kss : List (List (List Bool))) (t : Tree), sep.length ≤ c → m ≤ N →
      (∀ it ∈ items, it.flags.length + it.letters.length ≤ N ∧ ∀ a ∈ it.letters, a.length ≤ c) →
      Does θ F (.cons (listT (items.map CutItem.enc)) (.cons (wordsEnc (List.replicate m [true]))
          (.cons (num ub) (.cons (keysEnc kss) t))))
        (cutPut A sep ub items m kss t) ((62 * c + 800) * (items.length * (N + 1) + 1) + 31 * N +
          600 * (putCost ub kss + 1) + 100) := by
  obtain ⟨CT, hCT⟩ := exists_formula_cutTapes (A := A) (θ := θ) sep
  obtain ⟨P, hP⟩ := exists_formula_putStrings (A := A) (θ := θ)
  refine ⟨lett (.cons .id (lett (.cons (.hd .id) (.hd (.tl .id))) CT))
    (lett (.cons (.hd (.tl (.tl (.hd .id)))) (.cons (.hd (.tl (.tl (.tl (.hd .id)))))
      (.cons (foldF .id (.quote .nil) (.tl .id)) (.tl (.tl (.tl (.tl (.hd .id)))))))) P),
    fun c N m ub items kss t hsep hm hc => ?_⟩
  set x := Tree.cons (listT (items.map CutItem.enc)) (.cons (wordsEnc (List.replicate m [true]))
    (.cons (num ub) (.cons (keysEnc kss) t)))
  refine (Does.letk_enc (Does.of_gives ((Gives.id x).hd.cons (Gives.id x).tl.hd)
    (hCT c N items _ hsep hc)) (d := 31 * N + 600 * (putCost ub kss + 1) + 60) fun b hb => ?_).mono
    (by omega)
  have hl := length_le_of_mem_cutTapes (N := N) (fun it hit => by have := (hc it hit).1; omega)
    (by simpa using hm) b hb
  set y := Tree.cons x (wordsEnc b.2)
  have r := rev_gives (θ := θ) (xs := b.2.map ofBits) (Gives.quote (listT []) y) (Gives.id y).tl
  rw [List.append_nil, ← List.map_reverse, List.length_map] at r
  exact (Does.of_gives ((Gives.id y).hd.tl.tl.hd.cons ((Gives.id y).hd.tl.tl.tl.hd.cons
    (r.cons (Gives.id y).hd.tl.tl.tl.tl))) (hP ub kss b.2.reverse t)).mono (by omega)

/-- The flags of a row of a list of rows. -/
private theorem getD_map_flags (l : List (List ℕ)) (k : ℕ) :
    (l.map fun fl => listT (fl.map num)).getD k .nil = listT ((l.getD k []).map num) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> rfl

private theorem length_getD_le (l : List (List ℕ)) (k : ℕ) :
    (l.getD k []).length ≤ (l.map List.length).sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => exact Nat.zero_le _
  | some a => exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

/-- The cost bound of `exists_formula_packSem`. -/
private theorem pack_cost {n K m N X PW PR : ℕ} (hX : N + 1 ≤ X) (hm : m ≤ X)
    (hP : PW + PR + 1 ≤ X) : 2 * (K * (n * (N + 1) + 1)) + 62 * N + 600 * (PW + PR + 2) +
      n * (2 * (41 * m + 2 * n + 40) + 2) + n * (2 * (2 * n + 6) + 2) + 82 * m + 400 ≤
      (2 * K * (n + 1) + 200 * (n + 1) * (n + 1) + 3000) * X := by
  have f1 : K * (n * (N + 1) + 1) ≤ K * (n + 1) * X := by
    rw [mul_assoc, add_mul, one_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left n hX) (by omega))
  have g1 : n * m ≤ n * X := Nat.mul_le_mul_left _ hm
  have g2 : n * n ≤ n * n * X := Nat.le_mul_of_pos_right _ (by omega)
  have g3 : n ≤ n * X := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

omit [DecidableEq S] in
/-- **Cutting and writing.** The argument is (output lists, (`num ub`, (trie, body))). -/
private theorem exists_formula_packSem (sep : List Bool) {c : ℕ} (hsep : sep.length ≤ c) :
    ∃ F κ, ∀ (ub O : ℕ) (B : Body) (o : Outputs S) (t : Tree), (∀ j, (o j).length ≤ O) →
      (∀ j, ∀ a ∈ o j, a.length ≤ c) →
      Does θ F (.cons (Outputs.enc o) (.cons (num ub) (.cons t B.enc))) (packSem A sep ub B o t)
        (κ * (O + B.cost ub)) := by
  obtain ⟨CP, hCP⟩ := exists_formula_cutPut (A := A) (θ := θ) sep
  refine ⟨lett (.cons .id (lett (.cons (listF (List.ofFn fun i : Fin (tapeCount S) =>
      .cons (nthF i.rev (.hd (.tl (.tl (.tl .id)))))
        (nthF (Fin.castAdd (tapeCount S) i.rev) (.hd .id))))
      (.cons (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl .id))))))
      (.cons (.hd (.tl .id)) (.cons (.hd (.tl (.tl (.tl (.tl .id))))) (.hd (.tl (.tl .id)))))))
      CP))
    (lett (.cons (listF (List.ofFn fun i : Fin (tapeCount S) =>
      .cons (mapF (.quote (num 2)) (.quote .nil) (.hd (.tl (.tl (.tl (.tl (.hd .id)))))))
        (nthF (Fin.natAdd (tapeCount S) i.rev) (.hd (.hd .id)))))
      (.cons (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl (.hd .id)))))))
      (.cons (.hd (.tl (.hd .id))) (.cons (.tl (.tl (.tl (.tl (.tl (.hd .id)))))) (.tl .id)))))
      CP), 2 * (62 * c + 800) * (tapeCount S + 1) + 200 * (tapeCount S + 1) * (tapeCount S + 1) +
      3000, fun ub O B o t hO hc => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = B.writeKeys.length := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = O + (B.flags.map List.length).sum + m := ⟨_, rfl⟩
  set x := Tree.cons (Outputs.enc o) (.cons (num ub) (.cons t B.enc))
  have gO : Gives θ (.hd .id) x (listT (List.ofFn fun j => wordsEnc (o j))) 2 := (Gives.id x).hd
  have gF : Gives θ (.hd (.tl (.tl (.tl .id)))) x
      (listT (B.flags.map fun fl => listT (fl.map num))) 5 := (Gives.id x).tl.tl.tl.hd
  have gW : Gives θ (.hd (.tl (.tl (.tl (.tl .id))))) x (keysEnc B.writeKeys) 6 :=
    (Gives.id x).tl.tl.tl.tl.hd
  have gOnes : Gives θ (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl
      .id)))))) x (wordsEnc (List.replicate m [true])) (6 + 41 * m + 21) := by
    simpa [wordsEnc, hm] using mapF_const_gives (θ := θ) (v := ofBits [true]) gW
  -- what is written
  have iR := listF_items_gives (θ := θ) (c := 2 * tapeCount S + 6) (x := x)
    (f := fun i : Fin (tapeCount S) => nthF i.rev (.hd (.tl (.tl (.tl .id)))))
    (g := fun i => nthF (Fin.castAdd (tapeCount S) i.rev) (.hd .id))
    (fun i => ⟨B.flags.getD i.rev [], o (Fin.castAdd (tapeCount S) i.rev)⟩)
    (fun i => (getD_map_flags B.flags i.rev ▸ nthF_gives (i.rev : ℕ) gF).mono
      (by have := i.rev.isLt; omega))
    (fun i => (nthF_gives_ofFn (Fin.castAdd (tapeCount S) i.rev) gO).mono (by omega))
  have hR := Does.of_gives (iR.cons (gOnes.cons ((Gives.id x).tl.hd.cons
    (gW.cons (Gives.id x).tl.tl.hd))))
    (hCP c N m ub (writeItems B.flags o) B.writeKeys t hsep (by omega) fun it hit => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hit
      exact ⟨(Nat.add_le_add (length_getD_le B.flags i.rev)
        (hO (Fin.castAdd (tapeCount S) i.rev))).trans (by omega), hc _⟩)
  rw [show (writeItems B.flags o).length = tapeCount S from List.length_ofFn] at hR
  -- what is read
  have hC : ∀ t1 : Tree, Does θ _ (.cons x t1)
      (cutPut A sep ub (readItems m o) m B.readKeys t1) _ := fun t1 => by
    set y := Tree.cons x t1
    have gW' : Gives θ (.hd (.tl (.tl (.tl (.tl (.hd .id)))))) y (keysEnc B.writeKeys) 7 :=
      (Gives.id y).hd.tl.tl.tl.tl.hd
    have gOnes' : Gives θ (mapF (.quote (ofBits [true])) (.quote .nil) (.hd (.tl (.tl (.tl (.tl
        (.hd .id))))))) y (wordsEnc (List.replicate m [true])) (7 + 41 * m + 21) := by
      simpa [wordsEnc, hm] using mapF_const_gives (θ := θ) (v := ofBits [true]) gW'
    have iC := listF_items_gives (θ := θ) (c := 41 * m + 2 * tapeCount S + 40) (x := y)
      (f := fun _ : Fin (tapeCount S) => mapF (.quote (num 2)) (.quote .nil) (.hd (.tl (.tl (.tl
        (.tl (.hd .id)))))))
      (g := fun i => nthF (Fin.natAdd (tapeCount S) i.rev) (.hd (.hd .id)))
      (fun i => ⟨List.replicate m 2, o (Fin.natAdd (tapeCount S) i.rev)⟩)
      (fun _ => by
        have := mapF_const_gives (θ := θ) (v := num 2) gW'
        simpa [hm] using this.mono (by omega : _ ≤ 41 * m + 2 * tapeCount S + 40))
      (fun i => (nthF_gives_ofFn (Fin.natAdd (tapeCount S) i.rev) (Gives.id y).hd.hd).mono
        (by omega))
    have h := hCP c N m ub (readItems m o) B.readKeys t1 hsep (by omega) fun it hit => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hit
      exact ⟨by
        have := hO (Fin.natAdd (tapeCount S) i.rev)
        simp only [List.length_replicate]; omega, hc _⟩
    rw [show (readItems m o).length = tapeCount S from List.length_ofFn] at h
    exact Does.of_gives (iC.cons (gOnes'.cons ((Gives.id y).hd.tl.hd.cons
      ((Gives.id y).hd.tl.tl.tl.tl.tl.cons (Gives.id y).tl)))) h
  have hX : N + 1 ≤ O + B.cost ub := by simp only [Body.cost]; omega
  have hP : putCost ub B.writeKeys + putCost ub B.readKeys + 1 ≤ O + B.cost ub := by
    simp only [Body.cost]; omega
  refine ((Does.letk hR fun q _ => hC q.2).of_eq (by rw [hm]; rfl)).mono
    (le_trans ?_ (pack_cost (m := m) hX (by simp only [Body.cost]; omega) hP))
  omega

/-! ### Blocks and input parts -/

/-- **One formula makes a block.** Its argument is ((`num T`, (`num q`, `num q'`)), (`num ub`,
(trie, body))); the block simulates `T` steps of the automaton from the state with number `q` to
the state with number `q'`, and writes the units of the letters. -/
theorem exists_formula_block (mu : Tape.Letter S Unit Γ → Matrix Q Q A)
    (cb : Option Γ → Fin c → Bool) : ∃ F κ, ∀ (T ub q q' : ℕ) (hq : q < Fintype.card Q)
      (hq' : q' < Fintype.card Q) (B : Body) (t : Tree),
      Does θ F (.cons (.cons (num T) (.cons (num q) (num q'))) (.cons (num ub) (.cons t B.enc)))
        ((simSem θ mu cb T ⟨q, hq⟩ ⟨q', hq'⟩).weightedBind fun o =>
          packSem A (separator cb) ub B o t) (κ * (T + B.cost ub)) := by
  obtain ⟨FS, κs, hFS⟩ := exists_formula_simSem (θ := θ) mu cb
  obtain ⟨κl, hκl⟩ := exists_length_le_simSem (θ := θ) mu cb
  obtain ⟨FP, κp, hFP⟩ := exists_formula_packSem (A := A) (θ := θ) (S := S) (separator cb)
    (c := c) (by simp [separator])
  refine ⟨lett (.cons .id (lett (.hd .id) FS)) (lett (.cons (.tl .id) (.tl (.hd .id))) FP),
    κs + κp * (κl + 1) + 20, fun T ub q q' hq hq' B t => ?_⟩
  have hB : 1 ≤ B.cost ub := by simp only [Body.cost]; omega
  refine (Does.letk_enc (Does.of_gives (Gives.id _).hd (hFS T ⟨q, hq⟩ ⟨q', hq'⟩))
    (d := κp * (κl * T + B.cost ub) + 10) fun b hb => (Does.of_gives ((Gives.id _).tl.cons
      (Gives.id _).hd.tl) (hFP ub (κl * T) B b.2 t (fun j => (hκl T _ _ b hb j).1)
      fun j => (hκl T _ _ b hb j).2)).mono (by omega)).mono ?_
  have f2 : κp * (κl * T + B.cost ub) ≤ κp * (κl + 1) * (T + B.cost ub) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

omit [Fintype Γ] in
/-- **One formula makes an input part.** Its argument is (codes of the letters, (`num ub`, (trie,
body))). -/
theorem exists_formula_input (cb : Option Γ → Fin c → Bool) : ∃ F κ, ∀ (ub : ℕ)
      (part : List (List Bool)) (B : Body) (t : Tree), (∀ a ∈ part, a.length ≤ c) →
      Does θ F (.cons (wordsEnc part) (.cons (num ub) (.cons t B.enc)))
        (packSem A (separator cb) ub B (inputOutputs (S := S) part) t)
        (κ * (part.length + B.cost ub)) := by
  obtain ⟨FP, κp, hFP⟩ := exists_formula_packSem (A := A) (θ := θ) (S := S) (separator cb)
    (c := c) (by simp [separator])
  set n := tapeCount S + tapeCount S
  refine ⟨lett (.cons (listF (List.ofFn fun j : Fin n =>
    if outputSide j = (none, false) then .hd .id else .quote .nil)) (.tl .id)) FP,
    κp + 6 * n + 10, fun ub part B t hc => ?_⟩
  set x := Tree.cons (wordsEnc part) (.cons (num ub) (.cons t B.enc))
  have hIO : Gives θ (listF (List.ofFn fun j : Fin n =>
      if outputSide j = (none, false) then .hd .id else .quote .nil)) x
      (Outputs.enc (inputOutputs (S := S) part)) (n * 3 + 1) := listF_gives fun j => by
    split_ifs with h <;> simp only [inputOutputs, h, ↓reduceIte]
    · exact (Gives.id x).hd
    · exact (Gives.quote .nil x).mono (by omega)
  have hB : 1 ≤ B.cost ub := by simp only [Body.cost]; omega
  refine (Does.of_gives (hIO.cons (Gives.id x).tl) (hFP ub part.length B _ t (fun j => by
    simp only [inputOutputs]; split_ifs <;> simp) fun j a ha => by
      simp only [inputOutputs] at ha
      split_ifs at ha
      exacts [hc a ha, absurd ha List.not_mem_nil])).mono ?_
  nlinarith

end Automaton

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## The script of a group -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset

section Lists

variable {F : Type*} [CommSemiring F] {A A' E K U0 U1 : ℕ} {G : Type*} [DecidableEq G]

/-- A cell: the copy of a unit at a party. -/
structure Cell (M : Moves F (K + K + A') E) (U0 U1 : ℕ) where
  /-- The party that holds the copy. -/
  party : Fin (K + K + A')
  /-- The unit. -/
  unit : UnitId (K + K) U0 M.Channel U1

/-- A cell as the pair of its party and its unit. -/
@[expose] def Cell.equivProd (M : Moves F (K + K + A') E) (U0 U1 : ℕ) :
    Cell M U0 U1 ≃ Fin (K + K + A') × UnitId (K + K) U0 M.Channel U1 where
  toFun c := (c.party, c.unit)
  invFun z := ⟨z.1, z.2⟩

instance (M : Moves F (K + K + A') E) (U0 U1 : ℕ) : DecidableEq (Cell M U0 U1) :=
  (Cell.equivProd M U0 U1).decidableEq

instance (M : Moves F (K + K + A') E) (U0 U1 : ℕ) : Fintype (Cell M U0 U1) :=
  Fintype.ofEquiv _ (Cell.equivProd M U0 U1).symm

/-- The base parties of the group `g`, in their order. -/
def baseParties (grp : Fin (K + K + A') → G) (g : G) : List (Fin (K + K)) :=
  (List.finRange (K + K)).filter fun p => grp (Fin.castAdd A' p) = g

theorem mem_baseParties {grp : Fin (K + K + A') → G} {g : G} {p : Fin (K + K)} :
    p ∈ baseParties grp g ↔ grp (Fin.castAdd A' p) = g := by
  simp [baseParties]

theorem nodup_baseParties (grp : Fin (K + K + A') → G) (g : G) : (baseParties grp g).Nodup :=
  (List.nodup_finRange _).filter _

/-- The base parties of the group `g` are the base parties in `g`, in their order. -/
theorem baseParties_eq_filter (grp : Fin (K + K + A') → G) (g : G) :
    baseParties grp g = (List.finRange (K + K)).filter fun p => grp (Fin.castAdd A' p) = g := by
  unfold baseParties
  rfl

/-- All roles of all moves, in the order of the moves. -/
@[expose] noncomputable def allRoles (M : Moves F A E) : List M.Role :=
  (List.finRange E).flatMap fun x => (univ : Finset (M.law x).Role).toList.map (Sigma.mk x)

theorem mem_allRoles (M : Moves F A E) (r : M.Role) : r ∈ allRoles M := by
  simpa [allRoles] using ⟨r.1, r.2, rfl⟩

/-- The roles of all moves are distinct, and listed in the order of the moves. -/
theorem pairwise_allRoles (M : Moves F A E) :
    (allRoles M).Pairwise fun r r' => r ≠ r' ∧ r.1 ≤ r'.1 := by
  refine List.pairwise_flatMap.2 ⟨fun x _ => List.pairwise_map.2 ((nodup_toList _).imp
    fun h => ⟨fun e => h (eq_of_heq (Sigma.mk.inj e).2), le_rfl⟩), ?_⟩
  refine (List.pairwise_lt_finRange E).imp fun hx r hr r' hr' => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨p', -, rfl⟩ := List.mem_map.1 hr'
  exact ⟨fun e => hx.ne (Sigma.mk.inj e).1, hx.le⟩

/-- The roles of the group `g`, in the order of the moves. -/
noncomputable def groupRoles (grp : Fin A → G) (g : G) (M : Moves F A E) : List M.Role :=
  (allRoles M).filter fun r => grp (M.roleParty r) = g

/-- The roles of the group `g` are the roles whose party is in `g`, in the order of
`allRoles`. -/
theorem groupRoles_eq_filter (grp : Fin A → G) (g : G) (M : Moves F A E) :
    groupRoles grp g M = (allRoles M).filter fun r => grp (M.roleParty r) = g := by
  unfold groupRoles
  rfl

theorem mem_groupRoles {grp : Fin A → G} {g : G} {M : Moves F A E} {r : M.Role} :
    r ∈ groupRoles grp g M ↔ grp (M.roleParty r) = g := by
  simp [groupRoles, mem_allRoles]

theorem pairwise_groupRoles (grp : Fin A → G) (g : G) (M : Moves F A E) :
    (groupRoles grp g M).Pairwise fun r r' => r ≠ r' ∧ r.1 ≤ r'.1 :=
  (pairwise_allRoles M).filter _

theorem nodup_groupRoles (grp : Fin A → G) (g : G) (M : Moves F A E) :
    (groupRoles grp g M).Nodup :=
  (pairwise_groupRoles grp g M).imp And.left

end Lists

/-- The indices below `m`, for `m ≤ U`, in increasing order: the numbers of the first `m` units of
a string. -/
@[expose] def indicesBelow {U : ℕ} (m : Fin (U + 1)) : List (Fin U) :=
  List.ofFn (Fin.castLE (Nat.lt_succ_iff.1 m.isLt))

section Indices

variable {U : ℕ} (m : Fin (U + 1))

@[simp] theorem length_indicesBelow : (indicesBelow m).length = m := List.length_ofFn

@[simp] theorem getElem_indicesBelow (i : ℕ) (h : i < (indicesBelow m).length) :
    ((indicesBelow m)[i] : ℕ) = i := by
  simp [indicesBelow]

@[simp] theorem mem_indicesBelow {k : Fin U} : k ∈ indicesBelow m ↔ (k : ℕ) < m := by
  simp only [indicesBelow, List.mem_ofFn, Fin.ext_iff, Fin.val_castLE]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun h => ⟨⟨k, h⟩, rfl⟩⟩

theorem nodup_indicesBelow : (indicesBelow m).Nodup :=
  List.nodup_ofFn.2 (Fin.castLE_injective _)

end Indices

/-- The flag of the partner `b` in a row with the data `d`: `0` for every partner if the party
writes nothing, and otherwise `1` for the first and the last partner, `2` for a partner strictly
between them, and `0` for the others. -/
@[expose] def rowFlag {A : ℕ} (d : RowData A) (b : Fin A) : ℕ :=
  if d.empty then 0 else if b = d.first ∨ b = d.last then 1 else
    if d.first ≤ b ∧ b ≤ d.last then 2 else 0

section Script

variable {F : Type} [CommRing F] {Γ S Q : Type} [Fintype Γ] [Fintype S] [DecidableEq S]
  {A' E K U0 U1 ub c : ℕ} {G : Type} [DecidableEq G] {M : Moves F (K + K + A') E}

/-- The body of the instruction of the base party `p`: for every tape, the flags of the partners
in its row, the last partner first; for every partner `b`, the keys of the copies at `p` of the
first `n p b` units of the string from `p` to `b`, and those of the first `n b p` units of the
string from `b` to `p`, where the units from `p` to itself are read at the keys `dkey`. -/
@[expose] noncomputable def baseBody (ρ : Option S → Fin (K + K) → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (p : Fin (K + K)) : Body where
  flags := (tapes S).map fun s => (List.ofFn fun b => rowFlag (ρ s p) b).reverse
  writeKeys := List.ofFn fun b => (indicesBelow (n p b)).map fun k =>
    key ⟨Fin.castAdd A' p, .init p b k⟩
  readKeys := List.ofFn fun b => (indicesBelow (n b p)).map fun k =>
    if b = p then dkey (p, k) else key ⟨Fin.castAdd A' p, .init b p k⟩

/-- The instructions of the base party `p`: the block from the state `q κ` to the state
`q (κ + 1)` (numbered by `qn`) for the block `κ`, or the input part `x κ` with the codes `cb` of
the letters, in reverse order, for the input party `κ`; then the comparisons of the two copies of
the units from `p` to itself. -/
@[expose] noncomputable def baseInstructions {Q : Type} (qn : Q → ℕ) (cb : Option Γ → Fin c → Bool)
    (q : Fin (K + 1) → Q) (x : Fin K → List Γ) (ρ : Option S → Fin (K + K) → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (p : Fin (K + K)) : List Instruction :=
  Fin.addCases (motive := fun _ => Instruction)
    (fun κ => .block (qn (q κ.castSucc)) (qn (q κ.succ)) (baseBody ρ n key dkey p))
    (fun κ => .input ((x κ).map (letterCode cb)).reverse (baseBody ρ n key dkey p)) p ::
  (indicesBelow (n p p)).map fun k => .agree (key ⟨Fin.castAdd A' p, .init p p k⟩) (dkey (p, k))

/-- The instruction of the role `r`, number `tg r` in a list of roles of laws: for every slot,
the keys of the units given, in reverse order, and for every channel the keys of its new units at
the party of the role. -/
@[expose] noncomputable def roleInstruction (P : Plan M U0 U1)
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (key : Cell M U0 U1 → List Bool) (tg : M.Role → ℕ) (r : M.Role) : Instruction :=
  .role (tg r) (P.count n o r.1)
    ((slotList (M.law r.1) r.2).map fun e =>
      ((P.ids n o ⟨r.1, e.val⟩).map fun u => key ⟨M.roleParty r, u⟩).reverse)
    ((channelList (M.law r.1) r.2).map fun ν =>
      (indicesBelow (o ⟨r.1, ν.val⟩).succ).map fun k => key ⟨M.roleParty r, .new ⟨r.1, ν.val⟩ k⟩)

/-- The instructions of the end, for every current unit in the end that the group `g` holds: the
copies at its two holders agree if both are in the group, and the copy at the holder in the group
has the bits of the unit `b` if only one is. -/
@[expose] noncomputable def endInstructions (P : Plan M U0 U1)
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) (key : Cell M U0 U1 → List Bool)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) : List Instruction :=
  ((UnitId.list (K + K) U0 M.Channel U1).filter (· ∈ P.cur n o E)).filterMap fun u =>
    if grp (UnitId.holder M.channelParty u false) = g then
      some (if grp (UnitId.holder M.channelParty u true) = g then
        .agree (key ⟨UnitId.holder M.channelParty u false, u⟩)
          (key ⟨UnitId.holder M.channelParty u true, u⟩)
      else .fixed (key ⟨UnitId.holder M.channelParty u false, u⟩) (b u).bits)
    else if grp (UnitId.holder M.channelParty u true) = g then
      some (.fixed (key ⟨UnitId.holder M.channelParty u true, u⟩) (b u).bits)
    else none

/-- **The script of a group**: the instructions of its base parties, of its roles and of the
end. -/
@[expose] noncomputable def groupScript {Q : Type} (qn : Q → ℕ) (cb : Option Γ → Fin c → Bool)
    (P : Plan M U0 U1) (q : Fin (K + 1) → Q) (x : Fin K → List Γ)
    (ρ : Option S → Fin (K + K) → RowData (K + K))
    (n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)) (o : M.Channel → Fin U1)
    (grp : Fin (K + K + A') → G) (g : G) (key : Cell M U0 U1 → List Bool)
    (dkey : Fin (K + K) × Fin U0 → List Bool) (tg : M.Role → ℕ)
    (b : UnitId (K + K) U0 M.Channel U1 → UnitContent ub) : List Instruction :=
  (baseParties grp g).flatMap (baseInstructions qn cb q x ρ n key dkey) ++
    (groupRoles grp g M).map (roleInstruction P n o key tg) ++ endInstructions P n o grp g key b

end Script

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end
