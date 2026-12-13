/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.RandomizedCost
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith

/-!
# View-indexed multiparty communication protocols

Many deterministic communication models — two-party protocols, multiparty number-in-hand (NIH)
protocols, multiparty number-on-forehead (NOF) protocols, and hypergraph/subset observation
models — share the exact same binary protocol-tree structure. Players indexed by `ι` jointly
compute on an ambient input `ω : Ω`; each player `i : ι` observes a *view* `view i ω : V i` and,
when speaking at an internal node, broadcasts a single bit computed solely from their view
(`ViewProtocol`).

This module develops the model-independent deterministic and public-coin protocol infrastructure
once, parameterized by an arbitrary observation map `view : ∀ i : ι, Ω → V i`:

* **Protocol trees and combinators:** execution (`ViewProtocol.run`), worst-case communication
  depth (`ViewProtocol.depth`), multi-bit player broadcasts (`ViewProtocol.sendBits`), multi-player
  single-bit rounds (`ViewProtocol.sendEach`), sequential composition (`ViewProtocol.bind`,
  `ViewProtocol.runAll`), and view reindexing (`ViewProtocol.reindex`).
* **Leaf cylinder-intersection decomposition:** left-to-right leaf numbering (`ViewProtocol.leaf`,
  `ViewProtocol.leafCount`, `ViewProtocol.leafCount_le_two_pow_depth`), leaf output labels
  (`ViewProtocol.leafOutput`), per-player consistent view sets (`ViewProtocol.leafSide`), the exact
  characterization `p.leaf view ω = ℓ ↔ ∀ i, view i ω ∈ p.leafSide ℓ i`
  (`ViewProtocol.leaf_eq_iff`), leaf output determination (`ViewProtocol.run_eq_leafOutput_leaf`,
  `ViewProtocol.run_eq_of_leaf_eq`), and the general star lemma (`ViewProtocol.leaf_eq_of_view_eq`).
* **Deterministic, distributional, and public-coin complexity:** solving relations and functions
  (`ViewProtocol.Solves`, `ViewProtocol.ecomplexity`, `ViewProtocol.ecomplexityFun`), the
  `Cslib.RandomizedCost` bridge (`ViewProtocol.randomizedCost`), public-coin protocols
  (`ViewProtocol.PublicCoin`), Yao averaging and minimax duality, majority error amplification,
  and two-distribution distinguishing advantage averaging (`ViewProtocol.detAdv`,
  `ViewProtocol.randAdv`, `ViewProtocol.exists_det_protocol_adv_ge`).

## Main definitions

* `Cslib.Communication.ViewProtocol`: deterministic view-indexed communication protocol trees.
* `Cslib.Communication.ViewProtocol.run`, `Cslib.Communication.ViewProtocol.depth`,
  `Cslib.Communication.ViewProtocol.leafCount`, `Cslib.Communication.ViewProtocol.leaf`,
  `Cslib.Communication.ViewProtocol.leafOutput`, `Cslib.Communication.ViewProtocol.leafSide`.
* `Cslib.Communication.ViewProtocol.sendBits`, `Cslib.Communication.ViewProtocol.sendEach`,
  `Cslib.Communication.ViewProtocol.IsSimultaneous`,
  `Cslib.Communication.ViewProtocol.bind`, `Cslib.Communication.ViewProtocol.runAll`,
  `Cslib.Communication.ViewProtocol.reindex`.
* `Cslib.Communication.ViewProtocol.Solves`, `Cslib.Communication.ViewProtocol.ecomplexity`,
  `Cslib.Communication.ViewProtocol.ecomplexityFun`,
  `Cslib.Communication.ViewProtocol.randomizedCost`,
  `Cslib.Communication.ViewProtocol.distributionalError`,
  `Cslib.Communication.ViewProtocol.distributionalComplexity`.
* `Cslib.Communication.ViewProtocol.PublicCoin`,
  `Cslib.Communication.ViewProtocol.PublicCoin.depth`,
  `Cslib.Communication.ViewProtocol.PublicCoin.errorProb`,
  `Cslib.Communication.ViewProtocol.PublicCoin.Solves`,
  `Cslib.Communication.ViewProtocol.PublicCoin.IsSimultaneous`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexity`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexityFun`,
  `Cslib.Communication.ViewProtocol.PublicCoin.amplify`.
* `Cslib.Communication.ViewProtocol.detAdv`, `Cslib.Communication.ViewProtocol.randAdv`.

## Main results

* `Cslib.Communication.ViewProtocol.leafCount_le_two_pow_depth`: at most `2 ^ depth` leaves.
* `Cslib.Communication.ViewProtocol.leaf_eq_iff`: leaf fibers are intersections of per-player view
  sets `leafSide`.
* `Cslib.Communication.ViewProtocol.leaf_eq_of_view_eq`: the general star lemma.
* `Cslib.Communication.ViewProtocol.depth_bind_le`,
  `Cslib.Communication.ViewProtocol.depth_runAll_le_sum`,
  `Cslib.Communication.ViewProtocol.depth_runAll_le`: depth bounds for sequential composition.
* `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexity_reindex_le`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexityFun_not`: view-map restriction
  monotonicity and Boolean negation invariance for public-coin complexity.
* `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexity_eq_iSup_distributionalComplexity`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexityFun_eq_iSup_distributionalComplexity`:
  Yao minimax characterization for arbitrary view-indexed communication models.
* `Cslib.Communication.ViewProtocol.PublicCoin.Solves.amplify`,
  `Cslib.Communication.ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul`: majority error
  amplification.
* `Cslib.Communication.ViewProtocol.exists_det_protocol_adv_ge`: Yao averaging for distinguishing
  advantage between two input distributions.

## References

* [A. K. Chandra, M. L. Furst and R. J. Lipton, *Multi-party protocols*][ChandraFurstLipton1983]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. Rao and A. Yehudayoff, *Communication Complexity and Applications*][RaoYehudayoff2020]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

namespace Cslib.Communication

open Finset Probability

universe u u' v v' w w' r r'

/-- A deterministic view-indexed multiparty communication protocol tree for players indexed by `ι`,
where player `i` observes values in `V i` and the protocol terminates with an output in `Z`. At each
internal node, player `i` broadcasts a single bit `send (view i ω)` depending only on their view. -/
inductive ViewProtocol {ι : Type u} (V : ι → Type v) (Z : Type w) : Type (max u v w) where
  /-- Leaf terminating with output `z`. -/
  | output (z : Z)
  /-- Player `i` broadcasts one bit computed from their view, branching to `ifFalse` or `ifTrue`. -/
  | speak (i : ι) (send : V i → Bool) (ifFalse ifTrue : ViewProtocol V Z)

namespace ViewProtocol

/-! ### Tree structure, execution, and leaves -/

section Core

variable {ι : Type u} {V : ι → Type v} {Z : Type w} {Z' : Type w'} {Ω : Type r}

/-- Execute a view-indexed protocol on input `ω : Ω` under observation map `view`. -/
@[expose] def run (view : ∀ i : ι, Ω → V i) : ViewProtocol V Z → Ω → Z
  | output z, _ => z
  | speak i send p₀ p₁, ω => cond (send (view i ω)) (p₁.run view ω) (p₀.run view ω)

/-- Worst-case communication cost: the depth of the protocol tree, counting even unreachable
branches. -/
@[expose] def depth : ViewProtocol V Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Number of leaves of the protocol tree. Exposed so `Fin p.leafCount` reduces structurally. -/
@[expose] def leafCount : ViewProtocol V Z → ℕ
  | output _ => 1
  | speak _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- The leaf reached by `p` on input `ω` under observation map `view`, numbered left-to-right. -/
@[expose] def leaf (view : ∀ i : ι, Ω → V i) : (p : ViewProtocol V Z) → Ω → Fin p.leafCount
  | output _, _ => ⟨0, Nat.one_pos⟩
  | speak i send p₀ p₁, ω =>
    cond (send (view i ω)) (Fin.natAdd p₀.leafCount (p₁.leaf view ω))
      (Fin.castAdd p₁.leafCount (p₀.leaf view ω))

/-- Output label attached to each leaf, numbered left-to-right. -/
@[expose] def leafOutput : (p : ViewProtocol V Z) → Fin p.leafCount → Z
  | output z => fun _ => z
  | speak _ _ p₀ p₁ => Fin.append p₀.leafOutput p₁.leafOutput

/-- Player `j`'s consistent view set along the path to leaf `ℓ`. -/
@[expose] def leafSide [DecidableEq ι] :
    (p : ViewProtocol V Z) → Fin p.leafCount → (j : ι) → Set (V j)
  | output _ => fun _ _ => Set.univ
  | speak r send p₀ p₁ =>
    Fin.append
      (fun ℓ j => (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩ p₀.leafSide ℓ j)
      (fun ℓ j => (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩ p₁.leafSide ℓ j)

@[simp] theorem run_output (view : ∀ i, Ω → V i) (z : Z) (ω : Ω) :
    (output z : ViewProtocol V Z).run view ω = z :=
  rfl

@[simp] theorem run_speak (view : ∀ i, Ω → V i) (i : ι) (send : V i → Bool)
    (p₀ p₁ : ViewProtocol V Z) (ω : Ω) :
    (speak i send p₀ p₁).run view ω = cond (send (view i ω)) (p₁.run view ω) (p₀.run view ω) :=
  rfl

@[simp] theorem depth_output (z : Z) : (output z : ViewProtocol V Z).depth = 0 :=
  rfl

@[simp] theorem depth_speak (i : ι) (send : V i → Bool) (p₀ p₁ : ViewProtocol V Z) :
    (speak i send p₀ p₁).depth = max p₀.depth p₁.depth + 1 :=
  rfl

@[simp] theorem leafCount_output (z : Z) : (output z : ViewProtocol V Z).leafCount = 1 :=
  rfl

@[simp] theorem leafCount_speak (i : ι) (send : V i → Bool) (p₀ p₁ : ViewProtocol V Z) :
    (speak i send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount :=
  rfl

@[simp] theorem leaf_output (view : ∀ i, Ω → V i) (z : Z) (ω : Ω) :
    (output z : ViewProtocol V Z).leaf view ω = ⟨0, Nat.one_pos⟩ :=
  rfl

@[simp] theorem leaf_speak (view : ∀ i, Ω → V i) (i : ι) (send : V i → Bool)
    (p₀ p₁ : ViewProtocol V Z) (ω : Ω) :
    (speak i send p₀ p₁).leaf view ω =
      cond (send (view i ω)) (Fin.natAdd p₀.leafCount (p₁.leaf view ω))
        (Fin.castAdd p₁.leafCount (p₀.leaf view ω)) :=
  rfl

@[simp] theorem leafOutput_output (z : Z) (ℓ : Fin (output z : ViewProtocol V Z).leafCount) :
    (output z : ViewProtocol V Z).leafOutput ℓ = z :=
  rfl

@[simp] theorem leafOutput_speak_castAdd (i : ι) (send : V i → Bool) (p₀ p₁ : ViewProtocol V Z)
    (ℓ : Fin p₀.leafCount) :
    (speak i send p₀ p₁).leafOutput (Fin.castAdd p₁.leafCount ℓ) = p₀.leafOutput ℓ :=
  Fin.append_left _ _ ℓ

@[simp] theorem leafOutput_speak_natAdd (i : ι) (send : V i → Bool) (p₀ p₁ : ViewProtocol V Z)
    (ℓ : Fin p₁.leafCount) :
    (speak i send p₀ p₁).leafOutput (Fin.natAdd p₀.leafCount ℓ) = p₁.leafOutput ℓ :=
  Fin.append_right _ _ ℓ

@[simp] theorem leafSide_output [DecidableEq ι] (z : Z)
    (ℓ : Fin (output z : ViewProtocol V Z).leafCount) (j : ι) :
    (output z : ViewProtocol V Z).leafSide ℓ j = Set.univ :=
  rfl

@[simp] theorem leafSide_speak_castAdd [DecidableEq ι] (r : ι) (send : V r → Bool)
    (p₀ p₁ : ViewProtocol V Z) (ℓ : Fin p₀.leafCount) (j : ι) :
    (speak r send p₀ p₁).leafSide (Fin.castAdd p₁.leafCount ℓ) j =
      (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩ p₀.leafSide ℓ j :=
  congrFun (Fin.append_left _ _ ℓ) j

@[simp] theorem leafSide_speak_natAdd [DecidableEq ι] (r : ι) (send : V r → Bool)
    (p₀ p₁ : ViewProtocol V Z) (ℓ : Fin p₁.leafCount) (j : ι) :
    (speak r send p₀ p₁).leafSide (Fin.natAdd p₀.leafCount ℓ) j =
      (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩ p₁.leafSide ℓ j :=
  congrFun (Fin.append_right _ _ ℓ) j

/-- Every protocol has at least one leaf. -/
theorem leafCount_pos (p : ViewProtocol V Z) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.one_pos
  | speak _ _ _ _ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- With no players nobody can speak, so every protocol is a single leaf. -/
theorem leafCount_eq_one_of_isEmpty [IsEmpty ι] (p : ViewProtocol V Z) : p.leafCount = 1 := by
  cases p with
  | output _ => rfl
  | speak i _ _ _ => exact (IsEmpty.false i).elim

/-- **At most `2 ^ depth` leaves.** -/
theorem leafCount_le_two_pow_depth (p : ViewProtocol V Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | speak _ _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- Two inputs reach the same leaf below a node iff the speaker sends the same bit on both and they
reach the same leaf of the branch taken. -/
private theorem leaf_speak_eq_iff (view : ∀ i, Ω → V i) {i : ι} {send : V i → Bool}
    {p₀ p₁ : ViewProtocol V Z} {ω₁ ω₂ : Ω} :
    (speak i send p₀ p₁).leaf view ω₁ = (speak i send p₀ p₁).leaf view ω₂ ↔
      (send (view i ω₁) = true ∧ send (view i ω₂) = true ∧ p₁.leaf view ω₁ = p₁.leaf view ω₂) ∨
        (send (view i ω₁) = false ∧ send (view i ω₂) = false ∧
          p₀.leaf view ω₁ = p₀.leaf view ω₂) := by
  simp only [leaf_speak]
  cases send (view i ω₁) <;> cases send (view i ω₂) <;> simp [Fin.ext_iff] <;> omega

/-- **Leaf cylinder-intersection decomposition**: an input `ω` reaches leaf `ℓ` if and only if
every player's view `view j ω` lies in `p.leafSide ℓ j`. -/
theorem leaf_eq_iff [DecidableEq ι] {view : ∀ i, Ω → V i} {p : ViewProtocol V Z} {ω : Ω}
    {ℓ : Fin p.leafCount} :
    p.leaf view ω = ℓ ↔ ∀ j, view j ω ∈ p.leafSide ℓ j := by
  induction p with
  | output _ =>
    simp only [leaf, leafSide, Set.mem_univ, implies_true, iff_true]
    exact Subsingleton.elim (α := Fin 1) _ _
  | speak r send p₀ p₁ ih₀ ih₁ =>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) ℓ
    · cases h : send (view r ω)
      · rw [leaf_speak, h, Bool.cond_false]
        refine ⟨fun heq j => ?_, fun hall =>
          congrArg (Fin.castAdd p₁.leafCount) (ih₀.mpr fun j => by
            have hj := hall j
            rw [leafSide_speak_castAdd] at hj
            exact hj.2)⟩
        rw [leafSide_speak_castAdd]
        refine ⟨?_, (ih₀.mp (Fin.castAdd_injective _ _ heq)) j⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial
      · rw [leaf_speak, h, Bool.cond_true]
        have hne : Fin.natAdd p₀.leafCount (p₁.leaf view ω) ≠ Fin.castAdd p₁.leafCount i :=
          fun heq => by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        refine ⟨fun heq => (hne heq).elim, fun hall => ?_⟩
        have hr := hall r
        rw [leafSide_speak_castAdd, dite_eq_left rfl] at hr
        exact absurd (hr.1.symm.trans h) (by decide)
    · cases h : send (view r ω)
      · rw [leaf_speak, h, Bool.cond_false]
        have hne : Fin.castAdd p₁.leafCount (p₀.leaf view ω) ≠ Fin.natAdd p₀.leafCount i :=
          fun heq => by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
        refine ⟨fun heq => (hne heq).elim, fun hall => ?_⟩
        have hr := hall r
        rw [leafSide_speak_natAdd, dite_eq_left rfl] at hr
        exact absurd (hr.1.symm.trans h) (by decide)
      · rw [leaf_speak, h, Bool.cond_true]
        refine ⟨fun heq j => ?_, fun hall =>
          congrArg (Fin.natAdd p₀.leafCount) (ih₁.mpr fun j => by
            have hj := hall j
            rw [leafSide_speak_natAdd] at hj
            exact hj.2)⟩
        rw [leafSide_speak_natAdd]
        refine ⟨?_, (ih₁.mp (Fin.natAdd_injective _ _ heq)) j⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial

/-- The output of `p` on `ω` is the label of the leaf `p.leaf view ω`. -/
theorem run_eq_leafOutput_leaf (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (ω : Ω) :
    p.run view ω = p.leafOutput (p.leaf view ω) := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    cases h : send (view i ω) <;> simp [h, ih₀, ih₁]

/-- **The output is a function of the leaf.** -/
theorem run_eq_of_leaf_eq {view : ∀ i, Ω → V i} (p : ViewProtocol V Z) {ω₁ ω₂ : Ω}
    (h : p.leaf view ω₁ = p.leaf view ω₂) : p.run view ω₁ = p.run view ω₂ := by
  rw [run_eq_leafOutput_leaf, run_eq_leafOutput_leaf, h]

/-- **The star lemma**: if for every player `i` some witness `y i` with the same view as `q`
(`view i (y i) = view i q`) reaches the same leaf as every other `y j`, then `q` reaches that leaf
too. -/
theorem leaf_eq_of_view_eq {view : ∀ i, Ω → V i} (p : ViewProtocol V Z) {q : Ω} {y : ι → Ω}
    (hview : ∀ i, view i (y i) = view i q)
    (hleaf : ∀ i j, p.leaf view (y i) = p.leaf view (y j)) (i : ι) :
    p.leaf view q = p.leaf view (y i) := by
  induction p generalizing i with
  | output _ => rfl
  | speak k send p₀ p₁ ih₀ ih₁ =>
    have hk (j : ι) : send (view k (y j)) = send (view k q) := by
      rcases (leaf_speak_eq_iff view).mp (hleaf j k) with ⟨hj, hk', _⟩ | ⟨hj, hk', _⟩ <;>
        rw [hj, ← hview k, hk']
    cases hq : send (view k q)
    · refine (leaf_speak_eq_iff view).mpr (.inr ⟨hq, (hk i).trans hq, ih₀ (fun j j' => ?_) i⟩)
      rcases (leaf_speak_eq_iff view).mp (hleaf j j') with ⟨hj, -, -⟩ | ⟨-, -, h⟩
      · exact absurd ((hk j).symm.trans hj) (by simp [hq])
      · exact h
    · refine (leaf_speak_eq_iff view).mpr (.inl ⟨hq, (hk i).trans hq, ih₁ (fun j j' => ?_) i⟩)
      rcases (leaf_speak_eq_iff view).mp (hleaf j j') with ⟨-, -, h⟩ | ⟨hj, -, -⟩
      · exact h
      · exact absurd ((hk j).symm.trans hj) (by simp [hq])

/-! ### Protocol combinators -/

/-- Player `i` broadcasts the `n` bits of `msg (view i ω)`, first bit first, after which the
protocol continues with `cont` of the bits sent. -/
@[expose] def sendBits (i : ι) :
    (n : ℕ) → (V i → BitString n) → (BitString n → ViewProtocol V Z) → ViewProtocol V Z
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont => speak i (fun v => msg v 0)
      (sendBits i n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons false m))
      (sendBits i n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons true m))

@[simp] theorem run_sendBits (view : ∀ i, Ω → V i) (i : ι) (n : ℕ) (msg : V i → BitString n)
    (cont : BitString n → ViewProtocol V Z) (ω : Ω) :
    (sendBits i n msg cont).run view ω = (cont (msg (view i ω))).run view ω := by
  induction n with
  | zero => rw [sendBits, Subsingleton.elim (msg (view i ω)) Fin.elim0]
  | succ n ih =>
    simp only [sendBits, run_speak, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg (view i ω))]
    cases msg (view i ω) 0 <;> rfl

/-- Writing `n` bits adds at most `n` to the depth. -/
theorem depth_sendBits_le {i : ι} {n d : ℕ} {msg : V i → BitString n}
    {cont : BitString n → ViewProtocol V Z} (h : ∀ m, (cont m).depth ≤ d) :
    (sendBits i n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [sendBits] using h _
  | succ n ih =>
    have h₀ := ih (cont := fun m => cont (Fin.cons false m))
      (msg := fun v => Fin.tail (msg v)) fun _ => h _
    have h₁ := ih (cont := fun m => cont (Fin.cons true m))
      (msg := fun v => Fin.tail (msg v)) fun _ => h _
    simp only [sendBits, depth_speak]; omega

/-- Players `who 0, …, who (m - 1)` broadcast one bit each in order, player `who t` sending
`bit t (view (who t) ω)`, after which the protocol continues with `cont` of the bits sent. -/
@[expose] def sendEach : (m : ℕ) → (who : Fin m → ι) → (bit : ∀ t, V (who t) → Bool) →
    (BitString m → ViewProtocol V Z) → ViewProtocol V Z
  | 0, _, _, cont => cont Fin.elim0
  | m + 1, who, bit, cont => speak (who 0) (bit 0)
      (sendEach m (fun t => who t.succ) (fun t => bit t.succ) fun b => cont (Fin.cons false b))
      (sendEach m (fun t => who t.succ) (fun t => bit t.succ) fun b => cont (Fin.cons true b))

@[simp] theorem run_sendEach (view : ∀ i, Ω → V i) (m : ℕ) (who : Fin m → ι)
    (bit : ∀ t, V (who t) → Bool) (cont : BitString m → ViewProtocol V Z) (ω : Ω) :
    (sendEach m who bit cont).run view ω = (cont fun t => bit t (view (who t) ω)).run view ω := by
  induction m with
  | zero => rw [sendEach, Subsingleton.elim (fun t => bit t (view (who t) ω)) Fin.elim0]
  | succ m ih =>
    simp only [sendEach, run_speak, ih]
    conv_rhs => rw [← Fin.cons_self_tail (fun t => bit t (view (who t) ω))]
    cases bit 0 (view (who 0) ω) <;> rfl

/-- `m` players writing a bit each add at most `m` to the depth. -/
theorem depth_sendEach_le {m d : ℕ} {who : Fin m → ι} {bit : ∀ t, V (who t) → Bool}
    {cont : BitString m → ViewProtocol V Z} (h : ∀ b, (cont b).depth ≤ d) :
    (sendEach m who bit cont).depth ≤ m + d := by
  induction m generalizing d with
  | zero => simpa [sendEach] using h _
  | succ m ih =>
    have h₀ := ih (who := fun t => who t.succ) (bit := fun t => bit t.succ)
      (cont := fun b => cont (Fin.cons false b)) fun _ => h _
    have h₁ := ih (who := fun t => who t.succ) (bit := fun t => bit t.succ)
      (cont := fun b => cont (Fin.cons true b)) fun _ => h _
    simp only [sendEach, depth_speak]; omega

/-- A deterministic protocol is **simultaneous** if it factors through `ViewProtocol.sendEach`
ending directly in outputs: a fixed sequence of `m` broadcasts `(who t, bit t)` where every
branch at depth `t` executes the same speaker and view-function regardless of prior transcript
bits, followed by a single output determined by the transcript `BitString m`. -/
@[expose] def IsSimultaneous (p : ViewProtocol V Z) : Prop :=
  ∃ (m : ℕ) (who : Fin m → ι) (bit : ∀ t : Fin m, V (who t) → Bool) (out : BitString m → Z),
    p = sendEach m who bit fun b => output (out b)

/-- Any leaf `output z` is simultaneous (with `0` broadcasts). -/
theorem isSimultaneous_output (z : Z) : (output z : ViewProtocol V Z).IsSimultaneous :=
  ⟨0, Fin.elim0, fun t => t.elim0, fun _ => z, rfl⟩

/-- Every non-adaptive broadcast round `sendEach` terminating directly in `output` is
simultaneous. -/
theorem isSimultaneous_sendEach_output (m : ℕ) (who : Fin m → ι)
    (bit : ∀ t : Fin m, V (who t) → Bool) (out : BitString m → Z) :
    (sendEach m who bit fun b => output (out b)).IsSimultaneous :=
  ⟨m, who, bit, out, rfl⟩

/-- Sequential composition: run `p`, then continue with `q z` chosen by the output `z` of `p`. -/
@[expose] def bind : ViewProtocol V Z → (Z → ViewProtocol V Z') → ViewProtocol V Z'
  | output z, q => q z
  | speak i send p₀ p₁, q => speak i send (p₀.bind q) (p₁.bind q)

@[simp] theorem run_bind (view : ∀ i, Ω → V i) (p : ViewProtocol V Z)
    (q : Z → ViewProtocol V Z') (ω : Ω) :
    (p.bind q).run view ω = (q (p.run view ω)).run view ω := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ => cases h : send (view i ω) <;> simp [bind, h, ih₀, ih₁]

/-- Sequencing writes at most the bits of the first protocol and then those of the second. -/
theorem depth_bind_le {p : ViewProtocol V Z} {q : Z → ViewProtocol V Z'} {d : ℕ}
    (hq : ∀ z, (q z).depth ≤ d) : (p.bind q).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [bind] using hq z
  | speak _ _ _ _ ih₀ ih₁ => simp only [bind, depth_speak]; omega

/-- Run `ps 0, …, ps (k - 1)` sequentially and output `g` of their outputs. -/
@[expose] def runAll :
    {k : ℕ} → (Fin k → ViewProtocol V Z) → ((Fin k → Z) → Z') → ViewProtocol V Z'
  | 0, _, g => output (g Fin.elim0)
  | _ + 1, ps, g => (ps 0).bind fun z => runAll (Fin.tail ps) fun v => g (Fin.cons z v)

@[simp] theorem run_runAll (view : ∀ i, Ω → V i) {k : ℕ} (ps : Fin k → ViewProtocol V Z)
    (g : (Fin k → Z) → Z') (ω : Ω) :
    (runAll ps g).run view ω = g fun t => (ps t).run view ω := by
  induction k generalizing Z' with
  | zero => exact congrArg g (funext fun t => t.elim0)
  | succ _ ih =>
    rw [runAll, run_bind, ih]
    exact congrArg g (funext fun t => by induction t using Fin.cases <;> rfl)

/-- The depth of `runAll ps g` is at most the sum of the component depths. -/
theorem depth_runAll_le_sum {k : ℕ} (ps : Fin k → ViewProtocol V Z) (g : (Fin k → Z) → Z') :
    (runAll ps g).depth ≤ ∑ t, (ps t).depth := by
  induction k generalizing Z' with
  | zero => simp [runAll]
  | succ _ ih =>
    rw [runAll, Fin.sum_univ_succ]
    exact depth_bind_le fun _ => ih (Fin.tail ps) _

/-- Running `k` protocols of depth at most `d` sequentially writes at most `k * d` bits. -/
theorem depth_runAll_le {k : ℕ} {ps : Fin k → ViewProtocol V Z} {g : (Fin k → Z) → Z'} {d : ℕ}
    (hps : ∀ t, (ps t).depth ≤ d) : (runAll ps g).depth ≤ k * d :=
  (depth_runAll_le_sum ps g).trans <|
    calc ∑ t, (ps t).depth ≤ ∑ _ : Fin k, d := Finset.sum_le_sum fun t _ => hps t
      _ = k * d := by simp

/-- Transport a protocol across a map of player indices `e : ι → ι'` and view maps
`g : ∀ i, V' (e i) → V i`. -/
@[expose] def reindex {ι' : Type u'} {V' : ι' → Type v'} (e : ι → ι')
    (g : ∀ i, V' (e i) → V i) : ViewProtocol V Z → ViewProtocol V' Z
  | output z => output z
  | speak i send p₀ p₁ =>
    speak (e i) (fun v => send (g i v)) (p₀.reindex e g) (p₁.reindex e g)

@[simp] theorem depth_reindex {ι' : Type u'} {V' : ι' → Type v'} (e : ι → ι')
    (g : ∀ i, V' (e i) → V i) (p : ViewProtocol V Z) :
    (p.reindex e g).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak _ _ _ _ ih₀ ih₁ => simp [reindex, ih₀, ih₁]

/-- Executing a reindexed protocol agrees with the original protocol whenever the view maps
commute with `h : Ω' → Ω`. -/
theorem run_reindex {ι' : Type u'} {V' : ι' → Type v'} {Ω' : Type r'}
    (view : ∀ i, Ω → V i) (view' : ∀ i', Ω' → V' i')
    (e : ι → ι') (g : ∀ i, V' (e i) → V i) (h : Ω' → Ω)
    (hcomm : ∀ i ω', g i (view' (e i) ω') = view i (h ω'))
    (p : ViewProtocol V Z) (ω' : Ω') :
    (p.reindex e g).run view' ω' = p.run view (h ω') := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ => simp [reindex, hcomm, ih₀, ih₁]

end Core

/-! ### Solving relations, `RandomizedCost` bridge, and public-coin protocols -/

section Complexity

variable {ι : Type u} {V : ι → Type v} {Z : Type w} {Ω : Type r}

/-- Deterministic view-indexed protocols as a `Cslib.RandomizedCost` model with evaluation
`ViewProtocol.run view` and worst-case cost `ViewProtocol.depth`. -/
@[expose] def randomizedCost (view : ∀ i : ι, Ω → V i) (Z : Type w) :
    RandomizedCost (ViewProtocol V Z) Ω Z where
  eval := ViewProtocol.run view
  cost := ViewProtocol.depth

/-- A deterministic protocol solves relation `R` on promise set `A` under observation map `view`. -/
@[expose] def Solves (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (R : Ω → Z → Prop)
    (A : Set Ω) : Prop :=
  ∀ ω ∈ A, R ω (p.run view ω)

variable {view : ∀ i, Ω → V i} {p : ViewProtocol V Z} {R : Ω → Z → Prop} {A A' : Set Ω}

theorem Solves.mono (h : p.Solves view R A) (hA : A' ⊆ A) : p.Solves view R A' :=
  fun ω hω => h ω (hA hω)

/-- Deterministic communication complexity of relation `R` on promise set `A` under `view`. -/
noncomputable def ecomplexity (view : ∀ i, Ω → V i) (R : Ω → Z → Prop)
    (A : Set Ω) : ℕ∞ :=
  (randomizedCost view Z).detComplexity R A

theorem ecomplexity_le_depth (hp : p.Solves view R A) : ecomplexity view R A ≤ p.depth :=
  ENat.iInf_subtype_natCast_le hp

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity view R A ≤ k ↔ ∃ p : ViewProtocol V Z, p.Solves view R A ∧ p.depth ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity view R A ↔ ∀ p : ViewProtocol V Z, p.Solves view R A → k ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity view R A' ≤ ecomplexity view R A :=
  ENat.iInf_subtype_natCast_mono fun _ hp ω hω => hp ω (hA hω)

/-- Deterministic communication complexity of computing `f : Ω → Z` on all inputs under `view`. -/
noncomputable abbrev ecomplexityFun (view : ∀ i, Ω → V i) (f : Ω → Z) : ℕ∞ :=
  ecomplexity view (fun ω z => f ω = z) Set.univ

variable {f : Ω → Z}

private theorem solves_univ_iff : p.Solves view (fun ω z => f ω = z) Set.univ ↔ p.run view = f :=
  ⟨fun h => funext fun ω => (h ω trivial).symm, fun h ω _ => by rw [h]⟩

theorem ecomplexityFun_le_depth (hp : p.run view = f) : ecomplexityFun view f ≤ p.depth :=
  ENat.iInf_subtype_natCast_le_of_iff (fun _ => solves_univ_iff) hp

theorem ecomplexityFun_le_iff {k : ℕ} :
    ecomplexityFun view f ≤ k ↔ ∃ p : ViewProtocol V Z, p.run view = f ∧ p.depth ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff_of_iff fun _ => solves_univ_iff

theorem le_ecomplexityFun_iff {k : ℕ∞} :
    k ≤ ecomplexityFun view f ↔ ∀ p : ViewProtocol V Z, p.run view = f → k ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff_of_iff fun _ => solves_univ_iff

/-- Probability that deterministic protocol `p` errs against `R` on an input drawn from `ν`. -/
noncomputable def distributionalError (view : ∀ i, Ω → V i) (p : ViewProtocol V Z)
    (ν : PMF Ω) (R : Ω → Z → Prop) : ℝ :=
  (randomizedCost view Z).distributionalError p ν R

theorem distributionalError_eq (view : ∀ i, Ω → V i) (p : ViewProtocol V Z)
    (ν : PMF Ω) (R : Ω → Z → Prop) :
    p.distributionalError view ν R =
      PMF.errorProb (fun ω (p : ViewProtocol V Z) => R ω (p.run view ω)) ν p := by
  rfl

/-- Distributional communication complexity of `R` under `ν` with error budget `ε`. -/
noncomputable def distributionalComplexity (view : ∀ i, Ω → V i) (ε : ℝ)
    (R : Ω → Z → Prop) (ν : PMF Ω) : ℕ∞ :=
  (randomizedCost view Z).distributionalComplexity ε R ν

variable {ε ε' : ℝ} {ν : PMF Ω}

theorem distributionalComplexity_le_depth (hp : p.distributionalError view ν R ≤ ε) :
    distributionalComplexity view ε R ν ≤ p.depth :=
  RandomizedCost.distributionalComplexity_le_cost hp

theorem le_distributionalComplexity_iff {k : ℕ∞} :
    k ≤ distributionalComplexity view ε R ν ↔
      ∀ p : ViewProtocol V Z, p.distributionalError view ν R ≤ ε → k ≤ p.depth :=
  RandomizedCost.le_distributionalComplexity_iff

theorem distributionalComplexity_le_iff {k : ℕ} :
    distributionalComplexity view ε R ν ≤ k ↔
      ∃ p : ViewProtocol V Z, p.distributionalError view ν R ≤ ε ∧ p.depth ≤ k :=
  RandomizedCost.distributionalComplexity_le_iff

theorem distributionalComplexity_anti (hε : ε ≤ ε') :
    distributionalComplexity view ε' R ν ≤ distributionalComplexity view ε R ν :=
  RandomizedCost.distributionalComplexity_anti hε

/-- A public-coin view-indexed protocol: a probability distribution over deterministic protocol
trees. -/
abbrev PublicCoin {ι : Type u} (V : ι → Type v) (Z : Type w) : Type (max u v w) :=
  PMF (ViewProtocol V Z)

namespace PublicCoin

/-- Worst-case communication depth across the support of a public-coin protocol. -/
noncomputable def depth (μ : PublicCoin V Z) : ℕ∞ :=
  PMF.maxCost ViewProtocol.depth μ

/-- Per-input error probability of a public-coin protocol against `R` under `view`. -/
noncomputable def errorProb (view : ∀ i, Ω → V i) (μ : PublicCoin V Z)
    (R : Ω → Z → Prop) (ω : Ω) : ℝ :=
  (randomizedCost view Z).errorProb μ R ω

/-- A public-coin protocol solves `R` on `A` with error at most `ε` under `view`. -/
def Solves (view : ∀ i, Ω → V i) (μ : PublicCoin V Z) (ε : ℝ) (R : Ω → Z → Prop)
    (A : Set Ω) : Prop :=
  (randomizedCost view Z).Solves μ ε R A

/-- A public-coin protocol is **simultaneous** if every deterministic protocol in its support is
simultaneous (`ViewProtocol.IsSimultaneous`). -/
@[expose] def IsSimultaneous (μ : PublicCoin V Z) : Prop :=
  ∀ p ∈ μ.support, ViewProtocol.IsSimultaneous p

/-- Public-coin communication complexity of `R` on `A` with error `ε` under `view`. -/
noncomputable def ecomplexity (view : ∀ i, Ω → V i) (ε : ℝ) (R : Ω → Z → Prop)
    (A : Set Ω) : ℕ∞ :=
  (randomizedCost view Z).ecomplexity ε R A

/-- Public-coin communication complexity of computing `f : Ω → Z` with error `ε` under `view`. -/
noncomputable abbrev ecomplexityFun (view : ∀ i, Ω → V i) (ε : ℝ) (f : Ω → Z) : ℕ∞ :=
  ecomplexity view ε (fun ω z => f ω = z) Set.univ

variable {μ : PublicCoin V Z} {ω : Ω}

theorem depth_le_iff {c : ℕ∞} : μ.depth ≤ c ↔ ∀ p ∈ μ.support, (p.depth : ℕ∞) ≤ c :=
  PMF.maxCost_le_iff

theorem depth_le_depth (hp : p ∈ μ.support) : (p.depth : ℕ∞) ≤ μ.depth :=
  PMF.le_maxCost hp

@[simp] theorem depth_pure (p : ViewProtocol V Z) : depth (PMF.pure p) = p.depth :=
  PMF.maxCost_pure ViewProtocol.depth p

theorem errorProb_eq (view : ∀ i, Ω → V i) (μ : PublicCoin V Z) (R : Ω → Z → Prop) (ω : Ω) :
    μ.errorProb view R ω =
      PMF.errorProb (fun (p : ViewProtocol V Z) ω => R ω (p.run view ω)) μ ω := by
  rfl

theorem errorProb_nonneg : 0 ≤ μ.errorProb view R ω :=
  RandomizedCost.errorProb_nonneg (C := randomizedCost view Z)

theorem errorProb_le_one : μ.errorProb view R ω ≤ 1 :=
  RandomizedCost.errorProb_le_one (C := randomizedCost view Z)

open Classical in
theorem errorProb_pure (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (R : Ω → Z → Prop) (ω : Ω) :
    errorProb view (PMF.pure p) R ω = if R ω (p.run view ω) then 0 else 1 :=
  (randomizedCost view Z).errorProb_pure p R ω

theorem solves_iff : μ.Solves view ε R A ↔ ∀ ω ∈ A, μ.errorProb view R ω ≤ ε := by
  rfl

theorem Solves.mono (h : μ.Solves view ε R A) (hε : ε ≤ ε') (hA : A' ⊆ A) :
    μ.Solves view ε' R A' :=
  RandomizedCost.Solves.mono (C := randomizedCost view Z) h hε hA

theorem solves_pure (hp : p.Solves view R A) (hε : 0 ≤ ε) :
    Solves view (PMF.pure p) ε R A :=
  RandomizedCost.solves_pure (C := randomizedCost view Z) hp hε

/-- **Yao averaging**: if `μ` solves `R` on `A` with error `ε`, then for every distribution `ν`
supported on `A` some deterministic protocol in `μ.support` errs with probability at most `ε` under
`ν`. -/
theorem Solves.exists_distributionalError_le (h : μ.Solves view ε R A) (ν : PMF Ω)
    (hν : ∀ ω ∈ ν.support, ω ∈ A) :
    ∃ p ∈ μ.support, p.distributionalError view ν R ≤ ε :=
  RandomizedCost.Solves.exists_distributionalError_le (C := randomizedCost view Z) h ν hν

theorem ecomplexity_le_depth (h : μ.Solves view ε R A) : ecomplexity view ε R A ≤ μ.depth :=
  RandomizedCost.ecomplexity_le_maxCost h

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity view ε R A ↔ ∀ μ : PublicCoin V Z, μ.Solves view ε R A → k ≤ μ.depth :=
  RandomizedCost.le_ecomplexity_iff

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity view ε R A ≤ k ↔ ∃ μ : PublicCoin V Z, μ.Solves view ε R A ∧ μ.depth ≤ k :=
  RandomizedCost.ecomplexity_le_iff

theorem ecomplexity_anti (hε : ε ≤ ε') :
    ecomplexity view ε' R A ≤ ecomplexity view ε R A :=
  RandomizedCost.ecomplexity_anti hε

theorem ecomplexity_mono (hA : A' ⊆ A) :
    ecomplexity view ε R A' ≤ ecomplexity view ε R A :=
  RandomizedCost.ecomplexity_mono hA

theorem ecomplexity_le_protocol (hε : 0 ≤ ε) :
    ecomplexity view ε R A ≤ ViewProtocol.ecomplexity view R A :=
  RandomizedCost.ecomplexity_le_detComplexity hε

/-- Pulling a relation back along a commuting view-system map `(e, g, h)` does not increase
public-coin communication complexity. -/
theorem ecomplexity_reindex_le {ι' : Type u'} {V' : ι' → Type v'} {Ω' : Type r'}
    {view' : ∀ i', Ω' → V' i'} (e : ι → ι') (g : ∀ i, V' (e i) → V i) (h : Ω' → Ω)
    (hcomm : ∀ i ω', g i (view' (e i) ω') = view i (h ω'))
    {A' : Set Ω'} (hA : Set.MapsTo h A' A) :
    ecomplexity view' ε (fun ω' z => R (h ω') z) A' ≤ ecomplexity view ε R A :=
  RandomizedCost.ecomplexity_comap_le (C := randomizedCost view' Z) (C' := randomizedCost view Z)
    (ViewProtocol.reindex e g) h (fun p ω' => run_reindex view view' e g h hcomm p ω')
    (fun p => (depth_reindex e g p).le) hA

/-- Negating a Boolean function leaves its public-coin communication complexity unchanged. -/
theorem ecomplexityFun_not (view : ∀ i, Ω → V i) (ε : ℝ) (f : Ω → Bool) :
    ecomplexityFun view ε (fun ω => !(f ω)) = ecomplexityFun view ε f := by
  have hle (g : Ω → Bool) :
      ecomplexityFun view ε (fun ω => !(g ω)) ≤ ecomplexityFun view ε g := by
    rw [ecomplexityFun, ecomplexityFun, le_ecomplexity_iff]
    intro μ hμ
    let F : ViewProtocol V Bool → ViewProtocol V Bool := fun p => p.bind fun b => .output (!b)
    let μ' : PublicCoin V Bool := μ.map F
    have hsol : PublicCoin.Solves view μ' ε (fun ω b => (!g ω) = b) Set.univ :=
      solves_iff.mpr fun ω _ => by
        rw [errorProb_eq, PMF.errorProb_map]
        have hAcc :
            (fun (p : ViewProtocol V Bool) ω => (!g ω) = (F p).run view ω) =
              fun p ω => g ω = p.run view ω := by
          funext p ω
          simp [F]
        rw [hAcc]
        exact solves_iff.mp hμ ω trivial
    have hd : PublicCoin.depth μ' ≤ μ.depth := by
      rw [depth_le_iff]
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp'
      have hdp : (F p).depth ≤ p.depth := by
        simpa [F] using depth_bind_le (p := p) (q := fun b => .output (!b)) (d := 0) fun _ => le_rfl
      exact (Nat.cast_le.mpr hdp).trans (depth_le_depth hp)
    exact (ecomplexity_le_depth hsol).trans hd
  exact le_antisymm (hle f) (by simpa only [Bool.not_not] using hle (fun ω => !(f ω)))

theorem distributionalComplexity_le_ecomplexity (hν : ∀ ω ∈ ν.support, ω ∈ A) :
    ViewProtocol.distributionalComplexity view ε R ν ≤ ecomplexity view ε R A :=
  RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- Minimax converse on a finite promise set `A` with nonempty output type `Z`. -/
theorem ecomplexity_le_of_forall_distributionalComplexity_le [Finite A] [Nonempty Z] {c : ℕ}
    (h : ∀ ν : PMF Ω, (∀ ω ∈ ν.support, ω ∈ A) →
      ViewProtocol.distributionalComplexity view ε R ν ≤ c) :
    ecomplexity view ε R A ≤ c :=
  RandomizedCost.ecomplexity_le_of_forall_distributionalComplexity_le
    ⟨.output (Classical.arbitrary Z), Nat.zero_le c⟩ h

/-- **Yao's minimax principle** for view-indexed communication protocols on a finite promise set
`A` with nonempty output type `Z`. -/
theorem ecomplexity_eq_iSup_distributionalComplexity [Finite A] [Nonempty Z] :
    ecomplexity view ε R A =
      ⨆ (ν : PMF Ω) (_ : ∀ ω ∈ ν.support, ω ∈ A),
        ViewProtocol.distributionalComplexity view ε R ν :=
  RandomizedCost.ecomplexity_eq_iSup_distributionalComplexity
    ⟨.output (Classical.arbitrary Z), rfl⟩

/-- **Yao's minimax principle** for computing a total function on a finite input space `Ω`. -/
theorem ecomplexityFun_eq_iSup_distributionalComplexity [Finite Ω] [Nonempty Z] (f : Ω → Z) :
    ecomplexityFun view ε f =
      ⨆ ν : PMF Ω, ViewProtocol.distributionalComplexity view ε (fun ω z => f ω = z) ν :=
  RandomizedCost.ecomplexityFun_eq_iSup_distributionalComplexity
    ⟨.output (Classical.arbitrary Z), rfl⟩ f

/-! ### Majority error amplification -/

/-- Strict majority of `2 r` independent runs of a Boolean public-coin protocol `μ`. -/
noncomputable def amplify (μ : PublicCoin V Bool) (r : ℕ) : PublicCoin V Bool :=
  (PMF.iid μ (2 * r)).map fun ps => ViewProtocol.runAll ps (BitString.strictMajorityOn Finset.univ)

theorem depth_amplify_le {μ : PublicCoin V Bool} {c : ℕ} (hμ : μ.depth ≤ c) (r : ℕ) :
    (μ.amplify r).depth ≤ 2 * r * c :=
  (randomizedCost (Ω := PEmpty.{1}) (fun _ => PEmpty.elim) Bool).maxCost_amplify_le
    (runAll := @ViewProtocol.runAll ι V Bool Bool) ViewProtocol.depth_runAll_le hμ r

theorem Solves.amplify {μ : PublicCoin V Bool} {f : Ω → Bool}
    (hμ : μ.Solves view ε (fun ω b => f ω = b) A) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (μ.amplify r).Solves view ((4 * ε * (1 - ε)) ^ r) (fun ω b => f ω = b) A :=
  RandomizedCost.Solves.amplify (C := randomizedCost view Bool)
    (fun ps g ω => ViewProtocol.run_runAll view ps g ω) hμ hε r

theorem ecomplexity_le_two_mul_mul {f : Ω → Bool} (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity view ((4 * ε * (1 - ε)) ^ r) (fun ω b => f ω = b) A ≤
      2 * r * ecomplexity view ε (fun ω b => f ω = b) A :=
  RandomizedCost.ecomplexity_le_two_mul_mul (C := randomizedCost view Bool)
    (fun ps g ω => ViewProtocol.run_runAll view ps g ω)
    ViewProtocol.depth_runAll_le ⟨.output true, rfl⟩ hε r

end PublicCoin

/-! ### Distinguishing advantage between two input distributions -/

/-- Distributional distinguishing advantage of a deterministic protocol between `D₁` and `D₀`. -/
noncomputable def detAdv (view : ∀ i, Ω → V i) (D₁ D₀ : PMF Ω)
    (p : ViewProtocol V Bool) : ℝ :=
  |(D₁.toOuterMeasure {ω | p.run view ω = true}).toReal -
    (D₀.toOuterMeasure {ω | p.run view ω = true}).toReal|

theorem detAdv_eq (view : ∀ i, Ω → V i) (D₁ D₀ : PMF Ω) (p : ViewProtocol V Bool) :
    detAdv view D₁ D₀ p =
      |(D₁.toOuterMeasure {ω | p.run view ω = true}).toReal -
        (D₀.toOuterMeasure {ω | p.run view ω = true}).toReal| := by
  rfl

/-- Distributional distinguishing advantage of a public-coin protocol between `D₁` and `D₀`. -/
noncomputable def randAdv (view : ∀ i, Ω → V i) (D₁ D₀ : PMF Ω)
    (μ : PublicCoin V Bool) : ℝ :=
  |((μ.bind fun p => D₁.map (p.run view)).toOuterMeasure {true}).toReal -
    ((μ.bind fun p => D₀.map (p.run view)).toOuterMeasure {true}).toReal|

/-- **Yao averaging for distinguishing advantage**: every public-coin protocol of support depth at
most `c` admits a deterministic protocol of depth at most `c` with at least as large distinguishing
advantage between `D₁` and `D₀`. -/
theorem exists_det_protocol_adv_ge (view : ∀ i, Ω → V i) (D₁ D₀ : PMF Ω)
    (μ : PublicCoin V Bool) {c : ℕ} (hcost : μ.depth ≤ c) :
    ∃ p : ViewProtocol V Bool, p.depth ≤ c ∧ randAdv view D₁ D₀ μ ≤ detAdv view D₁ D₀ p := by
  have hside (A B : PMF Ω) :
      ∃ p ∈ μ.support,
        ((μ.bind fun p => A.map (p.run view)).toOuterMeasure {true}).toReal -
            ((μ.bind fun p => B.map (p.run view)).toOuterMeasure {true}).toReal ≤
          detAdv view A B p := by
    obtain ⟨p, hp, hle⟩ := Probability.PMF.exists_mem_support_le_tsum_mul μ fun p =>
      (A.map (p.run view)).toOuterMeasure {true}ᶜ + (B.map (p.run view)).toOuterMeasure {true}
    have htsum :
        (∑' p, μ p * ((A.map (p.run view)).toOuterMeasure {true}ᶜ +
            (B.map (p.run view)).toOuterMeasure {true})) =
          (μ.bind fun p => A.map (p.run view)).toOuterMeasure {true}ᶜ +
            (μ.bind fun p => B.map (p.run view)).toOuterMeasure {true} := by
      simp_rw [mul_add]
      rw [tsum_add, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    rw [htsum] at hle
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top _ _,
        Probability.PMF.toOuterMeasure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
          (Probability.PMF.toOuterMeasure_ne_top _ _),
        ENNReal.toReal_add (Probability.PMF.toOuterMeasure_ne_top _ _)
          (Probability.PMF.toOuterMeasure_ne_top _ _)] at hreal
    have hA_p := Probability.PMF.toOuterMeasure_toReal_add_compl (A.map (p.run view)) {true}
    have hA_μ := Probability.PMF.toOuterMeasure_toReal_add_compl
      (μ.bind fun p => A.map (p.run view)) {true}
    have hmap (D : PMF Ω) :
        (D.map (p.run view)).toOuterMeasure {true} =
          D.toOuterMeasure {ω | p.run view ω = true} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    refine ⟨p, hp, ?_⟩
    rw [detAdv_eq, ← hmap A, ← hmap B]
    exact (by linarith : _ ≤ _).trans (le_abs_self _)
  rcases le_total
      ((μ.bind fun p => D₀.map (p.run view)).toOuterMeasure {true}).toReal
      ((μ.bind fun p => D₁.map (p.run view)).toOuterMeasure {true}).toReal with h | h
  · obtain ⟨p, hp, hadv⟩ := hside D₁ D₀
    refine ⟨p, by exact_mod_cast (PublicCoin.depth_le_depth hp).trans hcost, ?_⟩
    rwa [randAdv, abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨p, hp, hadv⟩ := hside D₀ D₁
    refine ⟨p, by exact_mod_cast (PublicCoin.depth_le_depth hp).trans hcost, ?_⟩
    rw [randAdv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [detAdv_eq, abs_sub_comm] using hadv

end Complexity

end ViewProtocol

end Cslib.Communication
