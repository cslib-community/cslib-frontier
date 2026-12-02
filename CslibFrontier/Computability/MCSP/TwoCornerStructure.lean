/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# Two-corner certificate accounting and gate classification

Tracks the demands traced backwards from the two constant truth tables (`fun _ => false` and
`fun _ => true`) inside any De Morgan circuit computing a sparse two-corner function `f`,
decomposing
the gate count into input corner demands plus request-sharing / unused-capacity slack and
classifying non-anomalous gates into dual `.or` / `.and` and pure single-corner gates.

To our knowledge, the separate-corner demand accounting (`NeedCorner`, `req`, `slack`), slack
bounds on anomalous gates (`badGates`, `badFlip`, `otherBad`, `dualOtherBad`), and clean gate
classification (`not_otherBad_decomp`, `goodDual_sideChild_val`) are original to this development,
building on `CornerCertificates` in `CslibFrontier.Computability.MCSP.Restrictions`.

## Main definitions

* `Cslib.MCSP.TwoCornerStructure.NeedCorner`, `Cslib.MCSP.TwoCornerStructure.Need`,
  `Cslib.MCSP.TwoCornerStructure.reqCorner`, `Cslib.MCSP.TwoCornerStructure.req`,
  `Cslib.MCSP.TwoCornerStructure.valSet`, `Cslib.MCSP.TwoCornerStructure.unused`,
  `Cslib.MCSP.TwoCornerStructure.allArgs`, `Cslib.MCSP.TwoCornerStructure.shared`,
  `Cslib.MCSP.TwoCornerStructure.slack`, `Cslib.MCSP.TwoCornerStructure.needInputs`:
  separate-corner demand trace, sharing, and slack accounting.
* `Cslib.MCSP.TwoCornerStructure.badGates`, `Cslib.MCSP.TwoCornerStructure.badFlip`,
  `Cslib.MCSP.TwoCornerStructure.IsDualAND`, `Cslib.MCSP.TwoCornerStructure.IsDualOR`,
  `Cslib.MCSP.TwoCornerStructure.IsPureAND1`, `Cslib.MCSP.TwoCornerStructure.IsPureOR0`,
  `Cslib.MCSP.TwoCornerStructure.IsDual`, `Cslib.MCSP.TwoCornerStructure.otherBad`,
  `Cslib.MCSP.TwoCornerStructure.goodDual`, `Cslib.MCSP.TwoCornerStructure.dualOtherBad`:
  two-corner gate classification and anomaly sets.

## Main results

* `Cslib.MCSP.TwoCornerStructure.needInputs_add_slack_eq`: exact identity
  `needInputs false + needInputs true + slack = g + 1`.
* `Cslib.MCSP.TwoCornerStructure.card_needInputs_ge_of_sparse`: sparsity lower bound on each
  constant corner's input demand set.
* `Cslib.MCSP.TwoCornerStructure.mul_card_le_of_inter_req`: edge-counting bound for
  gates with a uniform lower bound on requests into a fixed set of states.
* `Cslib.MCSP.TwoCornerStructure.card_badGates_le_slack`,
  `Cslib.MCSP.TwoCornerStructure.card_otherBad_le_slack`,
  `Cslib.MCSP.TwoCornerStructure.card_dualOtherBad_le_tight`: linear slack bounds on all
  non-dual / anomalous gate sets.
* `Cslib.MCSP.TwoCornerStructure.not_otherBad_decomp`,
  `Cslib.MCSP.TwoCornerStructure.goodDual_sideChild_val`: four-way gate classification and
  side-child behavior outside `otherBad`.
-/

public section

namespace Cslib.MCSP.TwoCornerStructure

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates

/-- Finite set of `(wire, value)` states satisfying `marked`. -/
private noncomputable def stateSet {n g : ℕ} (marked : Wire n g × Bool → Prop) :
    Finset (Wire n g × Bool) :=
  open scoped Classical in Finset.univ.filter marked

/-- Set of Boolean values `b` such that `marked (w, b)` holds. -/
private noncomputable def stateValues {n g : ℕ} (marked : Wire n g × Bool → Prop)
    (w : Wire n g) : Finset Bool :=
  open scoped Classical in Finset.univ.filter fun b => marked (w, b)

/-- Set of input coordinates whose `b`-state satisfies `marked`. -/
private noncomputable def stateInputs {n g : ℕ} (marked : Wire n g × Bool → Prop)
    (b : Bool) : Finset (Fin n) :=
  open scoped Classical in Finset.univ.filter fun i => marked (.input i, b)

variable {n g : ℕ}
/-- Demands traced separately from one constant-input certificate (`b = false` or `b = true`). -/
inductive NeedCorner (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Wire n g × Bool → Prop where
  | output : NeedCorner p root b (root, true)
  | argument {k : Fin g} (h : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
      {key : Wire n g × Bool} (ha : key ∈ cornerArguments p k b) : NeedCorner p root b key
/-- Union of demands from both constant-input certificates. -/
@[expose] def Need (p : Program signature n g) (root : Wire n g) (key : Wire n g × Bool) : Prop :=
  NeedCorner p root false key ∨ NeedCorner p root true key
/-- States requested at gate `k` by the `b`-corner certificate. -/
@[expose] noncomputable def reqCorner (p : Program signature n g) (root : Wire n g) (b : Bool) (k :
    Fin g) :
    Finset (Wire n g × Bool) := open scoped Classical in
  if NeedCorner p root b (.gate k, cornerValue p b (.gate k)) then cornerArguments p k b else ∅
/-- Distinct states requested at gate `k` across both constant-input certificates. -/
@[expose] noncomputable def req (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset (Wire n g × Bool) :=
  reqCorner p root false k ∪ reqCorner p root true k
/-- Values (`false`/`true`) of gate `k` requested by either constant-input certificate. -/
noncomputable abbrev valSet (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset Bool :=
  open scoped Classical in Finset.univ.filter fun v => Need p root (.gate k, v)
/-- Unused capacity at gate `k` (`valSet.card + 1 - req.card`). -/
@[expose] noncomputable def unused (p : Program signature n g) (root : Wire n g) (k : Fin g) : ℕ :=
  (valSet p root k).card + 1 - (req p root k).card
/-- Union of requested argument states across all gates of `p`. -/
@[expose] noncomputable def allArgs (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g × Bool) :=
  open scoped Classical in (Finset.univ : Finset (Fin g)).biUnion (req p root)
/-- Total certificate-request sharing across gates. -/
@[expose] noncomputable def shared (p : Program signature n g) (root : Wire n g) : ℕ :=
  (∑ k : Fin g, (req p root k).card) - (allArgs p root).card
/-- Combined sharing and unused-capacity slack (`shared + ∑ k, unused`). -/
@[expose] noncomputable def slack (p : Program signature n g) (root : Wire n g) : ℕ :=
  shared p root + ∑ k : Fin g, unused p root k
/-- Input coordinates whose constant value `b` is requested from the root. -/
@[expose] noncomputable def needInputs (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun i => NeedCorner p root b (.input i, b)
/-- Any wire–value pair in `NeedCorner p root b` has `key.2 = cornerValue p b key.1`. -/
theorem needCorner_eq_cornerValue {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {key : Wire n g × Bool}
    (h : NeedCorner p root b key) : key.2 = cornerValue p b key.1 := by
  induction h with
  | output => exact hRoot.symm
  | argument _ ha =>
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
/-- Any input demand in `NeedCorner p root b` fixes that input to `b`. -/
private theorem needCorner_input_eq {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {i : Fin n} {v : Bool}
    (h : NeedCorner p root b (.input i, v)) : v = b :=
  (needCorner_eq_cornerValue hRoot h).trans (cornerValue_input p b i)
/-- Agreeing with `b` on `needInputs p root b` forces `p.trace interpretation x root = true`. -/
private theorem agrees_on_needCorner (p : Program signature n g) (root : Wire n g) (b : Bool)
    (hRoot : cornerValue p b root = true) (x : BitString n)
    (agree : ∀ i ∈ needInputs p root b, x i = b) : p.trace interpretation x root = true := by
  classical
  have hTrace : ∀ w, NeedCorner p root b (w, cornerValue p b w) →
      p.trace interpretation x w = cornerValue p b w := by
    intro w
    refine p.wire_induction (P := fun w => NeedCorner p root b (w, cornerValue p b w) →
      p.trace interpretation x w = cornerValue p b w) ?_ ?_ w
    · intro i hi
      rw [cornerValue_input] at hi ⊢
      exact agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro k ih hk
      rw [p.trace_gate, cornerValue_gate]
      apply agrees_of_selectedPins
      intro a ha
      exact ih a (NeedCorner.argument hk (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  exact (hTrace root (hRoot.symm ▸ NeedCorner.output)).trans hRoot
/-- Sparsity `≤ 2 ^ B` forces at least `n - B` corner-needed inputs for each constant table. -/
theorem card_needInputs_ge_of_sparse {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (b : Bool) (hb : f (fun _ => b) = true) :
    n ≤ (needInputs c.program (c.outputs 0) b).card + B := by
  classical
  let fixed := needInputs c.program (c.outputs 0) b
  let free := (Finset.univ : Finset (Fin n)) \ fixed
  let center : BitString n := fun _ => b
  have hRoot : cornerValue c.program b (c.outputs 0) = true := by
    change c.eval interpretation center 0 = true
    exact (congrFun (hc center) 0).trans hb
  let embed (u : free → Bool) (i : Fin n) : Bool :=
    if hi : i ∈ free then u ⟨i, hi⟩ else b
  have hAcc (u : free → Bool) : embed u ∈ acceptingTables f := by
    rw [mem_acceptingTables]
    have hTrace := agrees_on_needCorner c.program (c.outputs 0) b hRoot (embed u) fun i hi => by
      have hNot : i ∉ free := fun h => (Finset.mem_sdiff.mp h).2 hi
      simp [embed, hNot]
    change c.eval interpretation (embed u) 0 = true at hTrace
    rw [hc] at hTrace
    exact hTrace
  let into (u : free → Bool) : acceptingTables f := ⟨embed u, hAcc u⟩
  have hInj : Function.Injective into := by
    intro u v huv
    funext i
    simpa [into, embed, i.property] using congrFun (congrArg Subtype.val huv) i.val
  have hCard : Fintype.card (free → Bool) ≤ (acceptingTables f).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into hInj
  have hCard' : Fintype.card (free → Bool) ≤ 2 ^ B := hCard.trans hSparse
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hCard'
  have hFree : free.card ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCard'
  have hSplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fixed)
  simp only [Finset.card_univ, Fintype.card_fin] at hSplit
  change free.card + fixed.card = n at hSplit
  change n ≤ fixed.card + B
  omega
private theorem card_req_le (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    (req p root k).card ≤ (valSet p root k).card + 1 := by
  classical
  refine (card_cornerArguments_union_le p k
    (fun b => NeedCorner p root b (.gate k, cornerValue p b (.gate k))) (valSet p root k) ?_)
  intro b hb
  have hn : Need p root (.gate k, cornerValue p b (.gate k)) := by
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  simpa only [valSet, Finset.mem_filter, Finset.mem_univ, true_and] using hn

private theorem argument_toNat_lt (p : Program signature n g) (k : Fin g)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a).toNat < (Wire.gate k : Wire n g).toNat := by
  cases hWire : (p.lines k).wires a with
  | input i => simpa only [Wire.toNat_input, Wire.toNat_gate] using
      i.isLt.trans_le (Nat.le_add_right n k.val)
  | gate j => simpa only [Wire.toNat_gate] using
      Nat.add_lt_add_left (p.lt_of_lines_wires_eq_gate k a j hWire) n

private theorem cornerArgument_toNat_lt (p : Program signature n g) (k : Fin g) (b : Bool)
    {key : Wire n g × Bool} (h : key ∈ cornerArguments p k b) :
    key.1.toNat < (Wire.gate k : Wire n g).toNat := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
  exact argument_toNat_lt p k a

/-- Every wire in a corner certificate has wire number at most that of the root. -/
theorem needCorner_precedes_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) : key.1.toNat ≤ root.toNat := by
  induction h with
  | output => exact le_rfl
  | argument _ ha ih => exact (cornerArgument_toNat_lt p _ b ha).le.trans ih
/-- The active demand set equals `{ (root, true) } ∪ allArgs p root`. -/
private theorem stateSet_need_eq (p : Program signature n g) (root : Wire n g) :
    stateSet (Need p root) = insert (root, true) (allArgs p root) := by
  classical
  ext key
  constructor
  · intro hk
    rcases (Finset.mem_filter.mp hk).2 with h | h
    · cases h with
      | output => exact Finset.mem_insert_self ..
      | @argument k hGate key ha =>
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_union_left _ (by simp [reqCorner, hGate, ha])⟩)
    · cases h with
      | output => exact Finset.mem_insert_self ..
      | @argument k hGate key ha =>
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_union_right _ (by simp [reqCorner, hGate, ha])⟩)
  · intro hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hArg
    · exact Or.inl NeedCorner.output
    · obtain ⟨k, _, hReq⟩ := Finset.mem_biUnion.mp hArg
      rcases Finset.mem_union.mp hReq with h0 | h1
      · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
        · simp only [reqCorner, hg, ite_true] at h0
          exact Or.inl (NeedCorner.argument hg h0)
        · simp [reqCorner, hg] at h0
      · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
        · simp only [reqCorner, hg, ite_true] at h1
          exact Or.inr (NeedCorner.argument hg h1)
        · simp [reqCorner, hg] at h1
/-- The root state `(root, true)` does not appear in `allArgs p root`. -/
theorem root_notMem_allArgs (p : Program signature n g) (root : Wire n g) :
    (root, true) ∉ allArgs p root := by
  classical
  intro hr
  obtain ⟨k, _, hReq⟩ := Finset.mem_biUnion.mp hr
  have hlt : root.toNat < root.toNat := by
    rcases Finset.mem_union.mp hReq with h0 | h1
    · by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
      · simp only [reqCorner, hg, ite_true] at h0
        exact (cornerArgument_toNat_lt p k false h0).trans_le (needCorner_precedes_root hg)
      · simp [reqCorner, hg] at h0
    · by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
      · simp only [reqCorner, hg, ite_true] at h1
        exact (cornerArgument_toNat_lt p k true h1).trans_le (needCorner_precedes_root hg)
      · simp [reqCorner, hg] at h1
  exact Nat.lt_irrefl _ hlt
/-- Exact corner-demand ledger: `needInputs false + needInputs true + slack = g + 1`. -/
theorem needInputs_add_slack_eq (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (needInputs p root false).card + (needInputs p root true).card + slack p root = g + 1 := by
  classical
  have hState : (stateSet (Need p root)).card =
      (stateInputs (Need p root) false).card + (stateInputs (Need p root) true).card +
        ∑ k : Fin g, (stateValues (Need p root) (.gate k)).card := by
    classical
    simpa [stateSet, stateInputs, stateValues] using card_stateSet (Need p root)
  rw [stateSet_need_eq, Finset.card_insert_of_notMem (root_notMem_allArgs p root)] at hState
  have hInFalse : stateInputs (Need p root) false = needInputs p root false := by
    ext i
    unfold stateInputs needInputs
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => by
        rcases h with hf | ht
        · exact hf
        · exact absurd (needCorner_input_eq h1 ht) (by decide),
      Or.inl⟩
  have hInTrue : stateInputs (Need p root) true = needInputs p root true := by
    ext i
    unfold stateInputs needInputs
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h => by
        rcases h with hf | ht
        · exact absurd (needCorner_input_eq h0 hf) (by decide)
        · exact ht,
      Or.inr⟩
  rw [hInFalse, hInTrue] at hState
  have hBal (k : Fin g) : (req p root k).card + unused p root k = (valSet p root k).card + 1 := by
    have hLe := card_req_le p root k
    unfold unused
    omega
  have hSumBal : (∑ k : Fin g, (req p root k).card) + (∑ k : Fin g, unused p root k) =
      (∑ k : Fin g, (valSet p root k).card) + g := by
    simpa [Finset.sum_add_distrib] using congrArg (fun f : Fin g → ℕ => ∑ k, f k) (funext hBal)
  have hDistinct : (allArgs p root).card ≤ ∑ k : Fin g, (req p root k).card :=
    Finset.card_biUnion_le
  have hSumEq : (∑ k : Fin g, (stateValues (Need p root) (.gate k)).card) =
      ∑ k : Fin g, (valSet p root k).card := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  unfold slack shared
  omega
/-- Universal edge-counting bound across gates and requested states. -/
private theorem sum_card_inter_req_le (p : Program signature n g) (root : Wire n g)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) :
    ∑ k ∈ V, (req p root k ∩ S).card ≤ S.card + shared p root := by
  classical
  have hSub : ∑ k ∈ V, (req p root k ∩ S).card ≤
      ∑ k : Fin g, (req p root k ∩ S).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ V)
  have hSplit (k : Fin g) :
      (req p root k ∩ S).card + (req p root k \ S).card = (req p root k).card :=
    Finset.card_inter_add_card_sdiff (req p root k) S
  have hSumSplit : (∑ k : Fin g, (req p root k ∩ S).card) +
      (∑ k : Fin g, (req p root k \ S).card) = ∑ k : Fin g, (req p root k).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hSplit k
  have hAllSplit : (allArgs p root ∩ S).card + (allArgs p root \ S).card =
      (allArgs p root).card := Finset.card_inter_add_card_sdiff _ _
  have hInterLe : (allArgs p root ∩ S).card ≤ S.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hDiffSub :
      allArgs p root \ S ⊆ (Finset.univ : Finset (Fin g)).biUnion (fun k => req p root k \ S) := by
    intro key hKey
    obtain ⟨hA, hNS⟩ := Finset.mem_sdiff.mp hKey
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hk, hNS⟩⟩
  have hDiffLe : (allArgs p root \ S).card ≤ ∑ k : Fin g, (req p root k \ S).card :=
    (Finset.card_le_card hDiffSub).trans Finset.card_biUnion_le
  have hDistinct : (allArgs p root).card ≤ ∑ k : Fin g, (req p root k).card :=
    Finset.card_biUnion_le
  unfold shared
  omega
/-- Convenience wrapper: if every gate in `V` requests at least `c` states inside `S`. -/
theorem mul_card_le_of_inter_req (p : Program signature n g) (root : Wire n g)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (c : ℕ)
    (hc : ∀ k ∈ V, c ≤ (req p root k ∩ S).card) :
    c * V.card ≤ S.card + shared p root := by
  calc
    c * V.card = ∑ _k ∈ V, c := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ V, (req p root k ∩ S).card := Finset.sum_le_sum hc
    _ ≤ S.card + shared p root := sum_card_inter_req_le p root V S
/-- Subset of requested states with value `b`. -/
private noncomputable def allArgsBool (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Wire n g × Bool) := open scoped Classical in
  (allArgs p root).filter fun s => s.2 = b
/-- Polarity-specific edge-sharing count across requested states with value `b`. -/
noncomputable def sharedBool (p : Program signature n g) (root : Wire n g) (b : Bool) :
    ℕ :=
  open scoped Classical in
  (∑ k : Fin g, ((req p root k).filter fun s => s.2 = b).card) - (allArgsBool p root b).card
/-- Bounding `allArgsBool` cardinality by summing individual gate requests. -/
private theorem card_allArgsBool_le_sum (p : Program signature n g) (root : Wire n g) (b : Bool) :
    (allArgsBool p root b).card ≤ ∑ k : Fin g, ((req p root k).filter fun s => s.2 = b).card := by
  classical
  have hSub : allArgsBool p root b ⊆
      (Finset.univ : Finset (Fin g)).biUnion fun k => (req p root k).filter fun s => s.2 = b := by
    intro s hs
    obtain ⟨hA, hb⟩ := Finset.mem_filter.mp hs
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hA
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hk, hb⟩⟩
  exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le
/-- Splitting `shared` into `(false)`- and `(true)`-side shared counts. -/
theorem sharedBool_add (p : Program signature n g) (root : Wire n g) :
    sharedBool p root false + sharedBool p root true = shared p root := by
  classical
  have hAllSplit : (allArgsBool p root false).card + (allArgsBool p root true).card =
      (allArgs p root).card := by
    have hDisj : Disjoint (allArgsBool p root false) (allArgsBool p root true) := by
      rw [Finset.disjoint_left]
      intro s hF hT
      have hf := (Finset.mem_filter.mp hF).2
      have ht := (Finset.mem_filter.mp hT).2
      rw [hf] at ht; cases ht
    have hEq : allArgsBool p root false ∪ allArgsBool p root true = allArgs p root := by
      ext s
      simp only [allArgsBool, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hs : s.2
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
    rw [← Finset.card_union_of_disjoint hDisj, hEq]
  have hReqSplit (k : Fin g) :
      ((req p root k).filter fun s => s.2 = false).card +
        ((req p root k).filter fun s => s.2 = true).card = (req p root k).card := by
    have hDisj : Disjoint ((req p root k).filter fun s => s.2 = false)
        ((req p root k).filter fun s => s.2 = true) := by
      rw [Finset.disjoint_left]
      intro s hF hT
      have hf := (Finset.mem_filter.mp hF).2
      have ht := (Finset.mem_filter.mp hT).2
      rw [hf] at ht; cases ht
    have hEq : ((req p root k).filter fun s => s.2 = false) ∪
        ((req p root k).filter fun s => s.2 = true) = req p root k := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hs : s.2
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
    rw [← Finset.card_union_of_disjoint hDisj, hEq]
  have hSumReq : (∑ k : Fin g, ((req p root k).filter fun s => s.2 = false).card) +
      (∑ k : Fin g, ((req p root k).filter fun s => s.2 = true).card) =
      ∑ k : Fin g, (req p root k).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hReqSplit k
  have hLeF := card_allArgsBool_le_sum p root false
  have hLeT := card_allArgsBool_le_sum p root true
  unfold shared sharedBool
  omega
/-- Sharp polarity-specific edge-counting bound against `allArgs p root ∩ S`. -/
private theorem sum_card_inter_req_le_allArgs_bool (p : Program signature n g)
    (root : Wire n g) (b : Bool)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (hS : ∀ s ∈ S, s.2 = b) :
    ∑ k ∈ V, (req p root k ∩ S).card ≤ (allArgs p root ∩ S).card + sharedBool p root b := by
  classical
  let reqB (k : Fin g) : Finset (Wire n g × Bool) := (req p root k).filter fun s => s.2 = b
  have hReqInter (k : Fin g) : req p root k ∩ S = reqB k ∩ S := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_filter, reqB]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hS s h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hAllInter : allArgs p root ∩ S = allArgsBool p root b ∩ S := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_filter, allArgsBool]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hS s h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hSub : ∑ k ∈ V, (req p root k ∩ S).card ≤ ∑ k : Fin g, (reqB k ∩ S).card := by
    calc
      ∑ k ∈ V, (req p root k ∩ S).card = ∑ k ∈ V, (reqB k ∩ S).card :=
        Finset.sum_congr rfl fun k _ => congrArg Finset.card (hReqInter k)
      _ ≤ ∑ k : Fin g, (reqB k ∩ S).card := Finset.sum_le_sum_of_subset (Finset.subset_univ V)
  have hSplit (k : Fin g) : (reqB k ∩ S).card + (reqB k \ S).card = (reqB k).card :=
    Finset.card_inter_add_card_sdiff (reqB k) S
  have hSumSplit : (∑ k : Fin g, (reqB k ∩ S).card) + (∑ k : Fin g, (reqB k \ S).card) =
      ∑ k : Fin g, (reqB k).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hSplit k
  have hAllSplit : (allArgsBool p root b ∩ S).card + (allArgsBool p root b \ S).card =
      (allArgsBool p root b).card := Finset.card_inter_add_card_sdiff _ _
  have hDiffSub :
      allArgsBool p root b \ S ⊆ (Finset.univ : Finset (Fin g)).biUnion (fun k => reqB k \ S) := by
    intro s hs
    obtain ⟨hA, hNS⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hArg, hb⟩ := Finset.mem_filter.mp hA
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hArg
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hk, hb⟩, hNS⟩⟩
  have hDiffLe : (allArgsBool p root b \ S).card ≤ ∑ k : Fin g, (reqB k \ S).card :=
    (Finset.card_le_card hDiffSub).trans Finset.card_biUnion_le
  have hDistinct := card_allArgsBool_le_sum p root b
  rw [hAllInter]
  unfold sharedBool
  dsimp only [reqB] at hSub hSumSplit hDiffLe
  omega
/-- Polarity-specific edge-counting wrapper against `S.card`. -/
theorem sum_card_inter_req_le_bool (p : Program signature n g) (root : Wire n g) (b : Bool)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (hS : ∀ s ∈ S, s.2 = b) :
    ∑ k ∈ V, (req p root k ∩ S).card ≤ S.card + sharedBool p root b :=
  (sum_card_inter_req_le_allArgs_bool p root b V S hS).trans
    (add_le_add (Finset.card_le_card Finset.inter_subset_right) le_rfl)
/-- Gates with nonzero unused allowance. -/
@[expose] noncomputable def badGates (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => 1 ≤ unused p root k
/-- The number of gates with unused allowance is bounded by the total unused allowance. -/
theorem card_badGates_le (p : Program signature n g) (root : Wire n g) :
    (badGates p root).card ≤ ∑ k : Fin g, unused p root k := by
  classical
  calc
    (badGates p root).card = ∑ _k ∈ badGates p root, 1 := by simp
    _ ≤ ∑ k ∈ badGates p root, unused p root k :=
      Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k : Fin g, unused p root k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
/-- The number of `badGates` is bounded by `slack p root`. -/
theorem card_badGates_le_slack (p : Program signature n g) (root : Wire n g) :
    (badGates p root).card ≤ slack p root :=
  (card_badGates_le p root).trans (Nat.le_add_left _ _)
/-! ### Op-parameterized helpers (avoid dependent-type casts on `p.lines k`) -/

/-- Select the dual wire of a binary gate (`wires 0` if distinguishing, else `wires 1`). -/
private def dualWireOf (p : Program signature n g) (fallback : Wire n g) :
    (op : Op) → (Fin (signature.Arity op) → Wire n g) → Wire n g
  | .and, wires => if cornerValue p false (wires 0) = false then wires 0 else wires 1
  | .or, wires => if cornerValue p true (wires 0) = true then wires 0 else wires 1
  | .not, wires => wires 0
  | .const _, _ => fallback
/-- Select the non-dual wire of a binary gate (`wires 0` if swapped, else `wires 1`). -/
private def sideWireOf (p : Program signature n g) (fallback : Wire n g) :
    (op : Op) → (Fin (signature.Arity op) → Wire n g) → Wire n g
  | .and, wires => if cornerValue p false (wires 0) = false then wires 1 else wires 0
  | .or, wires => if cornerValue p true (wires 0) = true then wires 1 else wires 0
  | .not, wires => wires 0
  | .const _, _ => fallback
/-- Dual argument wire of gate `k` (opposite-value corner wire). -/
def dualChild (p : Program signature n g) (k : Fin g) : Wire n g :=
  dualWireOf p (.gate k) (p.lines k).op (p.lines k).wires
/-- Side argument wire of gate `k`. -/
def sideChild (p : Program signature n g) (k : Fin g) : Wire n g :=
  sideWireOf p (.gate k) (p.lines k).op (p.lines k).wires
private theorem op_const_args {op : Op} {v : Bool} (hOp : op = .const v)
    (wires : Fin (signature.Arity op) → Wire n g) (x : Fin (signature.Arity op) → Bool) :
    argumentStates op wires x = ∅ := by
  subst hOp; simp [argumentStates, selectedPins]
private theorem op_not_arg {op : Op} (hOp : op = .not)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    {key : Wire n g × Bool} (hKey : key ∈ argumentStates op wires fun a => val (wires a)) :
    key =
      (wires (Fin.cast (by rw [hOp]) (0 : Fin 1)),
        !(interpretation op fun a => val (wires a))) := by
  subst hOp
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
  have ha : a = 0 := Subsingleton.elim ..
  subst ha
  cases val (wires 0) <;> simp [interpretation]
private theorem op_bin_const_eval {op : Op} (hOp : op = .and ∨ op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hSame : ∀ a0 a1 : Fin (signature.Arity op), wires a0 = wires a1)
    {key : Wire n g × Bool} (hKey : key ∈ argumentStates op wires fun a => val (wires a)) :
    key = (wires (Fin.cast (by rcases hOp with rfl | rfl <;> rfl) (0 : Fin 2)),
      interpretation op fun a => val (wires a)) := by
  rcases hOp with rfl | rfl
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    have h0 : wires a = wires 0 := hSame a 0
    have h1 : wires 1 = wires 0 := hSame 1 0
    refine Prod.ext h0 ?_
    change val (wires a) = (val (wires 0) && val (wires 1))
    rw [h0, h1]
    cases val (wires 0) <;> rfl
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    have h0 : wires a = wires 0 := hSame a 0
    have h1 : wires 1 = wires 0 := hSame 1 0
    refine Prod.ext h0 ?_
    change val (wires a) = (val (wires 0) || val (wires 1))
    rw [h0, h1]
    cases val (wires 0) <;> rfl
private theorem op_eval_all {op : Op} {v : Bool} (hOp : op = (bif v then .and else .or))
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hEval : interpretation op (fun a => val (wires a)) = v) :
    (∀ a, val (wires a) = v) ∧
      ∀ a, (wires a, v) ∈ argumentStates op wires fun s => val (wires s) := by
  suffices hVals : ∀ a, val (wires a) = v by
    refine ⟨hVals, fun a => Finset.mem_image.mpr ⟨a, ?_, ?_⟩⟩
    · have hPins : selectedPins op (fun a => val (wires a)) = Finset.univ := by
        cases v
        · change op = .or at hOp
          subst op
          simp [selectedPins, hVals]
        · change op = .and at hOp
          subst op
          simp [selectedPins, hVals]
      rw [hPins]
      exact Finset.mem_univ _
    · simp [hVals]
  cases v <;> (first | change op = .or at hOp | change op = .and at hOp) <;>
    subst op <;> intro a <;> fin_cases a <;>
    cases h0 : val (wires 0) <;> cases h1 : val (wires 1) <;> simp_all [interpretation]

private theorem op_or_true_one {op : Op} (hOp : op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hEval : interpretation op (fun a => val (wires a)) = true) :
    ∃ a, argumentStates op wires (fun s => val (wires s)) = {(wires a, true)} ∧
      val (wires a) = true := by
  subst hOp
  by_cases hv0 : val (wires 0) = true
  · refine ⟨0, ?_, hv0⟩
    simp [argumentStates, selectedPins, hv0]
  · have hv0f : val (wires 0) = false := Bool.eq_false_iff.mpr hv0
    have hv1 : val (wires 1) = true := by
      cases h1' : val (wires 1) <;> simp_all [interpretation]
    refine ⟨1, ?_, hv1⟩
    simp [argumentStates, selectedPins, hv0f, hv1]
private theorem op_and_false_one {op : Op} (hOp : op = .and)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hEval : interpretation op (fun a => val (wires a)) = false) :
    ∃ a, argumentStates op wires (fun s => val (wires s)) = {(wires a, false)} ∧
      val (wires a) = false := by
  subst hOp
  by_cases hv0 : val (wires 0) = false
  · refine ⟨0, ?_, hv0⟩
    simp [argumentStates, selectedPins, hv0]
  · have hv0t : val (wires 0) = true := Bool.eq_true_of_not_eq_false hv0
    have hv1 : val (wires 1) = false := by
      cases h1' : val (wires 1) <;> simp_all [interpretation]
    refine ⟨1, ?_, hv1⟩
    simp [argumentStates, selectedPins, hv0t, hv1]
private theorem op_arity_two {op : Op} (hOp : op = .and ∨ op = .or) :
    signature.Arity op = 2 := by
  rcases hOp with rfl | rfl <;> rfl
private theorem op_dual_is_wire {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g) :
    ∃ a, wires a = dualWireOf p fallback op wires := by
  rcases hOp with rfl | rfl
  · dsimp [dualWireOf]
    split
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · dsimp [dualWireOf]
    split
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
private theorem op_side_is_wire {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g) :
    ∃ a, wires a = sideWireOf p fallback op wires := by
  rcases hOp with rfl | rfl
  · dsimp [sideWireOf]
    split
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · dsimp [sideWireOf]
    split
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

private theorem op_dual_ne_side {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g)
    (hNe : ∀ a0 a1, a0 ≠ a1 → wires a0 ≠ wires a1) :
    dualWireOf p fallback op wires ≠ sideWireOf p fallback op wires := by
  rcases hOp with rfl | rfl
  · dsimp [dualWireOf, sideWireOf]
    split
    · exact hNe 0 1 (by decide)
    · exact hNe 1 0 (by decide)
  · dsimp [dualWireOf, sideWireOf]
    split
    · exact hNe 0 1 (by decide)
    · exact hNe 1 0 (by decide)
private theorem op_and_false_dual {p : Program signature n g} {op : Op}
    (hOp : op = .and) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g)
    (hEval : interpretation op (fun a => cornerValue p false (wires a)) = false) :
    argumentStates op wires (fun a => cornerValue p false (wires a)) =
      {(dualWireOf p fallback op wires, false)} := by
  subst hOp
  dsimp [dualWireOf]
  by_cases hv0 : cornerValue p false (wires 0) = false
  · simp [argumentStates, selectedPins, hv0]
  · have hv0t : cornerValue p false (wires 0) = true := Bool.eq_true_of_not_eq_false hv0
    have hv1 : cornerValue p false (wires 1) = false := by
      cases h1' : cornerValue p false (wires 1) <;> simp_all [interpretation]
    simp [argumentStates, selectedPins, hv0t, hv1]
private theorem op_or_true_dual {p : Program signature n g} {op : Op}
    (hOp : op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g)
    (hEval : interpretation op (fun a => cornerValue p true (wires a)) = true) :
    argumentStates op wires (fun a => cornerValue p true (wires a)) =
      {(dualWireOf p fallback op wires, true)} := by
  subst hOp
  dsimp [dualWireOf]
  by_cases hv0 : cornerValue p true (wires 0) = true
  · simp [argumentStates, selectedPins, hv0]
  · have hv0f : cornerValue p true (wires 0) = false := Bool.eq_false_iff.mpr hv0
    have hv1 : cornerValue p true (wires 1) = true := by
      cases h1' : cornerValue p true (wires 1) <;> simp_all [interpretation]
    simp [argumentStates, selectedPins, hv0f, hv1]
private theorem mem_valSet_of_mem_reqCorner {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} {key : Wire n g × Bool} (h : key ∈ reqCorner p root b k) :
    cornerValue p b (.gate k) ∈ valSet p root k := by
  classical
  by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases b
    · exact Or.inl hg
    · exact Or.inr hg
  · simp [reqCorner, hg] at h
private theorem card_req_eq_of_not_bad {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∉ badGates p root) :
    (req p root k).card = (valSet p root k).card + 1 := by
  classical
  have hUn : unused p root k = 0 := by
    by_contra hne
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
  have hLe := card_req_le p root k
  unfold unused at hUn
  omega

private theorem req_card_gt_of_not_bad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badGates p root) (w : Wire n g) (fn : Bool → Bool)
    (hMap : ∀ b (key : Wire n g × Bool), key ∈ reqCorner p root b k →
      key = (w, fn (cornerValue p b (.gate k)))) : False := by
  classical
  have hReqEq := card_req_eq_of_not_bad hk
  have hSub : req p root k ⊆ (valSet p root k).image fun v => (w, fn v) := by
    intro key hKey
    rcases Finset.mem_union.mp hKey with hL | hR
    · exact Finset.mem_image.mpr ⟨cornerValue p false (.gate k),
        mem_valSet_of_mem_reqCorner hL, (hMap false key hL).symm⟩
    · exact Finset.mem_image.mpr ⟨cornerValue p true (.gate k),
        mem_valSet_of_mem_reqCorner hR, (hMap true key hR).symm⟩
  have hCard := (Finset.card_le_card hSub).trans Finset.card_image_le
  omega
/-- Every gate outside `badGates` uses its full allowance and is a binary AND/OR on distinct
wires. -/
theorem not_bad_structure (p : Program signature n g) (root : Wire n g)
    {k : Fin g} (hk : k ∉ badGates p root) :
    ((p.lines k).op = .and ∨ (p.lines k).op = .or) ∧
      (req p root k).card = (valSet p root k).card + 1 ∧
      1 ≤ (valSet p root k).card ∧
      (∀ a0 a1 : Fin (signature.Arity (p.lines k).op), a0 ≠ a1 →
        (p.lines k).wires a0 ≠ (p.lines k).wires a1) := by
  classical
  have hReqEq := card_req_eq_of_not_bad hk
  have hValPos : 1 ≤ (valSet p root k).card := by
    by_contra hZ
    have hV0 : (valSet p root k).card = 0 := by omega
    have hReq0 : (req p root k).card = 0 := by
      have hSub : req p root k ⊆ ∅ := by
        intro key hKey
        rcases Finset.mem_union.mp hKey with hL | hR
        · have hv := mem_valSet_of_mem_reqCorner hL
          rw [Finset.card_eq_zero.mp hV0] at hv
          exact False.elim (Finset.notMem_empty _ hv)
        · have hv := mem_valSet_of_mem_reqCorner hR
          rw [Finset.card_eq_zero.mp hV0] at hv
          exact False.elim (Finset.notMem_empty _ hv)
      exact Nat.eq_zero_of_le_zero (Finset.card_le_card hSub)
    omega
  have hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
    cases hOpK : (p.lines k).op with
    | and => exact Or.inl rfl
    | or => exact Or.inr rfl
    | const v =>
      have hEmpty (b : Bool) : cornerArguments p k b = ∅ :=
        op_const_args hOpK (p.lines k).wires _
      have hSub : req p root k = ∅ := by simp [req, reqCorner, hEmpty]
      rw [hSub, Finset.card_empty] at hReqEq
      omega
    | not =>
      let i0 : Fin (signature.Arity (p.lines k).op) := Fin.cast (by rw [hOpK]) (0 : Fin 1)
      exfalso
      apply req_card_gt_of_not_bad hk ((p.lines k).wires i0) Bool.not
      intro b key hKey
      by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hKey
        have hEq := op_not_arg hOpK (p.lines k).wires (cornerValue p b) hKey
        rw [← cornerValue_gate p b k] at hEq
        exact hEq
      · simp [reqCorner, hg] at hKey
  refine ⟨hOp, hReqEq, hValPos, ?_⟩
  intro a0 a1 hne heq
  have hTwo : ∀ a : Fin (signature.Arity (p.lines k).op), a = a0 ∨ a = a1 := by
    intro a
    have hCard : Fintype.card (Fin (signature.Arity (p.lines k).op)) = 2 := by
      rw [Fintype.card_fin, op_arity_two hOp]
    have hSub : ({a0, a1} : Finset _) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hne, hCard])
    have hm : a ∈ ({a0, a1} : Finset _) := hSub.symm ▸ Finset.mem_univ a
    simpa using hm
  have hSame : ∀ x y : Fin (signature.Arity (p.lines k).op),
      (p.lines k).wires x = (p.lines k).wires y := by
    intro x y
    rcases hTwo x with rfl | rfl <;> rcases hTwo y with rfl | rfl <;>
      first | rfl | exact heq | exact heq.symm
  let i0 : Fin (signature.Arity (p.lines k).op) :=
    Fin.cast (by rcases hOp with h | h <;> rw [h]) (0 : Fin 2)
  apply req_card_gt_of_not_bad hk ((p.lines k).wires i0) id
  intro b key hKey
  by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
  · simp only [reqCorner, hg, ite_true, cornerArguments] at hKey
    have hEq := op_bin_const_eval hOp (p.lines k).wires (cornerValue p b) hSame hKey
    rw [← cornerValue_gate p b k] at hEq
    exact hEq
  · simp [reqCorner, hg] at hKey
/-- Gates requested at `true` by the `false`-corner certificate. -/
@[expose] noncomputable def S0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => NeedCorner p root false (.gate k, true)
/-- Gates requested at `false` by the `true`-corner certificate. -/
@[expose] noncomputable def S1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => NeedCorner p root true (.gate k, false)
/-- Polarity-flipped gates `(S0 p root ∪ S1 p root) \ badGates p root`. -/
private noncomputable def flipGates (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (S0 p root ∪ S1 p root) \ badGates p root
/-- Gates outside the clean two-corner gate classification. -/
noncomputable def badFlip (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  badGates p root ∪ flipGates p root
private theorem gate_of_needCorner_ne {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {w : Wire n g}
    (h : NeedCorner p root b (w, !b)) : ∃ j : Fin g, w = .gate j := by
  cases w with
  | gate j => exact ⟨j, rfl⟩
  | input i =>
    have he := needCorner_input_eq hRoot h
    cases b <;> cases he

private theorem two_le_card_of_argument_mem {p : Program signature n g} {root : Wire n g}
    {v : Bool} {k : Fin g} {S : Finset (Wire n g × Bool)} (hk : k ∉ badGates p root)
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or)
    (hMem : ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, v) ∈ S) :
    2 ≤ S.card := by
  classical
  have hInj : Function.Injective (fun a => ((p.lines k).wires a, v)) := by
    intro a0 a1 he
    by_contra hne
    exact (not_bad_structure p root hk).2.2.2 a0 a1 hne (congrArg Prod.fst he)
  have hSub : Finset.univ.image (fun a => ((p.lines k).wires a, v)) ⊆ S := by
    intro key hKey
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    exact hMem a
  have hCard :
      Finset.card (Finset.univ.image fun a => ((p.lines k).wires a, v)) ≤
        S.card :=
    Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin,
    op_arity_two hOp] at hCard
  exact hCard
private theorem and_true_req_both {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {k : Fin g} (hk : k ∉ badGates p root)
    (hOp : (p.lines k).op = .and) (hNeed : NeedCorner p root b (.gate k, true)) :
    (∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, true) ∈ reqCorner p root b k) ∧
      2 ≤ (reqCorner p root b k).card := by
  classical
  have hVal : cornerValue p b (.gate k) = true := (needCorner_eq_cornerValue hRoot hNeed).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := hVal.symm ▸ hNeed
  have hCorner := hVal
  rw [cornerValue_gate] at hCorner
  obtain ⟨_, hArg⟩ := op_eval_all (v := true) hOp (p.lines k).wires (cornerValue p b) hCorner
  have hMem : ∀ a, ((p.lines k).wires a, true) ∈ reqCorner p root b k := by
    intro a
    simp only [reqCorner, hg, ite_true, cornerArguments]
    exact hArg a
  exact ⟨hMem, two_le_card_of_argument_mem hk (Or.inl hOp) hMem⟩
private theorem or_false_req_both {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {k : Fin g} (hk : k ∉ badGates p root)
    (hOp : (p.lines k).op = .or) (hNeed : NeedCorner p root b (.gate k, false)) :
    (∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, false) ∈ reqCorner p root b k) ∧
      2 ≤ (reqCorner p root b k).card := by
  classical
  have hVal : cornerValue p b (.gate k) = false := (needCorner_eq_cornerValue hRoot hNeed).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := hVal.symm ▸ hNeed
  have hCorner := hVal
  rw [cornerValue_gate] at hCorner
  obtain ⟨_, hArg⟩ := op_eval_all (v := false) hOp (p.lines k).wires (cornerValue p b) hCorner
  have hMem : ∀ a, ((p.lines k).wires a, false) ∈ reqCorner p root b k := by
    intro a
    simp only [reqCorner, hg, ite_true, cornerArguments]
    exact hArg a
  exact ⟨hMem, two_le_card_of_argument_mem hk (Or.inr hOp) hMem⟩
private theorem req_one {p : Program signature n g} {root : Wire n g} {b v : Bool}
    (hRoot : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = if v then .or else .and)
    (hNeed : NeedCorner p root b (.gate k, v)) :
    ∃ a, reqCorner p root b k = {((p.lines k).wires a, v)} ∧
      cornerValue p b ((p.lines k).wires a) = v := by
  classical
  have hVal : cornerValue p b (.gate k) = v := (needCorner_eq_cornerValue hRoot hNeed).symm
  have hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) := hVal.symm ▸ hNeed
  rw [cornerValue_gate] at hVal
  simpa only [reqCorner, hg, ite_true, cornerArguments] using
    (show ∃ a, argumentStates (p.lines k).op (p.lines k).wires
        (fun s => cornerValue p b ((p.lines k).wires s)) = {((p.lines k).wires a, v)} ∧
        cornerValue p b ((p.lines k).wires a) = v from
      by
        cases v
        · exact op_and_false_one hOp (p.lines k).wires (cornerValue p b) hVal
        · exact op_or_true_one hOp (p.lines k).wires (cornerValue p b) hVal)

private theorem needCorner_child_of_mem_reqCorner {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} {w : Wire n g} {v : Bool}
    (hMem : (w, v) ∈ reqCorner p root b k) : NeedCorner p root b (w, v) := by
  by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k))
  · simp only [reqCorner, hg, ite_true] at hMem
    exact NeedCorner.argument hg hMem
  · simp [reqCorner, hg] at hMem
private theorem needCorner_parent_of_ne {p : Program signature n g} {root : Wire n g} {b : Bool}
    {key : Wire n g × Bool}
    (h : NeedCorner p root b key) (hNe : key ≠ (root, true)) :
    ∃ p' : Fin g, key ∈ reqCorner p root b p' := by
  cases h with
  | output => exact (hNe rfl).elim
  | @argument p' hp' _ ha' =>
    refine ⟨p', ?_⟩
    simp only [reqCorner, hp', ite_true]
    exact ha'
private noncomputable def flipA0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (S0 p root \ badGates p root).filter fun k => (p.lines k).op = .and
private noncomputable def flipB0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (S0 p root \ badGates p root).filter fun k => (p.lines k).op = .or
private noncomputable def flipA1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (S1 p root \ badGates p root).filter fun k => (p.lines k).op = .and
private noncomputable def flipB1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (S1 p root \ badGates p root).filter fun k => (p.lines k).op = .or
private noncomputable def flipT0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (flipB0 p root).filter fun k => cornerValue p true (.gate k) = true
private noncomputable def flipT1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in (flipA1 p root).filter fun k => cornerValue p false (.gate k) = false
private theorem flip_s0_part (p : Program signature n g) (root : Wire n g) :
    S0 p root \ badGates p root = flipA0 p root ∪ flipB0 p root := by
  classical
  ext k
  simp only [flipA0, flipB0, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hs, hnb⟩
    rcases (not_bad_structure p root hnb).1 with hAnd | hOr
    · exact Or.inl ⟨⟨hs, hnb⟩, hAnd⟩
    · exact Or.inr ⟨⟨hs, hnb⟩, hOr⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
private theorem flip_s1_part (p : Program signature n g) (root : Wire n g) :
    S1 p root \ badGates p root = flipA1 p root ∪ flipB1 p root := by
  classical
  ext k
  simp only [flipA1, flipB1, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hs, hnb⟩
    rcases (not_bad_structure p root hnb).1 with hAnd | hOr
    · exact Or.inl ⟨⟨hs, hnb⟩, hAnd⟩
    · exact Or.inr ⟨⟨hs, hnb⟩, hOr⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
private theorem flip_disj0 (p : Program signature n g) (root : Wire n g) :
    Disjoint (flipA0 p root) (flipB0 p root) := by
  classical
  rw [Finset.disjoint_left]
  intro k ha hb
  have h1' := (Finset.mem_filter.mp ha).2
  have h2' := (Finset.mem_filter.mp hb).2
  rw [h1'] at h2'; cases h2'
private theorem flip_disj1 (p : Program signature n g) (root : Wire n g) :
    Disjoint (flipA1 p root) (flipB1 p root) := by
  classical
  rw [Finset.disjoint_left]
  intro k ha hb
  have h1' := (Finset.mem_filter.mp ha).2
  have h2' := (Finset.mem_filter.mp hb).2
  rw [h1'] at h2'; cases h2'
private theorem flip_a0_req (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) {k : Fin g} (hk : k ∈ flipA0 p root) :
    reqCorner p root false k ⊆
        req p root k ∩ ((S0 p root).image fun j : Fin g => ((.gate j : Wire n g), true)) ∧
      2 ≤ (reqCorner p root false k).card := by
  classical
  obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs0, hnb⟩ := Finset.mem_sdiff.mp hk0
  have hNeed : NeedCorner p root false (.gate k, true) := (Finset.mem_filter.mp hs0).2
  obtain ⟨hMem, hCard⟩ := and_true_req_both h0 hnb hOp hNeed
  refine ⟨?_, hCard⟩
  intro key hKey
  refine Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hKey, ?_⟩
  by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
  · simp only [reqCorner, hg, ite_true] at hKey
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    have hChild := needCorner_child_of_mem_reqCorner (hMem a)
    obtain ⟨j, hj⟩ := gate_of_needCorner_ne h0 hChild
    rw [hj]
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩, ?_⟩
    have hv : cornerValue p false (.gate j) = true :=
      (needCorner_eq_cornerValue h0 (hj ▸ hChild)).symm
    rw [← hj] at hv
    simp [hv]
  · simp [reqCorner, hg] at hKey
private theorem flip_b0_req (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) {k : Fin g} (hk : k ∈ flipB0 p root) :
    1 ≤ (reqCorner p root false k ∩
        ((S0 p root).image fun j : Fin g => ((.gate j : Wire n g), true))).card := by
  classical
  obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs0, _⟩ := Finset.mem_sdiff.mp hk0
  have hNeed : NeedCorner p root false (.gate k, true) := (Finset.mem_filter.mp hs0).2
  obtain ⟨a, hEq, _⟩ := req_one (v := true) h0 hOp hNeed
  have hMem : ((p.lines k).wires a, true) ∈ reqCorner p root false k := by
    rw [hEq]; exact Finset.mem_singleton_self _
  have hChild := needCorner_child_of_mem_reqCorner hMem
  obtain ⟨j, hj⟩ := gate_of_needCorner_ne h0 hChild
  refine Finset.card_pos.mpr ⟨(.gate j, true), Finset.mem_inter.mpr ⟨hj ▸ hMem, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩, rfl⟩
private theorem flip_b1_req (p : Program signature n g) (root : Wire n g)
    (h1 : cornerValue p true root = true) {k : Fin g} (hk : k ∈ flipB1 p root) :
    reqCorner p root true k ⊆
        req p root k ∩ ((S1 p root).image fun j : Fin g => ((.gate j : Wire n g), false)) ∧
      2 ≤ (reqCorner p root true k).card := by
  classical
  obtain ⟨hk1, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs1, hnb⟩ := Finset.mem_sdiff.mp hk1
  have hNeed : NeedCorner p root true (.gate k, false) := (Finset.mem_filter.mp hs1).2
  obtain ⟨hMem, hCard⟩ := or_false_req_both h1 hnb hOp hNeed
  refine ⟨?_, hCard⟩
  intro key hKey
  refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hKey, ?_⟩
  by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
  · simp only [reqCorner, hg, ite_true] at hKey
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    have hChild := needCorner_child_of_mem_reqCorner (hMem a)
    obtain ⟨j, hj⟩ := gate_of_needCorner_ne h1 hChild
    rw [hj]
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩, ?_⟩
    have hv : cornerValue p true (.gate j) = false :=
      (needCorner_eq_cornerValue h1 (hj ▸ hChild)).symm
    rw [← hj] at hv
    simp [hv]
  · simp [reqCorner, hg] at hKey
private theorem flip_a1_req (p : Program signature n g) (root : Wire n g)
    (h1 : cornerValue p true root = true) {k : Fin g} (hk : k ∈ flipA1 p root) :
    1 ≤ (reqCorner p root true k ∩
        ((S1 p root).image fun j : Fin g => ((.gate j : Wire n g), false))).card := by
  classical
  obtain ⟨hk1, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs1, _⟩ := Finset.mem_sdiff.mp hk1
  have hNeed : NeedCorner p root true (.gate k, false) := (Finset.mem_filter.mp hs1).2
  obtain ⟨a, hEq, _⟩ := req_one (v := false) h1 hOp hNeed
  have hMem : ((p.lines k).wires a, false) ∈ reqCorner p root true k := by
    rw [hEq]; exact Finset.mem_singleton_self _
  have hChild := needCorner_child_of_mem_reqCorner hMem
  obtain ⟨j, hj⟩ := gate_of_needCorner_ne h1 hChild
  refine Finset.card_pos.mpr ⟨(.gate j, false), Finset.mem_inter.mpr ⟨hj ▸ hMem, ?_⟩⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩, rfl⟩
private theorem two_le_card_req_of_not_bad (p : Program signature n g) (root : Wire n g)
    {k : Fin g} (hk : k ∉ badGates p root) : 2 ≤ (req p root k).card := by
  obtain ⟨_, he, hpos, _⟩ := not_bad_structure p root hk
  omega

private theorem needCorner_other_of_reqCorner_card_le_one {p : Program signature n g}
    {root : Wire n g} {k : Fin g} {b : Bool} (hk : k ∉ badGates p root)
    (hsmall : (reqCorner p root b k).card ≤ 1) :
    NeedCorner p root (!b) (.gate k, cornerValue p (!b) (.gate k)) := by
  classical
  by_contra hn
  have he : reqCorner p root (!b) k = ∅ := by simp [reqCorner, hn]
  have hlarge := two_le_card_req_of_not_bad p root hk
  cases b
  · simp only [Bool.not_false] at he
    rw [req, he, Finset.union_empty] at hlarge
    omega
  · simp only [Bool.not_true] at he
    rw [req, he, Finset.empty_union] at hlarge
    omega

private theorem flip_b0_sub (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (_h1 : cornerValue p true root = true) :
    flipB0 p root ⊆ flipB1 p root ∪ flipT0 p root := by
  classical
  intro k hk
  by_cases hT : cornerValue p true (.gate k) = true
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hT⟩)
  · have hF : cornerValue p true (.gate k) = false := Bool.eq_false_iff.mpr hT
    obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hs0, hnb⟩ := Finset.mem_sdiff.mp hk0
    have hNeed0 : NeedCorner p root false (.gate k, true) := (Finset.mem_filter.mp hs0).2
    obtain ⟨_, hEq0, _⟩ := req_one (v := true) h0 hOp hNeed0
    have hNeed1 : NeedCorner p root true (.gate k, false) := by
      simpa only [Bool.not_false, hF] using
        needCorner_other_of_reqCorner_card_le_one (b := false) hnb
          (by rw [hEq0, Finset.card_singleton])
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed1⟩, hnb⟩, hOp⟩)
private theorem flip_a1_sub (p : Program signature n g) (root : Wire n g)
    (_h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    flipA1 p root ⊆ flipA0 p root ∪ flipT1 p root := by
  classical
  intro k hk
  by_cases hT : cornerValue p false (.gate k) = false
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hT⟩)
  · have hTr : cornerValue p false (.gate k) = true := Bool.eq_true_of_not_eq_false hT
    obtain ⟨hk1, hOp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hs1, hnb⟩ := Finset.mem_sdiff.mp hk1
    have hNeed1 : NeedCorner p root true (.gate k, false) := (Finset.mem_filter.mp hs1).2
    obtain ⟨_, hEq1, _⟩ := req_one (v := false) h1 hOp hNeed1
    have hNeed0 : NeedCorner p root false (.gate k, true) := by
      simpa only [Bool.not_true, hTr] using
        needCorner_other_of_reqCorner_card_le_one (b := true) hnb
          (by rw [hEq1, Finset.card_singleton])
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed0⟩, hnb⟩, hOp⟩)
private theorem flip_t0_prop (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ flipT0 p root) :
    NeedCorner p root true (.gate k, true) ∧
      ∃ u v : Wire n g, u ≠ v ∧ reqCorner p root false k = {(u, true)} ∧
        reqCorner p root true k = {(v, true)} := by
  classical
  obtain ⟨hkB0, hV1⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hkB0
  obtain ⟨hs0, hnb⟩ := Finset.mem_sdiff.mp hk0
  have hNeed0 : NeedCorner p root false (.gate k, true) := (Finset.mem_filter.mp hs0).2
  have hReqEq := two_le_card_req_of_not_bad p root hnb
  obtain ⟨a0, hEq0, _⟩ := req_one (v := true) h0 hOp hNeed0
  have hNeed1 : NeedCorner p root true (.gate k, true) := by
    simpa only [Bool.not_false, hV1] using
      needCorner_other_of_reqCorner_card_le_one (b := false) hnb
        (by rw [hEq0, Finset.card_singleton])
  obtain ⟨a1, hEq1, _⟩ := req_one (v := true) h1 hOp hNeed1
  refine ⟨hNeed1, (p.lines k).wires a0, (p.lines k).wires a1, ?_, hEq0, hEq1⟩
  intro heq
  rw [req, hEq0, hEq1, heq, Finset.union_self, Finset.card_singleton] at hReqEq
  omega
private theorem flip_t1_prop (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ flipT1 p root) :
    NeedCorner p root false (.gate k, false) ∧
      ∃ u v : Wire n g, u ≠ v ∧ reqCorner p root true k = {(u, false)} ∧
        reqCorner p root false k = {(v, false)} := by
  classical
  obtain ⟨hkA1, hV0⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1, hOp⟩ := Finset.mem_filter.mp hkA1
  obtain ⟨hs1, hnb⟩ := Finset.mem_sdiff.mp hk1
  have hNeed1 : NeedCorner p root true (.gate k, false) := (Finset.mem_filter.mp hs1).2
  have hReqEq := two_le_card_req_of_not_bad p root hnb
  obtain ⟨a1, hEq1, _⟩ := req_one (v := false) h1 hOp hNeed1
  have hNeed0 : NeedCorner p root false (.gate k, false) := by
    simpa only [Bool.not_true, hV0] using
      needCorner_other_of_reqCorner_card_le_one (b := true) hnb
        (by rw [hEq1, Finset.card_singleton])
  obtain ⟨a0, hEq0, _⟩ := req_one (v := false) h0 hOp hNeed0
  refine ⟨hNeed0, (p.lines k).wires a1, (p.lines k).wires a0, ?_, hEq1, hEq0⟩
  intro heq
  rw [req, hEq0, hEq1, heq, Finset.union_self, Finset.card_singleton] at hReqEq
  omega
private theorem flip_gates_sub (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    flipGates p root ⊆ flipA0 p root ∪ flipB1 p root ∪ flipT0 p root ∪ flipT1 p root := by
  classical
  intro k hk
  obtain ⟨hkU, hnb⟩ := Finset.mem_sdiff.mp hk
  rcases Finset.mem_union.mp hkU with hk0 | hk1
  · have hk0' : k ∈ S0 p root \ badGates p root := Finset.mem_sdiff.mpr ⟨hk0, hnb⟩
    rw [flip_s0_part] at hk0'
    rcases Finset.mem_union.mp hk0' with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hA))
    · rcases Finset.mem_union.mp (flip_b0_sub p root h0 h1 hB) with hB1' | hT0'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hB1'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT0')
  · have hk1' : k ∈ S1 p root \ badGates p root := Finset.mem_sdiff.mpr ⟨hk1, hnb⟩
    rw [flip_s1_part] at hk1'
    rcases Finset.mem_union.mp hk1' with hA | hB
    · rcases Finset.mem_union.mp (flip_a1_sub p root h0 h1 hA) with hA0' | hT1'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hA0'))
      · exact Finset.mem_union_right _ hT1'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hB))
/-- Clean gate classified as a dual `.and` gate. -/
@[expose] def IsDualAND (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .and ∧ NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a dual `.or` gate. -/
@[expose] def IsDualOR (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .or ∧ NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a pure `true`-only `.and` gate. -/
@[expose] def IsPureAND1 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .and ∧ ¬NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a pure `false`-only `.or` gate. -/
@[expose] def IsPureOR0 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .or ∧ NeedCorner p root false (.gate k, false) ∧
    ¬NeedCorner p root true (.gate k, true)
/-- Clean dual gate (`IsDualOR` or `IsDualAND`). -/
@[expose] def IsDual (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  IsDualAND p root k ∨ IsDualOR p root k
/-- A gate outside `badFlip` is neither in `badGates`, `S0`, nor `S1`. -/
theorem not_s0_s1_of_not_badFlip {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badFlip p root) :
    k ∉ badGates p root ∧ ¬NeedCorner p root false (.gate k, true) ∧
      ¬NeedCorner p root true (.gate k, false) := by
  classical
  have hnb : k ∉ badGates p root := fun h => hk (Finset.mem_union_left _ h)
  have hnf : k ∉ flipGates p root := fun h => hk (Finset.mem_union_right _ h)
  have hnu : k ∉ S0 p root ∪ S1 p root := fun h => hnf (Finset.mem_sdiff.mpr ⟨h, hnb⟩)
  exact ⟨hnb, fun h => hnu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
    fun h => hnu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
/-- Every gate outside `badFlip` is `IsDualOR`, `IsDualAND`, `IsPureAND1`, or `IsPureOR0`. -/
theorem four_way_of_not_badFlip {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ badFlip p root) :
    IsDualAND p root k ∨ IsDualOR p root k ∨ IsPureAND1 p root k ∨ IsPureOR0 p root k := by
  classical
  obtain ⟨hnb, hns0, hns1⟩ := not_s0_s1_of_not_badFlip hk
  obtain ⟨hOp, _, hValPos, _⟩ := not_bad_structure p root hnb
  have hNeed0or1 :
      NeedCorner p root false (.gate k, false) ∨ NeedCorner p root true (.gate k, true) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hValPos
    have hNv := (Finset.mem_filter.mp hv).2
    cases v with
    | false =>
      rcases hNv with hf | ht
      · exact Or.inl hf
      · exact (hns1 ht).elim
    | true =>
      rcases hNv with hf | ht
      · exact (hns0 hf).elim
      · exact Or.inr ht
  rcases hOp with hAnd | hOr
  · by_cases hn1 : NeedCorner p root true (.gate k, true)
    · by_cases hn0 : NeedCorner p root false (.gate k, false)
      · exact Or.inl ⟨hAnd, hn0, hn1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hAnd, hn0, hn1⟩))
    · exfalso
      have hn0 : NeedCorner p root false (.gate k, false) := hNeed0or1.elim id fun h => (hn1 h).elim
      obtain ⟨_, hEq0, _⟩ := req_one (v := false) h0 hAnd hn0
      have h := needCorner_other_of_reqCorner_card_le_one (b := false) hnb
        (by rw [hEq0, Finset.card_singleton])
      simp only [Bool.not_false] at h
      cases hb : cornerValue p true (.gate k)
      · rw [hb] at h
        exact hns1 h
      · rw [hb] at h
        exact hn1 h
  · by_cases hn0 : NeedCorner p root false (.gate k, false)
    · by_cases hn1 : NeedCorner p root true (.gate k, true)
      · exact Or.inr (Or.inl ⟨hOr, hn0, hn1⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hOr, hn0, hn1⟩))
    · exfalso
      have hn1 : NeedCorner p root true (.gate k, true) := hNeed0or1.elim (fun h => (hn0 h).elim) id
      obtain ⟨_, hEq1, _⟩ := req_one (v := true) h1 hOr hn1
      have h := needCorner_other_of_reqCorner_card_le_one (b := true) hnb
        (by rw [hEq1, Finset.card_singleton])
      simp only [Bool.not_true] at h
      cases hb : cornerValue p false (.gate k)
      · rw [hb] at h
        exact hn0 h
      · rw [hb] at h
        exact hns0 h
/-- Corner values and requested arguments of a `IsPureAND1` gate. -/
theorem pureAND1_children {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {k : Fin g} (hnb : k ∉ badGates p root)
    (hPure : IsPureAND1 p root k) :
    ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, true) ∈ reqCorner p root true k ∧
      NeedCorner p root true ((p.lines k).wires a, true) := by
  obtain ⟨hMem, _⟩ := and_true_req_both h1 hnb hPure.1 hPure.2.2
  exact fun a => ⟨hMem a, needCorner_child_of_mem_reqCorner (hMem a)⟩
/-- Corner values and requested arguments of a `IsPureOR0` gate. -/
theorem pureOR0_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {k : Fin g} (hnb : k ∉ badGates p root)
    (hPure : IsPureOR0 p root k) :
    ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, false) ∈ reqCorner p root false k ∧
      NeedCorner p root false ((p.lines k).wires a, false) := by
  obtain ⟨hMem, _⟩ := or_false_req_both h0 hnb hPure.1 hPure.2.1
  exact fun a => ⟨hMem a, needCorner_child_of_mem_reqCorner (hMem a)⟩
/-- The `dualChild` of a dual gate is one of its two input wires. -/
private theorem dualChild_is_wire {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = dualChild p k :=
  op_dual_is_wire hOp (.gate k) (p.lines k).wires
/-- The `sideChild` of a dual gate is one of its two input wires. -/
theorem sideChild_is_wire {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = sideChild p k :=
  op_side_is_wire hOp (.gate k) (p.lines k).wires
/-- On a dual gate, `dualChild` and `sideChild` are distinct wires. -/
theorem dualChild_ne_sideChild {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hnb : k ∉ badGates p root) : dualChild p k ≠ sideChild p k :=
  have hS := not_bad_structure p root hnb
  op_dual_ne_side hS.1 (.gate k) (p.lines k).wires hS.2.2.2
/-- `dualChild` of a dual gate strictly precedes `.gate k` in wire number. -/
theorem dualChild_precedes {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    (dualChild p k).toNat < (Wire.gate k : Wire n g).toNat := by
  obtain ⟨a, ha⟩ := dualChild_is_wire hOp
  exact ha ▸ argument_toNat_lt p k a
/-- Corner values and requested argument structure at an `IsDualAND` gate. -/
theorem dualAND_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDual : IsDualAND p root k) :
    dualChild p k ≠ sideChild p k ∧
      reqCorner p root false k = {(dualChild p k, false)} ∧
      (dualChild p k, false) ∈ req p root k ∧
      (dualChild p k, true) ∈ req p root k ∧
      (sideChild p k, true) ∈ req p root k ∧
      NeedCorner p root false (dualChild p k, false) ∧
      NeedCorner p root true (dualChild p k, true) ∧
      NeedCorner p root true (sideChild p k, true) ∧
      cornerValue p false (dualChild p k) = false ∧
      cornerValue p true (dualChild p k) = true ∧
      cornerValue p true (sideChild p k) = true := by
  obtain ⟨hOp, hN0, hN1⟩ := hDual
  have hNe := dualChild_ne_sideChild hnb
  obtain ⟨hMem1, _⟩ := and_true_req_both h1 hnb hOp hN1
  have hMemD1 : (dualChild p k, true) ∈ reqCorner p root true k := by
    obtain ⟨a, ha⟩ := dualChild_is_wire (Or.inl hOp)
    exact ha ▸ hMem1 a
  have hMemS1 : (sideChild p k, true) ∈ reqCorner p root true k := by
    obtain ⟨a, ha⟩ := sideChild_is_wire (Or.inl hOp)
    exact ha ▸ hMem1 a
  have hEq0 : reqCorner p root false k = {(dualChild p k, false)} := by
    have hVal : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hN0).symm
    have hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := hVal.symm ▸ hN0
    have hCorner := hVal
    rw [cornerValue_gate] at hCorner
    simp only [reqCorner, hg, ite_true, cornerArguments]
    exact op_and_false_dual hOp (.gate k) (p.lines k).wires hCorner
  have hMemD0 : (dualChild p k, false) ∈ reqCorner p root false k := by
    rw [hEq0]; exact Finset.mem_singleton_self _
  have hnD0 := needCorner_child_of_mem_reqCorner hMemD0
  have hnD1 := needCorner_child_of_mem_reqCorner hMemD1
  have hnS1 := needCorner_child_of_mem_reqCorner hMemS1
  exact ⟨hNe, hEq0, Finset.mem_union_left _ hMemD0, Finset.mem_union_right _ hMemD1,
    Finset.mem_union_right _ hMemS1, hnD0, hnD1, hnS1,
    (needCorner_eq_cornerValue h0 hnD0).symm, (needCorner_eq_cornerValue h1 hnD1).symm,
    (needCorner_eq_cornerValue h1 hnS1).symm⟩
/-- Corner values and requested argument structure at an `IsDualOR` gate. -/
theorem dualOR_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDual : IsDualOR p root k) :
    dualChild p k ≠ sideChild p k ∧
      reqCorner p root true k = {(dualChild p k, true)} ∧
      (dualChild p k, true) ∈ req p root k ∧
      (dualChild p k, false) ∈ req p root k ∧
      (sideChild p k, false) ∈ req p root k ∧
      NeedCorner p root true (dualChild p k, true) ∧
      NeedCorner p root false (dualChild p k, false) ∧
      NeedCorner p root false (sideChild p k, false) ∧
      cornerValue p true (dualChild p k) = true ∧
      cornerValue p false (dualChild p k) = false ∧
      cornerValue p false (sideChild p k) = false := by
  obtain ⟨hOp, hN0, hN1⟩ := hDual
  have hNe := dualChild_ne_sideChild hnb
  obtain ⟨hMem0, _⟩ := or_false_req_both h0 hnb hOp hN0
  have hMemD0 : (dualChild p k, false) ∈ reqCorner p root false k := by
    obtain ⟨a, ha⟩ := dualChild_is_wire (Or.inr hOp)
    exact ha ▸ hMem0 a
  have hMemS0 : (sideChild p k, false) ∈ reqCorner p root false k := by
    obtain ⟨a, ha⟩ := sideChild_is_wire (Or.inr hOp)
    exact ha ▸ hMem0 a
  have hEq1 : reqCorner p root true k = {(dualChild p k, true)} := by
    have hVal : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hN1).symm
    have hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := hVal.symm ▸ hN1
    have hCorner := hVal
    rw [cornerValue_gate] at hCorner
    simp only [reqCorner, hg, ite_true, cornerArguments]
    exact op_or_true_dual hOp (.gate k) (p.lines k).wires hCorner
  have hMemD1 : (dualChild p k, true) ∈ reqCorner p root true k := by
    rw [hEq1]; exact Finset.mem_singleton_self _
  have hnD1 := needCorner_child_of_mem_reqCorner hMemD1
  have hnD0 := needCorner_child_of_mem_reqCorner hMemD0
  have hnS0 := needCorner_child_of_mem_reqCorner hMemS0
  exact ⟨hNe, hEq1, Finset.mem_union_right _ hMemD1, Finset.mem_union_left _ hMemD0,
    Finset.mem_union_left _ hMemS0, hnD1, hnD0, hnS0,
    (needCorner_eq_cornerValue h1 hnD1).symm, (needCorner_eq_cornerValue h0 hnD0).symm,
    (needCorner_eq_cornerValue h0 hnS0).symm⟩
/-- Gates requested at `false` by the false corner and evaluating to `false` at the true corner. -/
@[expose] noncomputable def Z1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    NeedCorner p root false (.gate k, false) ∧ cornerValue p true (.gate k) = false
/-- Gates requested at `true` by the true corner and evaluating to `true` at the false corner. -/
@[expose] noncomputable def Z0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    NeedCorner p root true (.gate k, true) ∧ cornerValue p false (.gate k) = true
/-- Dual `.or` gates whose side child is `false` on the `true`-corner. -/
private noncomputable def badSideOR (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    IsDualOR p root k ∧ k ∉ badFlip p root ∧ cornerValue p true (sideChild p k) = false
/-- Dual `.and` gates whose side child is `true` on the `false`-corner. -/
private noncomputable def badSideAND (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    IsDualAND p root k ∧ k ∉ badFlip p root ∧ cornerValue p false (sideChild p k) = true
/-- Union of `badFlip`, `badSideOR`, and `badSideAND`. -/
noncomputable def otherBad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  badFlip p root ∪ badSideOR p root ∪ badSideAND p root
/-- Dual gates outside `otherBad`. -/
@[expose] noncomputable def goodDual (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (Finset.univ.filter (IsDual p root)) \ otherBad p root
/-- Anomaly gates in `otherBad` preserving standard `(false, true)` corner values. -/
@[expose] noncomputable def dualOtherBad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (otherBad p root).filter fun j =>
    cornerValue p false (.gate j) = false ∧ cornerValue p true (.gate j) = true
private noncomputable def badDual (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (badGates p root).filter fun j =>
    cornerValue p false (.gate j) = false ∧ cornerValue p true (.gate j) = true

private def gateState (v : Bool) (k : Fin g) : Wire n g × Bool := (.gate k, v)

private theorem gateState_injective (v : Bool) :
    Function.Injective (gateState (n := n) (g := g) v) := by
  intro i j h
  have he := congrArg Prod.fst h
  cases he
  rfl

private theorem reqCorner_subset_req (p : Program signature n g) (root : Wire n g)
    (b : Bool) (k : Fin g) : reqCorner p root b k ⊆ req p root k := by
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

private theorem card_reqCorner_le (p : Program signature n g) (root : Wire n g)
    (b : Bool) (k : Fin g) : (reqCorner p root b k).card ≤ 2 := by
  classical
  unfold reqCorner
  split
  · exact card_argumentStates_le ..
  · simp

private theorem card_children_le_of_requests (p : Program signature n g) (root : Wire n g)
    (b v : Bool) (children parents : Finset (Fin g))
    (h : ∀ j ∈ children, ∃ k ∈ parents, gateState v j ∈ reqCorner p root b k) :
    children.card ≤ 2 * parents.card := by
  classical
  have hsub : (children.image (gateState v)) ⊆ parents.biUnion (reqCorner p root b) := by
    rintro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, hk, hreq⟩ := h j hj
    exact Finset.mem_biUnion.mpr ⟨k, hk, hreq⟩
  calc children.card = (children.image (gateState (n := n) v)).card :=
      (Finset.card_image_of_injective _ (gateState_injective v)).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ parents, (reqCorner p root b k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ parents, 2 := Finset.sum_le_sum fun k _ => card_reqCorner_le p root b k
    _ = _ := by simp [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Add one opposite-corner request for each extra gate whose chosen edge is fresh. -/
private theorem sum_requests_add_card_le (p : Program signature n g) (root : Wire n g)
    (b : Bool) (V U : Finset (Fin g)) (S : Finset (Wire n g × Bool))
    (hU : ∀ j ∈ U, gateState (!b) j ∈ S ∧ ∃ k : Fin g,
      gateState (!b) j ∈ reqCorner p root (!b) k ∧
        (k ∈ V → gateState (!b) j ∉ reqCorner p root b k)) :
    (∑ k ∈ V, (reqCorner p root b k ∩ S).card) + U.card ≤
      ∑ k : Fin g, (req p root k ∩ S).card := by
  classical
  choose parent hp hsep using fun j hj => (hU j hj).2
  let E := V.sigma fun k => reqCorner p root b k ∩ S
  let all := (Finset.univ : Finset (Fin g)).sigma fun k => req p root k ∩ S
  let extra (j : U) : Sigma (fun _ : Fin g => Wire n g × Bool) :=
    ⟨parent j.val j.property, gateState (!b) j.val⟩
  let E' := U.attach.image extra
  have hE : E ⊆ all := by
    rintro ⟨k, q⟩ hq
    obtain ⟨_, hq⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hq, hS⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨reqCorner_subset_req p root b k hq, hS⟩⟩
  have hE' : E' ⊆ all := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact reqCorner_subset_req p root (!b) _ (hp j.val j.property)
    · exact (hU j.val j.property).1
  have hdis : Disjoint E E' := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hV, hreq⟩ := Finset.mem_sigma.mp hq
    exact hsep j.val j.property hV (Finset.mem_inter.mp hreq).1
  have hinj : Function.Injective extra := fun i j h =>
    Subtype.ext (gateState_injective (!b) (congrArg Sigma.snd h))
  have hcard := Finset.card_le_card (Finset.union_subset hE hE')
  rw [Finset.card_union_of_disjoint hdis] at hcard
  simpa only [E, E', all, Finset.card_sigma, Finset.card_image_of_injective _ hinj,
    Finset.card_attach] using hcard

private theorem card_flip_charge (p : Program signature n g) (root : Wire n g)
    (b : Bool) (S A B T Z : Finset (Fin g)) (hPart : S \ badGates p root = A ∪ B)
    (hDisj : Disjoint A B) (hTS : T ⊆ S)
    (hTNeed : ∀ j ∈ T, NeedCorner p root (!b) (gateState (!b) j))
    (hA : ∀ k ∈ A, 2 ≤ (reqCorner p root b k ∩ S.image (gateState (!b))).card)
    (hB : ∀ k ∈ B, 1 ≤ (reqCorner p root b k ∩ S.image (gateState (!b))).card)
    (hNo : ∀ k ∈ B, ∀ {j : Fin g}, gateState (!b) j ∈ reqCorner p root (!b) k →
      gateState (!b) j ∉ reqCorner p root b k)
    (hZ : ∀ k ∈ A, ∀ {j : Fin g}, gateState (!b) j ∈ reqCorner p root (!b) k → k ∈ Z) :
    A.card ≤ (S ∩ badGates p root).card + sharedBool p root (!b) ∧
      A.card + T.card ≤ (S ∩ badGates p root).card + sharedBool p root (!b) +
        2 * (A ∩ Z).card := by
  classical
  let stamp := gateState (n := n) (g := g) (!b)
  let states := S.image stamp
  let R := T.filter fun j => stamp j = (root, true)
  let chosen := T.filter fun j => ∃ k ∈ A, stamp j ∈ reqCorner p root (!b) k
  let U := (T \ R) \ chosen
  have hU (j : Fin g) (hj : j ∈ U) :
      stamp j ∈ states ∧ ∃ k, stamp j ∈ reqCorner p root (!b) k ∧
        (k ∈ S \ badGates p root → stamp j ∉ reqCorner p root b k) := by
    obtain ⟨hjR, hjC⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjT, hjNotRoot⟩ := Finset.mem_sdiff.mp hjR
    have hne : stamp j ≠ (root, true) := fun he =>
      hjNotRoot (Finset.mem_filter.mpr ⟨hjT, he⟩)
    obtain ⟨k, hk⟩ := needCorner_parent_of_ne (hTNeed j hjT) hne
    refine ⟨Finset.mem_image.mpr ⟨j, hTS hjT, rfl⟩, k, hk, ?_⟩
    intro hkV
    rw [hPart] at hkV
    rcases Finset.mem_union.mp hkV with hkA | hkB
    · exact (hjC (Finset.mem_filter.mpr ⟨hjT, k, hkA, hk⟩)).elim
    · exact hNo k hkB hk
  have hEdge := sum_requests_add_card_le p root b (S \ badGates p root) U states hU
  have hLower : 2 * A.card + B.card ≤
      ∑ k ∈ S \ badGates p root, (reqCorner p root b k ∩ states).card := by
    rw [hPart, Finset.sum_union hDisj]
    calc
      _ = (∑ _k ∈ A, (2 : ℕ)) + ∑ _k ∈ B, (1 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum hA) (Finset.sum_le_sum hB)
  have hBudget := sum_card_inter_req_le_allArgs_bool p root (!b) Finset.univ states
    (fun q hq => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq; rfl)
  have hRoot : R.image stamp ⊆ states \ allArgs p root := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hjT, he⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, hTS hjT, rfl⟩,
      he.symm ▸ root_notMem_allArgs p root⟩
  have hR := Finset.card_le_card hRoot
  rw [Finset.card_image_of_injective _ (gateState_injective (!b))] at hR
  have hsplit := Finset.card_inter_add_card_sdiff states (allArgs p root)
  rw [Finset.inter_comm] at hsplit
  have hs : states.card = S.card := Finset.card_image_of_injective _ (gateState_injective (!b))
  have hClean : (S \ badGates p root).card = A.card + B.card := by
    rw [hPart, Finset.card_union_of_disjoint hDisj]
  have hS := Finset.card_inter_add_card_sdiff S (badGates p root)
  have hChosen : chosen.card ≤ 2 * (A ∩ Z).card := by
    apply card_children_le_of_requests p root (!b) (!b) chosen _
    intro j hj
    obtain ⟨_, k, hk, hReq⟩ := Finset.mem_filter.mp hj
    exact ⟨k, Finset.mem_inter.mpr ⟨hk, hZ k hk hReq⟩, hReq⟩
  have hSplit1 := Finset.card_sdiff_add_card_inter T R
  have hSplit2 := Finset.card_sdiff_add_card_inter (T \ R) chosen
  have hRle : (T ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  have hCle : ((T \ R) ∩ chosen).card ≤ chosen.card :=
    Finset.card_le_card Finset.inter_subset_right
  change U.card + ((T \ R) ∩ chosen).card = (T \ R).card at hSplit2
  exact ⟨by omega, by omega⟩

private theorem card_flipA0_and_flipT0_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (flipA0 p root).card ≤ (S0 p root ∩ badGates p root).card + sharedBool p root true ∧
      (flipA0 p root).card + (flipT0 p root).card ≤
        (S0 p root ∩ badGates p root).card + sharedBool p root true +
          2 * (flipA0 p root ∩ Z0 p root).card := by
  classical
  refine card_flip_charge p root false (S0 p root) (flipA0 p root) (flipB0 p root)
    (flipT0 p root) (Z0 p root) (flip_s0_part p root) (flip_disj0 p root) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
  · exact fun _ hj => (flip_t0_prop p root h0 h1 hj).1
  · intro k hk
    obtain ⟨hsub, hcard⟩ := flip_a0_req p root h0 hk
    change 2 ≤ (reqCorner p root false k ∩
      (S0 p root).image (fun i => ((.gate i : Wire n g), true))).card
    rw [Finset.inter_eq_left.mpr (hsub.trans Finset.inter_subset_right)]
    exact hcard
  · exact fun k hk => flip_b0_req p root h0 hk
  · intro k hk j hMemTrue hMemFalse
    change ((.gate j : Wire n g), true) ∈ reqCorner p root true k at hMemTrue
    have hOp : (p.lines k).op = .or := (Finset.mem_filter.mp hk).2
    have hVal : cornerValue p true (.gate k) = true := by
      by_contra hNot
      have hv : cornerValue p true (.gate k) = false := Bool.eq_false_iff.mpr hNot
      rw [cornerValue_gate] at hv
      have hAll := (op_eval_all (v := false) hOp (p.lines k).wires (cornerValue p true) hv).1
      by_cases hg : NeedCorner p root true (.gate k, cornerValue p true (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hMemTrue
        obtain ⟨a, _, he⟩ := Finset.mem_image.mp hMemTrue
        have htf : cornerValue p true ((p.lines k).wires a) = true := congrArg Prod.snd he
        rw [hAll a] at htf; cases htf
      · simp [reqCorner, hg] at hMemTrue
    have hT : k ∈ flipT0 p root := Finset.mem_filter.mpr ⟨hk, hVal⟩
    obtain ⟨_, u, v, huv, hEq0, hEq1⟩ := flip_t0_prop p root h0 h1 hT
    rw [hEq0, Finset.mem_singleton] at hMemFalse
    rw [hEq1, Finset.mem_singleton] at hMemTrue
    exact huv ((congrArg Prod.fst hMemFalse).symm.trans (congrArg Prod.fst hMemTrue))
  · intro k hk j hm
    change ((.gate j : Wire n g), true) ∈ reqCorner p root true k at hm
    have hkNeed := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1).2
    have hv0 : cornerValue p false (.gate k) = true :=
      (needCorner_eq_cornerValue h0 hkNeed).symm
    have hop : (p.lines k).op = .and := (Finset.mem_filter.mp hk).2
    have hn : NeedCorner p root true (.gate k, cornerValue p true (.gate k)) := by
      by_contra hNo
      simp [reqCorner, hNo] at hm
    have hv1 : cornerValue p true (.gate k) = true := by
      by_contra hNot
      have hf : cornerValue p true (.gate k) = false := Bool.eq_false_iff.mpr hNot
      obtain ⟨_, he, _⟩ := req_one (v := false) h1 hop (by simpa only [hf] using hn)
      rw [he, Finset.mem_singleton] at hm
      have hf := congrArg Prod.snd hm
      cases hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hv1] using hn, hv0⟩

private theorem card_flipA0_add_flipT0_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (flipA0 p root).card + (flipT0 p root).card ≤
      3 * (S0 p root ∩ badGates p root).card + 3 * sharedBool p root true := by
  obtain ⟨hA0, hAT0⟩ := card_flipA0_and_flipT0_tight p root h0 h1
  have hA0Z0_leA0 : (flipA0 p root ∩ Z0 p root).card ≤ (flipA0 p root).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

private theorem card_flipB1_and_flipT1_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (flipB1 p root).card ≤ (S1 p root ∩ badGates p root).card + sharedBool p root false ∧
      (flipB1 p root).card + (flipT1 p root).card ≤
        (S1 p root ∩ badGates p root).card + sharedBool p root false +
          2 * (flipB1 p root ∩ Z1 p root).card := by
  classical
  refine card_flip_charge p root true (S1 p root) (flipB1 p root) (flipA1 p root)
    (flipT1 p root) (Z1 p root) (by rw [flip_s1_part, Finset.union_comm])
    (flip_disj1 p root).symm ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
  · exact fun _ hj => (flip_t1_prop p root h0 h1 hj).1
  · intro k hk
    obtain ⟨hsub, hcard⟩ := flip_b1_req p root h1 hk
    change 2 ≤ (reqCorner p root true k ∩
      (S1 p root).image (fun i => ((.gate i : Wire n g), false))).card
    rw [Finset.inter_eq_left.mpr (hsub.trans Finset.inter_subset_right)]
    exact hcard
  · exact fun k hk => flip_a1_req p root h1 hk
  · intro k hk j hMemFalse hMemTrue
    change ((.gate j : Wire n g), false) ∈ reqCorner p root false k at hMemFalse
    have hOp : (p.lines k).op = .and := (Finset.mem_filter.mp hk).2
    have hVal : cornerValue p false (.gate k) = false := by
      by_contra hNot
      have hv : cornerValue p false (.gate k) = true := Bool.eq_true_of_not_eq_false hNot
      rw [cornerValue_gate] at hv
      have hAll := (op_eval_all (v := true) hOp (p.lines k).wires (cornerValue p false) hv).1
      by_cases hg : NeedCorner p root false (.gate k, cornerValue p false (.gate k))
      · simp only [reqCorner, hg, ite_true, cornerArguments] at hMemFalse
        obtain ⟨a, _, he⟩ := Finset.mem_image.mp hMemFalse
        have htf : cornerValue p false ((p.lines k).wires a) = false := congrArg Prod.snd he
        rw [hAll a] at htf; cases htf
      · simp [reqCorner, hg] at hMemFalse
    have hT : k ∈ flipT1 p root := Finset.mem_filter.mpr ⟨hk, hVal⟩
    obtain ⟨_, u, v, huv, hEq1, hEq0⟩ := flip_t1_prop p root h0 h1 hT
    rw [hEq1, Finset.mem_singleton] at hMemTrue
    rw [hEq0, Finset.mem_singleton] at hMemFalse
    exact huv ((congrArg Prod.fst hMemTrue).symm.trans (congrArg Prod.fst hMemFalse))
  · intro k hk j hm
    change ((.gate j : Wire n g), false) ∈ reqCorner p root false k at hm
    have hkNeed := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1).2
    have hv1 : cornerValue p true (.gate k) = false :=
      (needCorner_eq_cornerValue h1 hkNeed).symm
    have hop : (p.lines k).op = .or := (Finset.mem_filter.mp hk).2
    have hn : NeedCorner p root false (.gate k, cornerValue p false (.gate k)) := by
      by_contra hNo
      simp [reqCorner, hNo] at hm
    have hv0 : cornerValue p false (.gate k) = false := by
      by_contra hNot
      have ht : cornerValue p false (.gate k) = true := Bool.eq_true_of_not_eq_false hNot
      obtain ⟨_, he, _⟩ := req_one (v := true) h0 hop (by simpa only [ht] using hn)
      rw [he, Finset.mem_singleton] at hm
      have hf := congrArg Prod.snd hm
      cases hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hv0] using hn, hv1⟩

private theorem card_flipB1_add_flipT1_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (flipB1 p root).card + (flipT1 p root).card ≤
      3 * (S1 p root ∩ badGates p root).card + 3 * sharedBool p root false := by
  obtain ⟨hB1, hBT1⟩ := card_flipB1_and_flipT1_tight p root h0 h1
  have hB1Z1_leB1 : (flipB1 p root ∩ Z1 p root).card ≤ (flipB1 p root).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

private theorem card_cover_sdiff_union {ι : Type*} [DecidableEq ι] (S A B : Finset ι) :
    S.card ≤ (S \ (A ∪ B)).card + (S ∩ A).card + B.card := by
  have hsplit := Finset.card_sdiff_add_card_inter S (A ∪ B)
  rw [Finset.inter_union_distrib_left] at hsplit
  have hUnion := Finset.card_union_le (S ∩ A) (S ∩ B)
  have hInter : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  omega

private theorem card_side_charge (p : Program signature n g) (root : Wire n g) (v : Bool)
    (S A T Z Side : Finset (Fin g))
    (hAT : A.card + T.card ≤ (S ∩ badGates p root).card + sharedBool p root v + 2 * (A ∩ Z).card)
    (hZ : ∀ k ∈ Z \ (badGates p root ∪ T),
      2 ≤ (req p root k ∩ Z.image (gateState v)).card)
    (hSide : ∀ k ∈ Side, 1 ≤ (req p root k ∩ Z.image (gateState v)).card)
    (hDisj : Disjoint (Z \ (badGates p root ∪ T)) Side)
    (hAZ : A ∩ Z ⊆ Z \ (badGates p root ∪ T)) (hT : T ⊆ flipGates p root) :
    Side.card ≤ (Z ∩ badGates p root).card + (S ∩ badGates p root).card +
      2 * sharedBool p root v ∧
      Z.card ≤ 2 * (badFlip p root).card + shared p root := by
  let D := Z \ (badGates p root ∪ T)
  let ledger := Z.image (gateState (n := n) v)
  have hc : ledger.card = Z.card := Finset.card_image_of_injective _ (gateState_injective v)
  have hBudget := sum_card_inter_req_le_bool p root v (D ∪ Side) ledger
    (fun s hs => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl)
  have hLower : 2 * D.card + Side.card ≤ ∑ k ∈ D ∪ Side, (req p root k ∩ ledger).card := by
    rw [Finset.sum_union hDisj]
    calc
      _ = (∑ _k ∈ D, (2 : ℕ)) + ∑ _k ∈ Side, (1 : ℕ) := by
        simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum hZ) (Finset.sum_le_sum hSide)
  have hCover : Z.card ≤ D.card + (Z ∩ badGates p root).card + T.card :=
    card_cover_sdiff_union Z (badGates p root) T
  have hC : (A ∩ Z).card ≤ D.card := Finset.card_le_card hAZ
  have hA : (A ∩ Z).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hDisjoint : Disjoint (Z ∩ badGates p root) T := by
    refine Finset.disjoint_left.mpr fun k hk hkT => ?_
    exact (Finset.mem_sdiff.mp (hT hkT)).2 (Finset.mem_inter.mp hk).2
  have hSub : (Z ∩ badGates p root) ∪ T ⊆ badFlip p root :=
    Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
      (hT.trans Finset.subset_union_right)
  have hBad := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisjoint] at hBad
  have hShared : sharedBool p root v ≤ shared p root := by
    have hh := sharedBool_add p root
    cases v <;> omega
  exact ⟨by omega, by omega⟩

private theorem sideAND_charge_bounds (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badSideAND p root).card ≤
      (Z0 p root ∩ badGates p root).card + (S0 p root ∩ badGates p root).card +
        2 * sharedBool p root true ∧
      (Z0 p root).card ≤ 2 * (badFlip p root).card + shared p root := by
  classical
  let Bad := badGates p root
  let s0 := S0 p root
  let A0 := flipA0 p root
  let B0 := flipB0 p root
  let T0 := flipT0 p root
  have hAT0 := (card_flipA0_and_flipT0_tight p root h0 h1).2
  -- Step C: joint `badSideAND` / `badSideOR` bounds
  let z0 := Z0 p root
  let z0Diff := z0 \ (Bad ∪ T0)
  let z0T := z0.image fun j : Fin g => ((.gate j : Wire n g), true)
  have hZ0_diff_req : ∀ k ∈ z0Diff, 2 ≤ (req p root k ∩ z0T).card := by
    intro k hk
    obtain ⟨hkZ, hkN⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hN1, hV0⟩ := (Finset.mem_filter.mp hkZ).2
    have hnb : k ∉ Bad := fun h => hkN (Finset.mem_union_left _ h)
    have hnT0 : k ∉ T0 := fun h => hkN (Finset.mem_union_right _ h)
    have hStr := not_bad_structure p root hnb
    have hOpAnd : (p.lines k).op = .and := by
      rcases hStr.1 with hAnd | hOr
      · exact hAnd
      · exfalso
        obtain ⟨_, hEq1, _⟩ := req_one (v := true) h1 hOr hN1
        have hNeed0 : NeedCorner p root false (.gate k, true) := by
          simpa only [Bool.not_true, hV0] using
            needCorner_other_of_reqCorner_card_le_one (b := true) hnb
              (by rw [hEq1, Finset.card_singleton])
        have hkB0 : k ∈ B0 := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed0⟩, hnb⟩, hOr⟩
        have hkV1 : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hN1).symm
        exact hnT0 (Finset.mem_filter.mpr ⟨hkB0, hkV1⟩)
    obtain ⟨hMem, _⟩ := and_true_req_both h1 hnb hOpAnd hN1
    have hV0Inputs : ∀ a : Fin (signature.Arity (p.lines k).op),
        cornerValue p false ((p.lines k).wires a) = true := by
      have hCorner := hV0
      rw [cornerValue_gate] at hCorner
      exact (op_eval_all (v := true) hOpAnd (p.lines k).wires (cornerValue p false) hCorner).1
    apply two_le_card_of_argument_mem (v := true) hnb (Or.inl hOpAnd)
    intro a
    refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (hMem a), ?_⟩
    have hV0a := hV0Inputs a
    cases hw : (p.lines k).wires a with
    | input i => rw [hw, cornerValue_input] at hV0a; cases hV0a
    | gate j =>
      have hChild := needCorner_child_of_mem_reqCorner (hMem a)
      rw [hw] at hChild hV0a
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hChild, hV0a⟩, rfl⟩
  have hBadSideAND_req : ∀ k ∈ badSideAND p root, 1 ≤ (req p root k ∩ z0T).card := by
    intro k hk
    obtain ⟨hDual, hnbF, hV0⟩ := (Finset.mem_filter.mp hk).2
    have hnb := (not_s0_s1_of_not_badFlip hnbF).1
    have hChild := dualAND_children h0 h1 hnb hDual
    have hMem := hChild.2.2.2.2.1
    have hNeed := hChild.2.2.2.2.2.2.2.1
    cases hs : sideChild p k with
    | input i => rw [hs, cornerValue_input] at hV0; cases hV0
    | gate j =>
      rw [hs] at hMem hNeed hV0
      exact Finset.card_pos.mpr ⟨(.gate j, true), Finset.mem_inter.mpr
        ⟨hMem,
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed, hV0⟩, rfl⟩⟩⟩
  have hDisjZ0AND : Disjoint z0Diff (badSideAND p root) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hV0T : cornerValue p false (.gate k) = true :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk1).1).2.2
    have hN0F : NeedCorner p root false (.gate k, false) := (Finset.mem_filter.mp hk2).2.1.2.1
    have hV0F : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hN0F).symm
    rw [hV0T] at hV0F; cases hV0F
  have hA0Z0_sub : A0 ∩ z0 ⊆ z0Diff := by
    intro k hk
    obtain ⟨hkA, hkZ⟩ := Finset.mem_inter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hkZ, fun hU => ?_⟩
    rcases Finset.mem_union.mp hU with hB | hT
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkA).1).2 hB
    · have hAnd : (p.lines k).op = .and := (Finset.mem_filter.mp hkA).2
      have hOr : (p.lines k).op = .or := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      rw [hAnd] at hOr; cases hOr
  refine card_side_charge p root true s0 A0 T0 z0 (badSideAND p root)
    hAT0 hZ0_diff_req hBadSideAND_req hDisjZ0AND hA0Z0_sub ?_
  intro j hj
  obtain ⟨hs, hnb⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hs, hnb⟩

private theorem sideOR_charge_bounds (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badSideOR p root).card ≤
      (Z1 p root ∩ badGates p root).card + (S1 p root ∩ badGates p root).card +
        2 * sharedBool p root false ∧
      (Z1 p root).card ≤ 2 * (badFlip p root).card + shared p root := by
  classical
  let Bad := badGates p root
  let s1 := S1 p root
  let A1 := flipA1 p root
  let B1 := flipB1 p root
  let T1 := flipT1 p root
  have hBT1 := (card_flipB1_and_flipT1_tight p root h0 h1).2
  -- Symmetric bound for `badSideOR`
  let z1 := Z1 p root
  let z1Diff := z1 \ (Bad ∪ T1)
  let z1F := z1.image fun j : Fin g => ((.gate j : Wire n g), false)
  have hZ1_diff_req : ∀ k ∈ z1Diff, 2 ≤ (req p root k ∩ z1F).card := by
    intro k hk
    obtain ⟨hkZ, hkN⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hN0, hV1⟩ := (Finset.mem_filter.mp hkZ).2
    have hnb : k ∉ Bad := fun h => hkN (Finset.mem_union_left _ h)
    have hnT1 : k ∉ T1 := fun h => hkN (Finset.mem_union_right _ h)
    have hStr := not_bad_structure p root hnb
    have hOpOr : (p.lines k).op = .or := by
      rcases hStr.1 with hAnd | hOr
      · exfalso
        obtain ⟨_, hEq0, _⟩ := req_one (v := false) h0 hAnd hN0
        have hNeed1 : NeedCorner p root true (.gate k, false) := by
          simpa only [Bool.not_false, hV1] using
            needCorner_other_of_reqCorner_card_le_one (b := false) hnb
              (by rw [hEq0, Finset.card_singleton])
        have hkA1 : k ∈ A1 := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed1⟩, hnb⟩, hAnd⟩
        have hkV0 : cornerValue p false (.gate k) = false := (needCorner_eq_cornerValue h0 hN0).symm
        exact hnT1 (Finset.mem_filter.mpr ⟨hkA1, hkV0⟩)
      · exact hOr
    obtain ⟨hMem, _⟩ := or_false_req_both h0 hnb hOpOr hN0
    have hV1Inputs : ∀ a : Fin (signature.Arity (p.lines k).op),
        cornerValue p true ((p.lines k).wires a) = false := by
      have hCorner := hV1
      rw [cornerValue_gate] at hCorner
      exact (op_eval_all (v := false) hOpOr (p.lines k).wires (cornerValue p true) hCorner).1
    apply two_le_card_of_argument_mem (v := false) hnb (Or.inr hOpOr)
    intro a
    refine Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (hMem a), ?_⟩
    have hV1a := hV1Inputs a
    cases hw : (p.lines k).wires a with
    | input i => rw [hw, cornerValue_input] at hV1a; cases hV1a
    | gate j =>
      have hChild := needCorner_child_of_mem_reqCorner (hMem a)
      rw [hw] at hChild hV1a
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hChild, hV1a⟩, rfl⟩
  have hBadSideOR_req : ∀ k ∈ badSideOR p root, 1 ≤ (req p root k ∩ z1F).card := by
    intro k hk
    obtain ⟨hDual, hnbF, hV1⟩ := (Finset.mem_filter.mp hk).2
    have hnb := (not_s0_s1_of_not_badFlip hnbF).1
    have hChild := dualOR_children h0 h1 hnb hDual
    have hMem := hChild.2.2.2.2.1
    have hNeed := hChild.2.2.2.2.2.2.2.1
    cases hs : sideChild p k with
    | input i => rw [hs, cornerValue_input] at hV1; cases hV1
    | gate j =>
      rw [hs] at hMem hNeed hV1
      exact Finset.card_pos.mpr ⟨(.gate j, false), Finset.mem_inter.mpr
        ⟨hMem,
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed, hV1⟩, rfl⟩⟩⟩
  have hDisjZ1OR : Disjoint z1Diff (badSideOR p root) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hV1F : cornerValue p true (.gate k) = false :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk1).1).2.2
    have hN1T : NeedCorner p root true (.gate k, true) := (Finset.mem_filter.mp hk2).2.1.2.2
    have hV1T : cornerValue p true (.gate k) = true := (needCorner_eq_cornerValue h1 hN1T).symm
    rw [hV1F] at hV1T; cases hV1T
  have hB1Z1_sub : B1 ∩ z1 ⊆ z1Diff := by
    intro k hk
    obtain ⟨hkB, hkZ⟩ := Finset.mem_inter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hkZ, fun hU => ?_⟩
    rcases Finset.mem_union.mp hU with hB | hT
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkB).1).2 hB
    · have hOr : (p.lines k).op = .or := (Finset.mem_filter.mp hkB).2
      have hAnd : (p.lines k).op = .and := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      rw [hOr] at hAnd; cases hAnd
  refine card_side_charge p root false s1 B1 T1 z1 (badSideOR p root)
    hBT1 hZ1_diff_req hBadSideOR_req hDisjZ1OR hB1Z1_sub ?_
  intro j hj
  obtain ⟨hs, hnb⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hs, hnb⟩

/-- Bound on `Z0` in terms of flipped gates and shared requests. -/
theorem card_Z0_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Z0 p root).card ≤ 2 * (badFlip p root).card + shared p root :=
  (sideAND_charge_bounds p root h0 h1).2

/-- Bound on `Z1` in terms of flipped gates and shared requests. -/
theorem card_Z1_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Z1 p root).card ≤ 2 * (badFlip p root).card + shared p root :=
  (sideOR_charge_bounds p root h0 h1).2

private theorem card_badDual_add_Z1_add_S0_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) :
    (badDual p root).card + (Z1 p root ∩ badGates p root).card +
        (S0 p root ∩ badGates p root).card ≤ (badGates p root).card := by
  classical
  have hDisjBad0 : Disjoint (badDual p root) (Z1 p root ∩ badGates p root) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hT := (Finset.mem_filter.mp hj1).2.2
    have hF := (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2.2
    rw [hT] at hF; cases hF
  have hDisjBad1 :
      Disjoint (badDual p root ∪ (Z1 p root ∩ badGates p root))
        (S0 p root ∩ badGates p root) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hS0 : cornerValue p false (.gate j) = true :=
      (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2).symm
    have hF : cornerValue p false (.gate j) = false := by
      rcases Finset.mem_union.mp hj1 with hd | hz
      · exact (Finset.mem_filter.mp hd).2.1
      · exact
          (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2.1).symm
    rw [hS0] at hF; cases hF
  have hSub : badDual p root ∪ (Z1 p root ∩ badGates p root) ∪ (S0 p root ∩ badGates p root) ⊆
      badGates p root := by
    refine Finset.union_subset (Finset.union_subset ?_ Finset.inter_subset_right)
      Finset.inter_subset_right
    exact Finset.filter_subset _ _
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisjBad1, Finset.card_union_of_disjoint hDisjBad0] at hCard
  exact hCard

private theorem card_Z0_add_S1_le (p : Program signature n g) (root : Wire n g)
    (h1 : cornerValue p true root = true) :
    (Z0 p root ∩ badGates p root).card + (S1 p root ∩ badGates p root).card ≤
      (badGates p root).card := by
  classical
  have hDisj : Disjoint (Z0 p root ∩ badGates p root) (S1 p root ∩ badGates p root) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hT :=
      (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hj1).1).2.1).symm
    have hF :=
      (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2).symm
    rw [hT] at hF; cases hF
  have hSub : (Z0 p root ∩ badGates p root) ∪ (S1 p root ∩ badGates p root) ⊆ badGates p root :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj] at hCard
  exact hCard

private theorem card_flipGates_le_sum (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (flipGates p root).card ≤
      (flipA0 p root).card + (flipB1 p root).card + (flipT0 p root).card +
        (flipT1 p root).card := by
  have h1' := Finset.card_le_card (flip_gates_sub p root h0 h1)
  have h2' := Finset.card_union_le (flipA0 p root ∪ flipB1 p root ∪ flipT0 p root) (flipT1 p root)
  have h3' := Finset.card_union_le (flipA0 p root ∪ flipB1 p root) (flipT0 p root)
  have h4' := Finset.card_union_le (flipA0 p root) (flipB1 p root)
  omega

private theorem card_otherBad_sdiff_le (p : Program signature n g) (root : Wire n g)
    (S A T : Finset (Fin g)) (hFlip : flipGates p root \ S ⊆ A ∪ T) :
    (otherBad p root \ S).card ≤ (badGates p root \ S).card + A.card + T.card +
      (badSideOR p root).card + (badSideAND p root).card := by
  have hSub : otherBad p root \ S ⊆
      ((badGates p root \ S) ∪ (A ∪ T)) ∪ (badSideOR p root ∪ badSideAND p root) := by
    intro k hk
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hk
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hn⟩))
        · have hMem := hFlip (Finset.mem_sdiff.mpr ⟨h, hn⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hMem)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  calc
    _ ≤ _ := Finset.card_le_card hSub
    _ ≤ ((badGates p root \ S) ∪ (A ∪ T)).card + (badSideOR p root ∪ badSideAND p root).card :=
      Finset.card_union_le ..
    _ ≤ _ := by
      have hA := Finset.card_union_le (badGates p root \ S) (A ∪ T)
      have hT := Finset.card_union_le A T
      have hSide := Finset.card_union_le (badSideOR p root) (badSideAND p root)
      omega

private theorem card_otherBad_sdiff_S0_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root \ S0 p root).card ≤
      (badGates p root \ S0 p root).card + (flipB1 p root).card + (flipT1 p root).card +
        (badSideOR p root).card + (badSideAND p root).card := by
  apply card_otherBad_sdiff_le p root
  intro k hk
  obtain ⟨hF, hNot⟩ := Finset.mem_sdiff.mp hk
  rcases Finset.mem_union.mp (flip_gates_sub p root h0 h1 hF) with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).elim
      · exact Finset.mem_union_left _ h
    · exact (hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).elim
  · exact Finset.mem_union_right _ h

private theorem card_otherBad_sdiff_S1_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root \ S1 p root).card ≤
      (badGates p root \ S1 p root).card + (flipA0 p root).card + (flipT0 p root).card +
        (badSideOR p root).card + (badSideAND p root).card := by
  apply card_otherBad_sdiff_le p root
  intro k hk
  obtain ⟨hF, hNot⟩ := Finset.mem_sdiff.mp hk
  rcases Finset.mem_union.mp (flip_gates_sub p root h0 h1 hF) with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ h
      · exact (hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).elim
    · exact Finset.mem_union_right _ h
  · exact (hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1).elim

/-- Tight bound `(badFlip p root).card ≤ 7 * (badGates p root).card + 3 * shared p root`. -/
theorem card_badFlip_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badFlip p root).card ≤ 7 * (badGates p root).card + 3 * shared p root := by
  have hAT0 := card_flipA0_add_flipT0_le p root h0 h1
  have hBT1 := card_flipB1_add_flipT1_le p root h0 h1
  have hFlip := card_flipGates_le_sum p root h0 h1
  have hBF : (badFlip p root).card ≤ (badGates p root).card + (flipGates p root).card :=
    Finset.card_union_le ..
  have hs0Bad : (S0 p root ∩ badGates p root).card ≤ (badGates p root).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hs1Bad : (S1 p root ∩ badGates p root).card ≤ (badGates p root).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hShAdd := sharedBool_add p root
  omega

/-- Tight bound on `badSideOR.card + badSideAND.card`. -/
private theorem card_badSideOR_add_badSideAND_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badSideOR p root).card + (badSideAND p root).card ≤
      2 * (badGates p root).card + 2 * shared p root := by
  have hAND := (sideAND_charge_bounds p root h0 h1).1
  have hOR := (sideOR_charge_bounds p root h0 h1).1
  have hPack0 := card_badDual_add_Z1_add_S0_le p root h0
  have hPack1 := card_Z0_add_S1_le p root h1
  have hShAdd := sharedBool_add p root
  omega

/-- Tight bound `(otherBad p root).card ≤ 9 * badGates.card + 5 * shared`. -/
theorem card_otherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root).card ≤ 9 * (badGates p root).card + 5 * shared p root := by
  have hBF := card_badFlip_le_tight p root h0 h1
  have hSide := card_badSideOR_add_badSideAND_le_tight p root h0 h1
  have hOB_U1 :
      (otherBad p root).card ≤
        (badFlip p root ∪ badSideOR p root).card + (badSideAND p root).card :=
    Finset.card_union_le ..
  have hOB_U2 :
      (badFlip p root ∪ badSideOR p root).card ≤ (badFlip p root).card + (badSideOR p root).card :=
    Finset.card_union_le ..
  omega

/-- Gates outside the clean decomposition are bounded by nine times the total slack. -/
theorem card_otherBad_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root).card ≤ 9 * slack p root := by
  have h := card_otherBad_le_tight p root h0 h1
  have hbad := card_badGates_le p root
  unfold slack
  omega

/-- Tight bound on `(otherBad p root \ S0 p root).card + (otherBad p root \ S1 p root).card`. -/
theorem card_otherBad_sdiff_S0_add_S1_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root \ S0 p root).card + (otherBad p root \ S1 p root).card ≤
      10 * (badGates p root).card + 7 * shared p root := by
  classical
  have hS0 := card_otherBad_sdiff_S0_le p root h0 h1
  have hS1 := card_otherBad_sdiff_S1_le p root h0 h1
  have hAT0 := card_flipA0_add_flipT0_le p root h0 h1
  have hBT1 := card_flipB1_add_flipT1_le p root h0 h1
  have hAND := (sideAND_charge_bounds p root h0 h1).1
  have hOR := (sideOR_charge_bounds p root h0 h1).1
  have hPack0 := card_badDual_add_Z1_add_S0_le p root h0
  have hPack1 := card_Z0_add_S1_le p root h1
  have hBadSplit0 :
      (badGates p root \ S0 p root).card + (S0 p root ∩ badGates p root).card =
        (badGates p root).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (badGates p root) (S0 p root)
  have hBadSplit1 :
      (badGates p root \ S1 p root).card + (S1 p root ∩ badGates p root).card =
        (badGates p root).card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (badGates p root) (S1 p root)
  have hShAdd := sharedBool_add p root
  omega

/-- Tight bound `(dualOtherBad p root).card ≤ 2 * badGates.card + 2 * shared`. -/
theorem card_dualOtherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (dualOtherBad p root).card ≤ 2 * (badGates p root).card + 2 * shared p root := by
  classical
  let Bad_dual := badDual p root
  have hAND := (sideAND_charge_bounds p root h0 h1).1
  have hOR := (sideOR_charge_bounds p root h0 h1).1
  have hPack0 := card_badDual_add_Z1_add_S0_le p root h0
  have hPack1 := card_Z0_add_S1_le p root h1
  have hShAdd := sharedBool_add p root
  have hDualOB_card : (dualOtherBad p root).card ≤
      Bad_dual.card + (badSideOR p root).card + (badSideAND p root).card := by
    have hSub : dualOtherBad p root ⊆ Bad_dual ∪ badSideOR p root ∪ badSideAND p root := by
      intro k hk
      obtain ⟨hkOB, hkV0, hkV1⟩ := Finset.mem_filter.mp hk
      rcases Finset.mem_union.mp hkOB with hL | hAND
      · rcases Finset.mem_union.mp hL with hBF' | hOR
        · rcases Finset.mem_union.mp hBF' with hB | hF
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hB, hkV0, hkV1⟩))
          · exfalso
            have hU := (Finset.mem_sdiff.mp hF).1
            rcases Finset.mem_union.mp hU with h0' | h1'
            · have he := (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp h0').2).symm
              rw [he] at hkV0; cases hkV0
            · have he := (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp h1').2).symm
              rw [he] at hkV1; cases hkV1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hOR)
      · exact Finset.mem_union_right _ hAND
    have h1' := (Finset.card_le_card hSub).trans (Finset.card_union_le ..)
    have h2' := Finset.card_union_le Bad_dual (badSideOR p root)
    omega
  dsimp only [Bad_dual] at hDualOB_card
  omega
/-- Any gate outside `otherBad` is also outside `badFlip`. -/
theorem not_badFlip_of_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ otherBad p root) : k ∉ badFlip p root :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
/-- Characterization of `k ∈ goodDual p root`. -/
theorem goodDual_iff {p : Program signature n g} {root : Wire n g} {k : Fin g} :
    k ∈ goodDual p root ↔ IsDual p root k ∧ k ∉ otherBad p root := by
  classical
  simp [goodDual]
/-- Four-way decomposition for gates outside `otherBad`. -/
theorem not_otherBad_decomp {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ otherBad p root) :
    (IsDual p root k ∧ k ∈ goodDual p root) ∨ IsPureAND1 p root k ∨ IsPureOR0 p root k := by
  rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_otherBad hk) with hD | hD | hP | hP
  · exact Or.inl ⟨Or.inl hD, goodDual_iff.mpr ⟨Or.inl hD, hk⟩⟩
  · exact Or.inl ⟨Or.inr hD, goodDual_iff.mpr ⟨Or.inr hD, hk⟩⟩
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr hP)
/-- At every `goodDual` gate, `sideChild` evaluates to `false`/`true` on corners `false`/`true`. -/
theorem goodDual_sideChild_val {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∈ goodDual p root) :
    (IsDualOR p root k → cornerValue p false (sideChild p k) = false ∧
        cornerValue p true (sideChild p k) = true) ∧
      (IsDualAND p root k → cornerValue p false (sideChild p k) = false ∧
        cornerValue p true (sideChild p k) = true) := by
  classical
  obtain ⟨_, hno⟩ := goodDual_iff.mp hk
  have hnbF := not_badFlip_of_not_otherBad hno
  have hnb := (not_s0_s1_of_not_badFlip hnbF).1
  refine ⟨fun hOR => ?_, fun hAND => ?_⟩
  · have hF := (dualOR_children h0 h1 hnb hOR).2.2.2.2.2.2.2.2.2.2
    have hT : cornerValue p true (sideChild p k) = true := by
      by_contra hNot
      exact hno (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOR, hnbF, Bool.eq_false_iff.mpr hNot⟩)))
    exact ⟨hF, hT⟩
  · have hT := (dualAND_children h0 h1 hnb hAND).2.2.2.2.2.2.2.2.2.2
    have hF : cornerValue p false (sideChild p k) = false := by
      by_contra hNot
      exact hno (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAND, hnbF, Bool.eq_true_of_not_eq_false hNot⟩))
    exact ⟨hF, hT⟩
end Cslib.MCSP.TwoCornerStructure
