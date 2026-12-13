/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.Executions
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.GroupProgram.Time
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Cuts.MoveIdentity
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import Mathlib.Data.List.GetD

/-!
# Simulation of role and base-party write steps by GROUP instructions

This file defines trie storage (`Stores`) and step simulation (`Simulates`) for the evaluator
`GROUP` of [AnthropicVPVNP2026] and proves that both role instructions (`simulates_role`) and
base-party instructions (`simulates_base`) simulate their corresponding `WriteStep`s, via shared
lemmas for string storage (`putStrings_spec`) and trie comparisons (`scriptSem_of_checks`).

## Main definitions

* `Stores`: a trie stores the contents of the cells.
* `Simulates`: instructions simulate a write step.

## Main results

* `Stores.nil`, `ofBits_bits_injective`: empty-trie storage and bit-string injectivity.
* `putStrings_spec`, `unitCount_eq_of_putStrings_ne_nil`: specification of writing strings into a
  trie and implied unit counts.
* `scriptSem_of_checks`: weighted semantics of comparison instructions.
* `exists_of_mem_run_roleTable`, `simulates_role`: role-transducer outputs and role-step
  simulation.
* `simulates_base`: base-party instructions simulate `baseWriteStep`.

## References

From *VP ≠ VNP over every field* [AnthropicVPVNP2026], Appendix J.3: the evaluator described in the
proof of Theorem J.3 (pp. 53–54). Ported from the source modules `Nc.Grp.PutSum`, `Nc.Grp.SumPut`,
`Nc.Grp.SumRole`, `Nc.Grp.StepRole`, and `Nc.Grp.StepBase`.
-/

/-! ## The instructions of a role simulate its step -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset Interpreter Interpreter.Tree

variable {F : Type} [CommRing F] {θ : List Bool → F} {Γ S Q : Type} [Fintype Γ] [Fintype S]
  [DecidableEq S] [Fintype Q] {A' E K U0 U1 ub c : ℕ} {M : Moves F (K + K + A') E}

/-- The trie `t` stores the contents `σ` of the cells at the keys `key`: its entries are units of
at most `ub` bits, and the entry at the key of a cell has the bits of its contents. -/
@[expose] def Stores (ub : ℕ) (key : Cell M U0 U1 → List Bool) (t : Tree)
    (σ : Cell M U0 U1 → UnitContent ub) : Prop :=
  StoreBound ub t ∧ ∀ c, tget (key c) t = ofBits (σ c).bits

theorem Stores.nil (key : Cell M U0 U1 → List Bool) : Stores ub key .nil fun _ => none :=
  ⟨StoreBound.nil ub, fun _ => tget_nil _⟩

variable (θ) in
/-- The instructions `I` simulate the step `s`: from a trie that stores the contents `σ`, the
weighted sum of `Ψ` over the tries after the instructions is the sum over the choices of the step
of its weight times `Ψ'` at the contents after it, whenever `Ψ` and `Ψ'` agree at tries and the
contents that they store. -/
@[expose] def Simulates (mu : Tape.Letter S Unit Γ → Matrix Q Q F) (cb : Option Γ → Fin c → Bool)
    (kinds : List (Σ L : Cut.Law F, L.Role)) (T : ℕ) (key : Cell M U0 U1 → List Bool)
    (I : List Instruction) (s : WriteStep F (Cell M U0 U1) (UnitContent ub)) : Prop :=
  ∀ (t : Tree) (σ : Cell M U0 U1 → UnitContent ub) (Ψ : Tree → F)
    (Ψ' : (Cell M U0 U1 → UnitContent ub) → F), Stores ub key t σ →
    (∀ t' σ', Stores ub key t' σ' → Ψ t' = Ψ' σ') →
    (scriptSem θ mu cb kinds T ub I t).weightedSum Ψ =
      ∑ ω ∈ s.choices, s.weight ω σ * Ψ' (s.written.piecewise (s.contents ω σ) σ)

/-! ### Writing strings -/

section Put

private theorem padTake_append_true (r : List Bool) :
    padTake ub (r ++ [true]) = (unitsOf ub r 0).bits := by
  rw [unitsOf_of_lt (Nat.succ_pos _), padTake]
  refine List.ext_getElem (by simp [UnitContent.bits]; omega) fun i h1 h2 => ?_
  have hi : i < ub := by simpa [UnitContent.bits] using h2
  simp only [UnitContent.bits, List.getElem_ofFn, zero_mul, zero_add, List.getD_eq_getElem?_getD]
  by_cases h : i < (r ++ [true]).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some,
      List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
  · rw [List.getElem?_eq_none (by omega), Option.getD_none,
      List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_replicate]

private theorem unitsOf_drop (hub : 0 < ub) {r : List Bool} (hr : ub ≤ r.length) (i : ℕ) :
    unitsOf ub (r.drop ub) i = unitsOf ub r (i + 1) := by
  simp only [unitsOf, unitCount, List.length_drop, Nat.div_eq_sub_div hub hr,
    Nat.add_lt_add_iff_right, ← List.drop_append_of_le_length hr, List.getD_eq_getElem?_getD,
    List.getElem?_drop, Nat.add_mul, one_mul]
  congr! 3 with b
  rw [Nat.add_comm _ ub, Nat.add_assoc]

variable {α : Type*} [DecidableEq α] {κ : α → List Bool}

/-- Writing a string closed by the bit `1` at the keys of a list of items. -/
private theorem putUnits_spec (hκ : κ.Injective) (hub : 0 < ub) {v : α → UnitContent ub} :
    ∀ (cs : List α) (r : List Bool), cs.Nodup →
      (∀ (i : ℕ) (h : i < cs.length), v cs[i] = unitsOf ub r i) → ∀ t, ∃ t',
      (unitCount ub r = cs.length → (StoreBound ub t → StoreBound ub t') ∧
        ∀ a, tget (κ a) t' = if a ∈ cs then ofBits (v a).bits else tget (κ a) t) ∧
      putUnits ub (cs.map κ) (r ++ [true]) t = if unitCount ub r = cs.length then [t'] else []
  | [], r, _, _, t => ⟨t, by simp [unitCount], by simp [putUnits, unitCount]⟩
  | a₀ :: cs, r, hnd, hv, t => by
    have h0 : v a₀ = unitsOf ub r 0 := hv 0 (by simp)
    set t₀ := tset (κ a₀) (ofBits (v a₀).bits) t
    have ht₀ : StoreBound ub t → StoreBound ub t₀ := fun h =>
      h.tset _ _ (UnitContent.length_bits_le _)
    have hget (a) : tget (κ a) t₀ = if a = a₀ then ofBits (v a₀).bits else tget (κ a) t := by
      simp only [t₀, tget_tset, hκ.eq_iff]
    rw [List.map_cons, putUnits, ite_eq_right_iff.2 (by simp), padTake_append_true, ← h0]
    rcases le_or_gt ub r.length with hr | hr
    · obtain ⟨t', h1, h2⟩ := putUnits_spec hκ hub cs (r.drop ub) (List.nodup_cons.1 hnd).2
        (fun i h => (hv (i + 1) (by simpa using h)).trans (unitsOf_drop hub hr i).symm) t₀
      have hc : unitCount ub r = unitCount ub (r.drop ub) + 1 := by
        simp only [unitCount, List.length_drop, Nat.div_eq_sub_div hub hr]
      refine ⟨t', fun h => ⟨fun hb => (h1 (by simpa [hc] using h)).1 (ht₀ hb), fun a => ?_⟩, ?_⟩
      · rw [(h1 (by simpa [hc] using h)).2, hget]
        by_cases ha : a = a₀ <;> simp [ha, (List.nodup_cons.1 hnd).1]
      · simpa only [List.drop_append_of_le_length hr, hc, List.length_cons,
          Nat.add_right_cancel_iff] using h2
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      have hc : unitCount ub r = 1 := by simp [unitCount, Nat.div_eq_of_lt hr]
      refine ⟨t₀, fun h => ⟨ht₀, fun a => ?_⟩, ?_⟩
      · obtain rfl : cs = [] := by simpa [hc] using h
        by_cases ha : a = a₀ <;> simp [hget, ha]
      · cases cs <;> simp [putUnits, hc, t₀]

/-- **Writing strings, closed by the bit `1`, at the keys of lists of items.** If every string
has as many units as its list has items, there is one trie after writing, at the key of an item
written it has the unit of the item, and at the keys of the other items it is unchanged; otherwise
there is none. -/
theorem putStrings_spec (hκ : κ.Injective) (hub : 0 < ub) {v : α → UnitContent ub} :
    ∀ (W : List (List α × List Bool)), (W.flatMap Prod.fst).Nodup →
      (∀ w ∈ W, ∀ (i : ℕ) (h : i < w.1.length), v w.1[i] = unitsOf ub w.2 i) → ∀ t, ∃ t',
      ((∀ w ∈ W, unitCount ub w.2 = w.1.length) → (StoreBound ub t → StoreBound ub t') ∧
        ∀ a, tget (κ a) t' = if a ∈ W.flatMap Prod.fst then ofBits (v a).bits else tget (κ a) t) ∧
      putStrings ub (W.map fun w => w.1.map κ) (W.map fun w => w.2 ++ [true]) t =
        if ∀ w ∈ W, unitCount ub w.2 = w.1.length then [t'] else []
  | [], _, _, t => ⟨t, by simp, by simp [putStrings]⟩
  | w :: W, hnd, hv, t => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨t₁, h1, h2⟩ := putUnits_spec hκ hub w.1 w.2 hnd.1 (hv w List.mem_cons_self) t
    simp only [List.map_cons, putStrings, List.headD_cons, List.tail_cons, h2,
      List.forall_mem_cons]
    by_cases hw : unitCount ub w.2 = w.1.length
    · obtain ⟨t', h3, h4⟩ := putStrings_spec hκ hub W hnd.2.1
        (fun w' hw' => hv w' (List.mem_cons_of_mem _ hw')) t₁
      refine ⟨t', fun ⟨_, h⟩ => ⟨fun hb => (h3 h).1 ((h1 hw).1 hb), fun a => ?_⟩, ?_⟩
      · rw [(h3 h).2, (h1 hw).2]
        by_cases ha' : a ∈ W.flatMap Prod.fst <;> simp [ha']
      · rw [ite_eq_left hw, List.flatMap_singleton, h4]
        exact if_congr (and_iff_right hw).symm rfl rfl
    · exact ⟨t₁, fun h => absurd h.1 hw, by simp [hw]⟩

private theorem unitCount_eq_of_putUnits_ne_nil (hub : 0 < ub) :
    ∀ (ks : List (List Bool)) (r : List Bool) (t : Tree), putUnits ub ks (r ++ [true]) t ≠ [] →
      unitCount ub r = ks.length
  | [], r, t, h => by simp [putUnits] at h
  | k :: ks, r, t, h => by
    rw [putUnits, ite_eq_right_iff.2 (by simp)] at h
    rcases le_or_gt ub r.length with hr | hr
    · rw [List.drop_append_of_le_length hr] at h
      simp only [List.length_cons, ← unitCount_eq_of_putUnits_ne_nil hub ks _ _ h, unitCount,
        List.length_drop, Nat.div_eq_sub_div hub hr]
    · rw [List.drop_eq_nil_of_le (by simp; omega)] at h
      cases ks <;> simp_all [putUnits, unitCount, Nat.div_eq_of_lt hr]

/-- Writing strings closed by the bit `1` gives a trie only if every string has as many units as
keys. -/
theorem unitCount_eq_of_putStrings_ne_nil (hub : 0 < ub) :
    ∀ (W : List (List (List Bool) × List Bool)) (t : Tree),
      putStrings ub (W.map Prod.fst) (W.map fun w => w.2 ++ [true]) t ≠ [] →
        ∀ w ∈ W, unitCount ub w.2 = w.1.length
  | [], _, _ => by simp
  | w :: W, t, h => by
    simp only [List.map_cons, putStrings, List.headD_cons, List.tail_cons, ne_eq,
      List.flatMap_eq_nil_iff, not_forall] at h
    obtain ⟨t₁, h1, h2⟩ := h
    exact List.forall_mem_cons.2 ⟨unitCount_eq_of_putUnits_ne_nil hub _ _ _
      (List.ne_nil_of_mem h1), unitCount_eq_of_putStrings_ne_nil hub W t₁ h2⟩

end Put

private theorem bits_eq_nil (hub : 0 < ub) {w : UnitContent ub} : w.bits = [] ↔ w = none := by
  cases w <;> simp [UnitContent.bits]
  omega

/-- For units of positive width, a unit is determined by its bits, as a tree. -/
theorem ofBits_bits_injective (hub : 0 < ub) :
    Function.Injective fun w : UnitContent ub => ofBits w.bits := fun v w h => by
  have h' : v.bits = w.bits := by simpa using congrArg Tree.path h
  by_cases hv : v = none
  · exact hv.trans ((bits_eq_nil hub).1 (h'.symm.trans ((bits_eq_nil hub).2 hv))).symm
  · exact UnitContent.bits_injOn hv (mt (bits_eq_nil hub).2 (h' ▸ mt (bits_eq_nil hub).1 hv)) h'

/-! ### Comparisons -/

variable (mu : Tape.Letter S Unit Γ → Matrix Q Q F) (cb : Option Γ → Fin c → Bool)
  (kinds : List (Σ L : Cut.Law F, L.Role)) (T : ℕ)

/-- A list of comparisons, each of which keeps the trie if it holds and rejects otherwise, keeps
the trie if all hold and rejects otherwise. -/
theorem scriptSem_of_checks {l : List Instruction} {t : Tree} (P : Instruction → Prop)
    [DecidablePred P]
    (h : ∀ i ∈ l, instructionSem θ mu cb kinds T ub i t = if P i then [(1, t)] else []) :
    scriptSem θ mu cb kinds T ub l t = if ∀ i ∈ l, P i then [(1, t)] else [] := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [scriptSem_cons, h i List.mem_cons_self]
    by_cases hi : P i <;> simp [hi, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      List.weightedBind]

/-! ### Roles -/

section Role

/-- The string on the channel `ν` of a role for the choices `f` of all blocks. -/
private abbrev roleString {L : Cut.Law F} {p : L.Role} {B : ℕ} (f : Fin B → RoleChoice L p)
    (ν : L.ChannelAt p) : List Bool :=
  sideString L.label (fun i => L.length i ν) (fun j => (f j).1) fun j => (f j).2 ν

/-- **The runs of the transducer of a role**: the sum over the choices of all blocks of the
product of the entries of the table at the bits read, at the state after the run. -/
private theorem weightedSum_run_roleTable (L : Cut.Law F) (p : L.Role)
    (htab : ∀ i v g, ∃ e : WE, e.val θ = L.table p i v g) :
    ∀ (B : ℕ) (ins : Fin (slotList L p).length → List Bool)
      (out : Fin (channelList L p).length → List Bool)
      (G : Transducer.State 1 (slotList L p).length (channelList L p).length Bool → F),
      (Transducer.run θ (roleTable θ L p) B ⟨0, ins, out⟩).weightedSum G =
        ∑ f : Fin B → RoleChoice L p,
          (∏ j, L.table p (f j).1 (fun e => (ins (slotIndex L p e)).getD j false) (f j).2) *
            G ⟨0, fun i => (ins i).drop B,
              fun i => (roleString f ((channelList L p).get i)).reverse ++ out i⟩
  | 0, ins, out, G => by simp [Transducer.run_zero, sideString]
  | B + 1, ins, out, G => by
    rw [Transducer.weightedSum_run_succ _ rfl, ← (Fin.consEquiv fun _ => RoleChoice L p).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Transducer.Choice.apply, weightedSum_run_roleTable L p htab B, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [val_termOf (htab _ _ _), Fin.consEquiv_apply,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, sideString, List.ofFn_succ,
      List.flatten_cons, List.reverse_append, List.append_assoc, List.drop_tail, mul_assoc,
      List.getD_eq_getElem?_getD, List.getElem?_tail, List.head?_eq_getElem?,
      List.headD_eq_head?_getD, Fin.val_zero, Fin.val_succ]
    rfl

/-- What a run of the transducer of a role adds to a channel has, for some indices of the law for
all blocks, the length of the labels and the strings of the indices on the channel. -/
theorem exists_of_mem_run_roleTable (L : Cut.Law F) (p : L.Role) :
    ∀ {B : ℕ} {s : Transducer.State 1 (slotList L p).length (channelList L p).length Bool}
      {q : F × Transducer.State 1 (slotList L p).length (channelList L p).length Bool},
      q ∈ Transducer.run θ (roleTable θ L p) B s → ∃ ι : Fin B → L.Index, ∀ i,
        (q.2.outputs i).length = ∑ k, (L.labelLength + L.length (ι k) ((channelList L p).get i)) +
          (s.outputs i).length
  | 0, s, q, h => ⟨Fin.elim0, fun _ => by simp_all [Transducer.run_zero]⟩
  | B + 1, s, q, h => by
    rw [Transducer.run_succ] at h
    obtain ⟨a, ha, r, hr, rfl⟩ := List.mem_weightedBind_iff.1 h
    obtain ⟨ι, hι⟩ := exists_of_mem_run_roleTable L p hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ho
    exact ⟨Fin.cons z.1 ι, fun i => by
      simp only [hι, Transducer.Choice.apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.length_append, List.length_reverse, List.length_ofFn]
      omega⟩

variable {G : Type} [DecidableEq G] {P : Plan M U0 U1}
  {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)} {o : M.Channel → Fin U1}
  {grp : Fin (K + K + A') → G} {g : G} {key : Cell M U0 U1 → List Bool} {tg : M.Role → ℕ}

/-- **The instruction of a role simulates its step.** -/
theorem simulates_role (hkey : key.Injective) (hub : 0 < ub) {r : M.Role}
    (hr : grp (M.roleParty r) = g) (hkind : kinds[tg r]? = some ⟨M.law r.1, r.2⟩)
    (htab : ∀ i v g', ∃ e : WE, e.val θ = (M.law r.1).table r.2 i v g') :
    Simulates θ mu cb kinds T key [roleInstruction P n o key tg r]
      (roleWriteStep (ub := ub) P n o grp g r) := by
  intro t σ Ψ Ψ' hst hΨ
  have hct (u) : (tget (key ⟨M.roleParty r, u⟩) t).path = (σ ⟨M.roleParty r, u⟩).bits :=
    hst.2 _ ▸ path_ofBits _
  rw [scriptSem_cons, List.weightedSum_weightedBind]
  simp only [scriptSem_nil, List.weightedSum_singleton_one, roleInstruction, instructionSem, hkind,
    roleSem]
  have hcond : (∀ es ∈ (slotList (M.law r.1) r.2).map fun e =>
      ((P.ids n o ⟨r.1, e.val⟩).map fun u => key ⟨M.roleParty r, u⟩).reverse,
      ∀ k ∈ es, (tget k t).path ≠ []) ↔
      ∀ e : (M.law r.1).SlotAt r.2, ∀ u ∈ P.ids n o ⟨r.1, e.val⟩, σ ⟨M.roleParty r, u⟩ ≠ none := by
    simp [slotList, hct, bits_eq_nil hub]
  simp only [roleWriteStep]
  by_cases hp : ∀ e : (M.law r.1).SlotAt r.2, ∀ u ∈ P.ids n o ⟨r.1, e.val⟩,
    σ ⟨M.roleParty r, u⟩ ≠ none
  swap
  · rw [ite_eq_right (hcond.not.2 hp)]
    simp only [eq_false hp, false_and, ite_false, zero_mul, sum_const_zero, List.weightedSum_nil]
  rw [ite_eq_left (hcond.2 hp), List.weightedSum_weightedBind,
    weightedSum_run_roleTable _ _ htab]
  refine Fintype.sum_equiv ⟨fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩,
    fun ig j => ⟨ig.1 j, ig.2 j⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun f => ?_
  have hins (e : (M.law r.1).SlotAt r.2) (j : ℕ) :
      ((((slotList (M.law r.1) r.2).map fun e =>
        ((P.ids n o ⟨r.1, e.val⟩).map fun u => key ⟨M.roleParty r, u⟩).reverse).map
          fun es => es.reverse.flatMap fun k => (tget k t).path).getD (slotIndex _ _ e) []).getD
            j false = (slotBits (P.count n o r.1) (P.ids n o ⟨r.1, e.val⟩)
              fun u => σ ⟨M.roleParty r, u⟩).getD j false := by
    conv_lhs => arg 1; rw [List.getD_eq_getElem _ _ (by simp),
      List.getElem_map, List.getElem_map]
    simp only [slotIndex, List.getElem_idxOf, List.reverse_reverse, List.flatMap_map, hct,
      slotBits, List.getD_append_replicate]
  set W := (channelList (M.law r.1) r.2).map fun ν =>
    ((indicesBelow (o ⟨r.1, ν.val⟩).succ).map fun k =>
      (⟨M.roleParty r, .new ⟨r.1, ν.val⟩ k⟩ : Cell M U0 U1), roleString f ν) with hWdef
  have hnd : (W.flatMap Prod.fst).Nodup := by
    rw [hWdef, List.flatMap_map]
    exact List.nodup_flatMap_map (nodup_toList _) (fun _ => nodup_indicesBelow _)
      fun ν k ν' k' h => by
        simp only [Cell.mk.injEq, UnitId.new.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact ⟨Subtype.ext h.1, h.2⟩
  obtain ⟨t', h1, h2⟩ := putStrings_spec hkey hub (v := fun c => roleContents r
    ⟨fun j => (f j).1, fun j => (f j).2⟩ c.unit) W hnd (fun w hw i hi => by
      obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hw
      simp [roleContents_new]) t
  have hW : putStrings ub ((channelList (M.law r.1) r.2).map fun ν =>
      (indicesBelow (o ⟨r.1, ν.val⟩).succ).map fun k => key ⟨M.roleParty r, .new ⟨r.1, ν.val⟩ k⟩)
      (List.ofFn fun j => (roleString f ((channelList (M.law r.1) r.2).get j)) ++ [true]) t =
      putStrings ub (W.map fun w => w.1.map key) (W.map fun w => w.2 ++ [true]) t := by
    simp [W, ← List.ofFn_getElem_eq_map]
  simp only [Equiv.coe_fn_mk, hins, eq_true hp, true_and, List.weightedSum_map_one, List.append_nil,
    List.reverse_reverse, hW, h2]
  have hc : (∀ w ∈ W, unitCount ub w.2 = w.1.length) ↔
      ∀ ν : (M.law r.1).ChannelAt r.2, unitCount ub (roleString f ν) = o ⟨r.1, ν.val⟩ + 1 := by
    simp only [W, List.forall_mem_map, List.length_map, length_indicesBelow, Fin.val_succ,
      channelList, Finset.mem_toList, Finset.mem_univ, forall_const]
  have hcells (c : Cell M U0 U1) : c ∈ W.flatMap Prod.fst ↔ c ∈ roleCells n o grp g r := by
    rw [mem_roleCells hr]
    simp only [W, List.flatMap_map, List.mem_flatMap, List.mem_map, mem_indicesBelow, channelList,
      Finset.mem_toList, Finset.mem_univ, true_and, Fin.val_succ, Nat.lt_succ_iff, Fin.val_fin_le,
      eq_comm (a := c)]
  simp only [hc]
  split_ifs with hb
  · rw [List.map_singleton, List.sum_singleton, mul_comm,
      hΨ t' _ ⟨(h1 (hc.2 hb)).1 hst.1, fun c => ?_⟩, mul_comm]
    by_cases hcc : c ∈ roleCells n o grp g r <;>
      simp [(h1 (hc.2 hb)).2, hcells c, hcc, Finset.piecewise, hst.2 c]
  · simp

end Role

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end

/-! ## The instructions of a base party simulate its step -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.GroupProgram

open Cut Finset Interpreter Interpreter.Tree List.StairRefinement

/-! ### The step of a base party -/

section Step

variable {F : Type} [CommRing F] {θ : List Bool → F} {Γ S Q : Type} [Fintype Γ] [DecidableEq Γ]
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] {A' E K U0 U1 ub c T : ℕ}
  {G : Type} [DecidableEq G] {M : Moves F (K + K + A') E}
  (mu : Tape.Letter S Unit Γ → Matrix Q Q F) (cb : Option Γ → Fin c → Bool)
  (kinds : List (Σ L : Cut.Law F, L.Role)) {q : Fin (K + 1) → Q} {x : Fin K → List Γ}
  {ρ : Option S → Fin (K + K) → RowData (K + K)} {n : Fin (K + K) → Fin (K + K) → Fin (U0 + 1)}
  {o : M.Channel → Fin U1} {grp : Fin (K + K + A') → G} {g : G} {key : Cell M U0 U1 → List Bool}
  {dkey : Fin (K + K) × Fin U0 → List Bool}

omit [DecidableEq Γ] [DecidableEq Q] in
/-- The comparisons of the copies of the units from a base party to itself. -/
private theorem weightedSum_scriptSem_agree {ι : Type*} (l : List ι) (f f' : ι → List Bool)
    (t : Tree) (Ψ : Tree → F) :
    (scriptSem θ mu cb kinds T ub (l.map fun a => .agree (f a) (f' a)) t).weightedSum Ψ =
      if ∀ a ∈ l, tget (f a) t = tget (f' a) t then Ψ t else 0 := by
  classical
  rw [scriptSem_of_checks mu cb kinds T (fun i => instructionSem θ mu cb kinds T ub i t ≠ [])
    fun i hi => ?_]
  · simp only [List.forall_mem_map, instructionSem, ne_eq, ite_eq_right_iff, List.cons_ne_nil,
      imp_false, not_not]
    split_ifs <;> simp
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi
    simp only [instructionSem]
    split_ifs <;> simp_all

omit [DecidableEq Q] in
/-- **What a base party does with given letters.** If the base party `p` has the letters
`w (s, d)` on the sides of the tapes, its cuts, the writing of the units and the comparisons of
the copies of the units from `p` to itself make, from a trie that stores `σ`, the sum over what it
writes (`R`) and reads (`C`), under the conditions `InitialFits`, of `Ψ'` at the contents after
it. -/
private theorem weightedSum_packSem_base (hκ : Function.Injective (Sum.elim key dkey))
    (hub : 0 < ub) {p : Fin (K + K)} (hp : grp (Fin.castAdd A' p) = g)
    (hρ : ∀ s, (ρ s p).empty = false → (ρ s p).first ≤ (ρ s p).last)
    {w : Option S × Bool → List Γ} (hw : ∀ z, (w z).length ≤ T) {out : Outputs S}
    (ho : ∀ j, out j = ((w (outputSide j)).map (letterCode cb)).reverse) {t : Tree}
    {σ : Cell M U0 U1 → UnitContent ub} (hst : Stores ub key t σ) {Ψ : Tree → F}
    {Ψ' : (Cell M U0 U1 → UnitContent ub) → F} (hΨ : ∀ t' σ', Stores ub key t' σ' → Ψ t' = Ψ' σ') :
    (packSem F (separator cb) ub (baseBody ρ n key dkey p) out t).weightedSum (fun t' =>
      (scriptSem θ mu cb kinds T ub ((indicesBelow (n p p)).map fun k =>
        .agree (key ⟨Fin.castAdd A' p, .init p p k⟩) (dkey (p, k))) t').weightedSum Ψ) =
      ∑ R ∈ Fintype.piFinset fun _ : Option S => Fintype.piFinset fun _ : Fin (K + K) =>
          List.wordsLe Γ T, ∑ C ∈ Fintype.piFinset fun _ : Option S =>
          Fintype.piFinset fun _ : Fin (K + K) => List.wordsLe Γ T,
        if (∀ s, cat (R s) = w (s, false)) ∧ (∀ s, cat (C s) = w (s, true)) ∧
          InitialFits ub U0 cb (fun s => ρ s p) (fun a b => n a b) p R C then
          Ψ' ((baseCells n o grp g p).piecewise (fun c => initialContents cb R C p c.unit) σ)
        else 0 := by
  simp only [weightedSum_scriptSem_agree]
  rw [List.weightedSum_of_fst_eq_one (one_of_mem_packSem _ _ _ _ _),
    sum_map_packSem cb ρ n key dkey hρ hw ho t]
  refine sum_congr rfl fun R _ => ?_
  -- the strings that `p` writes
  set WR : List (List (Cell M U0 U1 ⊕ (Fin (K + K) × Fin U0)) × List Bool) :=
    List.ofFn fun b => ((indicesBelow (n p b)).map fun k => .inl ⟨Fin.castAdd A' p, .init p b k⟩,
      segmentString cb fun s => R s b) with hWR
  obtain ⟨t₁, h1, h2⟩ := putStrings_spec hκ hub
    (v := Sum.elim (fun c => initialContents cb R R p c.unit) fun _ => none) WR (by
      rw [hWR, List.ofFn_eq_map, List.flatMap_map]
      exact List.nodup_flatMap_map (List.nodup_finRange _) (fun _ => nodup_indicesBelow _)
        fun b k b' k' h => by simpa using h) (by simp [WR, List.mem_ofFn, initialContents]) t
  rw [show (baseBody ρ n key dkey p).writeKeys = WR.map fun w => w.1.map (Sum.elim key dkey) by
      simp [WR, baseBody, List.map_ofFn, Function.comp_def],
    show (List.ofFn fun b => segmentString cb (fun s => R s b) ++ [true]) =
      WR.map fun w => w.2 ++ [true] by simp [WR, List.map_ofFn, Function.comp_def], h2]
  have hcR : (∀ w ∈ WR, unitCount ub w.2 = w.1.length) ↔
      ∀ b, unitCount ub (segmentString cb fun s => R s b) = n p b := by
    simp [WR]
  simp only [hcR, InitialFits]
  split_ifs with hc1 hc2
  swap
  · simp only [List.map_nil, List.sum_nil]
    exact (sum_eq_zero fun C _ => ite_eq_right_iff.2 fun h => absurd h.2.2.2.1 hc2).symm
  swap
  · exact (sum_eq_zero fun C _ => ite_eq_right_iff.2 fun h => absurd ⟨h.1, h.2.2.1⟩ hc1).symm
  rw [List.map_singleton, List.sum_singleton]
  refine sum_congr rfl fun C _ => ?_
  -- the strings that `p` reads
  set WC : List (List (Cell M U0 U1 ⊕ (Fin (K + K) × Fin U0)) × List Bool) :=
    List.ofFn fun b => ((indicesBelow (n b p)).map fun k => if b = p then .inr (p, k) else
      .inl ⟨Fin.castAdd A' p, .init b p k⟩, segmentString cb fun s => C s b) with hWC
  obtain ⟨t₂, h3, h4⟩ := putStrings_spec hκ hub (v := Sum.elim
    (fun c => initialContents cb R C p c.unit) fun d =>
      unitsOf ub (segmentString cb fun s => C s p) d.2)
    WC (by
      rw [hWC, List.ofFn_eq_map, List.flatMap_map]
      exact List.nodup_flatMap_map (List.nodup_finRange _) (fun _ => nodup_indicesBelow _)
        fun b k b' k' h => by by_cases hb : b = p <;> by_cases hb' : b' = p <;> simp_all)
    (by
      simp only [WC, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.getElem_map]
      intro b i hi
      split_ifs with hb <;> simp [initialContents, hb]) t₁
  rw [show (baseBody ρ n key dkey p).readKeys = WC.map fun w => w.1.map (Sum.elim key dkey) by
      simp [WC, baseBody, List.map_ofFn, Function.comp_def, apply_ite],
    show (List.ofFn fun b => segmentString cb (fun s => C s b) ++ [true]) =
      WC.map fun w => w.2 ++ [true] by simp [WC, List.map_ofFn, Function.comp_def], h4]
  have hcC : (∀ w ∈ WC, unitCount ub w.2 = w.1.length) ↔
      ∀ b, unitCount ub (segmentString cb fun s => C s b) = n b p := by
    simp [WC]
  simp only [hcC, hc1.1, hc1.2, hc2, implies_true, true_and]
  by_cases hC : ∀ s, cat (C s) = w (s, true)
  swap
  · simp [hC]
  by_cases hn : ∀ b, unitCount ub (segmentString cb fun s => C s b) = n b p
  swap
  · simp [hC, hn]
  have hget (a : Cell M U0 U1 ⊕ (Fin (K + K) × Fin U0)) := (h3 (hcC.2 hn)).2 a
  simp only [(h1 (hcR.2 hc2)).2] at hget
  have hmR (c : Cell M U0 U1) : Sum.inl c ∈ WR.flatMap Prod.fst ↔
      ∃ (b : Fin (K + K)) (k : Fin U0), (k : ℕ) < n p b ∧ c = ⟨Fin.castAdd A' p, .init p b k⟩ := by
    simp [WR, List.mem_flatMap, List.mem_ofFn, eq_comm]
  have hmC (c : Cell M U0 U1) : Sum.inl c ∈ WC.flatMap Prod.fst ↔
      ∃ (b : Fin (K + K)) (k : Fin U0), (k : ℕ) < n b p ∧ b ≠ p ∧
        c = ⟨Fin.castAdd A' p, .init b p k⟩ := by
    simp [WC, List.mem_flatMap, List.mem_ofFn, apply_ite, eq_comm]
  have hdC (k : Fin U0) : Sum.inr (p, k) ∈ WC.flatMap Prod.fst ↔ (k : ℕ) < n p p := by
    simp only [WC, List.mem_flatMap, List.mem_ofFn, exists_exists_eq_and, List.mem_map,
      mem_indicesBelow]
    refine ⟨fun ⟨b, k', hk', h⟩ => ?_, fun hk => ⟨p, k, hk, by simp⟩⟩
    split_ifs at h with hbp; simp_all
  have hD : (∀ k ∈ indicesBelow (n p p), tget (key ⟨Fin.castAdd A' p, .init p p k⟩) t₂ =
      tget (dkey (p, k)) t₂) ↔ ∀ k : Fin U0, unitsOf ub (segmentString cb fun s => R s p) k =
        unitsOf ub (segmentString cb fun s => C s p) k := by
    have e (k : Fin U0) (hk : (k : ℕ) < n p p) : tget (key ⟨Fin.castAdd A' p, .init p p k⟩) t₂ =
        tget (dkey (p, k)) t₂ ↔ unitsOf ub (segmentString cb fun s => R s p) k =
          unitsOf ub (segmentString cb fun s => C s p) k := by
      have e1 := hget (.inl ⟨Fin.castAdd A' p, .init p p k⟩)
      have e2 := hget (.inr (p, k))
      simp only [Sum.elim_inl, Sum.elim_inr, hmC, hmR, hdC, hk, ne_eq, Cell.mk.injEq,
        UnitId.init.injEq, true_and, ↓existsAndEq, and_true, exists_eq_right_right',
        not_true_eq_false, and_false, ↓reduceIte, exists_eq_right', initialContents] at e1 e2
      exact e1.symm ▸ e2.symm ▸ (ofBits_bits_injective hub).eq_iff
    refine ⟨fun h k => ?_, fun h k hk => (e k ((mem_indicesBelow _).1 hk)).2 (h k)⟩
    by_cases hk : (k : ℕ) < n p p
    · exact (e k hk).1 (h k ((mem_indicesBelow _).2 hk))
    · rw [unitsOf_eq_none.2 (by rw [hc2 p]; omega), unitsOf_eq_none.2 (by rw [hn p]; omega)]
  have hst₂ : Stores ub key t₂
      ((baseCells n o grp g p).piecewise (fun c => initialContents cb R C p c.unit) σ) := by
    refine ⟨(h3 (hcC.2 hn)).1 ((h1 (hcR.2 hc2)).1 hst.1), fun c => ?_⟩
    have e := by simpa only [Sum.elim_inl] using hget (.inl c)
    by_cases hb : c ∈ baseCells n o grp g p
    · obtain ⟨a, b, k, hk, hab, rfl⟩ := (mem_baseCells hp).1 hb
      rcases eq_or_ne a p with rfl | ha
      · simp [Finset.piecewise, hb, e, hmC, hmR, hk, initialContents]
      · obtain rfl := hab.resolve_left ha
        simp [Finset.piecewise, hb, e, hmC, hk, ha, initialContents]
    · rw [e, ite_eq_right fun h => let ⟨b, k, hk, _, hc⟩ := (hmC c).1 h
          hb ((mem_baseCells hp).2 ⟨b, p, k, hk, .inr rfl, hc⟩),
        ite_eq_right fun h => let ⟨b, k, hk, hc⟩ := (hmR c).1 h
          hb ((mem_baseCells hp).2 ⟨p, b, k, hk, .inl rfl, hc⟩)]
      simp only [Finset.piecewise, hb, ↓reduceIte, hst.2 c]
  simp only [hC, hn, implies_true, ite_true, true_and, List.map_singleton, List.sum_singleton,
    hD, hΨ _ _ hst₂]

omit [Fintype Γ] [DecidableEq Γ] [Fintype S] in
/-- The letters of a run on the sides of the tapes are those that a block writes and reads exactly
when the block writes nothing on the input and emits them. -/
private theorem sides_iff_blockEmission (u : List (Tape.Letter S Unit Γ)) {A : ℕ}
    (R C : Option S → Fin A → List Γ) :
    ((∀ s, cat (R s) = sideLetters u (s, false)) ∧ ∀ s, cat (C s) = sideLetters u (s, true)) ↔
      (∀ b, R none b = []) ∧ Tape.emit u = blockEmission R C := by
  have e1 (s : S) (d : Bool) : sideLetters u (some s, d) = Tape.emit u (.tp s d) :=
    sideLetters_channelSide u (.tp s d)
  have e2 : sideLetters u (none, true) = Tape.emit u (.inp ()) :=
    sideLetters_channelSide u (.inp ())
  simp only [Option.forall, sideLetters_none_false, cat_eq_nil, e1, e2, funext_iff]
  refine ⟨fun ⟨⟨h0, h1⟩, h2, h3⟩ => ⟨h0, fun ch => by
    rcases ch with ⟨s, _ | _⟩ | ⟨⟨⟩⟩ <;> simp [blockEmission, *]⟩,
    fun ⟨h0, h⟩ => ⟨⟨h0, fun s => (h (.tp s false)).symm⟩, (h (.inp ())).symm,
      fun s => (h (.tp s true)).symm⟩⟩

/-- **The instructions of a base party simulate its step.** -/
theorem simulates_base (hκ : Function.Injective (Sum.elim key dkey)) (hub : 0 < ub)
    (hmu : ∀ z q q', ∃ e : WE, e.val θ = mu z q q') (hx : ∀ κ, (x κ).length ≤ T) {p : Fin (K + K)}
    (hp : grp (Fin.castAdd A' p) = g)
    (hρ : ∀ s, (ρ s p).empty = false → (ρ s p).first ≤ (ρ s p).last) :
    Simulates θ mu cb kinds T key
      (baseInstructions (fun z => (Fintype.equivFin Q z : ℕ)) cb q x ρ n key dkey p)
      (baseWriteStep (ub := ub) mu T cb q x ρ n o grp g p) := by
  intro t σ Ψ Ψ' hst hΨ
  rw [baseInstructions, scriptSem_cons, List.weightedSum_weightedBind]
  simp only [baseWriteStep, sum_product]
  induction p using Fin.addCases with
  | left κ =>
    rw [Fin.addCases_left, instructionSem, dite_eq_left_of_eq_true
      (eq_true ⟨(Fintype.equivFin Q _).isLt, (Fintype.equivFin Q _).isLt⟩),
      List.weightedSum_weightedBind]
    simp only [Fin.eta]
    rw [weightedSum_simSem mu cb hmu]
    refine (sum_congr rfl fun u _ => by rw [weightedSum_packSem_base mu cb kinds hκ hub hp hρ
      (o := o) (w := sideLetters (List.ofFn u))
      (fun z => (length_sideLetters_le _ z).trans (by simp))
      (fun j => rfl) hst hΨ]).trans ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun R _ => sum_comm.trans (sum_congr rfl fun C _ => ?_)
    rw [partyWeight_block, blockWeight]
    by_cases hF : InitialFits ub U0 cb (fun s => ρ s (Fin.castAdd K κ)) (fun a b => n a b)
      (Fin.castAdd K κ) R C
    · simp only [hF, and_true, ↓reduceIte, sides_iff_blockEmission]
      by_cases h0 : ∀ b, R none b = []
      · simp only [h0, implies_true, true_and, ↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul,
          sum_mul]
        exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
      · simp [h0]
    · simp [hF]
  | right κ =>
    rw [Fin.addCases_right, instructionSem,
      weightedSum_packSem_base mu cb kinds hκ hub hp hρ (o := o)
      (w := fun z => if z = (none, false) then x κ else [])
      (fun z => by split_ifs; exacts [hx κ, Nat.zero_le _])
      (fun j => by simp only [inputOutputs]; split_ifs <;> simp) hst hΨ]
    refine sum_congr rfl fun R _ => sum_congr rfl fun C _ => ?_
    rw [partyWeight_input]
    have h : ((∀ s, cat (R s) = if (s, false) = ((none : Option S), false) then x κ else []) ∧
        ∀ s, cat (C s) = if (s, true) = ((none : Option S), false) then x κ else []) ↔
        (∀ s b, R (some s) b = []) ∧ (∀ s b, C s b = []) ∧ cat (R none) = x κ := by
      simp only [Option.forall, Prod.mk.injEq, reduceCtorEq, and_false, and_true, ite_true,
        ite_false, cat_eq_nil]
      tauto
    by_cases hF : InitialFits ub U0 cb (fun s => ρ s (Fin.natAdd K κ)) (fun a b => n a b)
      (Fin.natAdd K κ) R C <;> simp_all only [Prod.mk.injEq, and_true, Bool.true_eq_false,
        and_false, ↓reduceIte, Fin.natAdd_eq_addNat, ite_mul, one_mul, zero_mul]
    exact if_congr Iff.rfl rfl rfl

end Step

end Cslib.Circuits.Arithmetic.Separation.GroupProgram

end
