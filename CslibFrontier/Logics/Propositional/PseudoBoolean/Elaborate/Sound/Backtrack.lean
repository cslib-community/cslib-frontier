/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Invariant
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Propagation

/-!
# Soundness of backtracking, deletion, root rebuilding, and negation removal

Proves `backtrack_spec`, `kill_spec`, `rebuilt_spec`, `removeTail_snd`, and `removal_spec`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Sound

open PBConstr

/-! ### Backtracking -/

private theorem ByteArray.get!_set!_zero (b : ByteArray) (i c : ℕ) :
    (b.set! i 0).get! c = if c = i then 0 else b.get! c := by
  obtain ⟨data⟩ := b
  simp only [ByteArray.get!, ByteArray.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hc : c = i
  · subst hc
    by_cases hl : c < data.size
    · simp [hl]
    · simp only [hl, ↓reduceIte, Option.getD_none]
      rfl
  · simp [hc, Ne.symm hc]

private theorem getElem!_pop {α : Type} [Inhabited α] (a : Array α) {c : ℕ}
    (hc : c + 1 < a.size) : a.pop[c]! = a[c]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_pop]
  rw [ite_eq_left (show c < a.size - 1 by omega)]

private theorem getElem!_shrink {α : Type} [Inhabited α] (a : Array α) {n c : ℕ} (hc : c < n) :
    (a.shrink n)[c]! = a[c]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.shrink_eq_take]
  congr 1
  rw [Array.take_eq_extract, Array.getElem?_extract]
  split
  · simp
  · rename_i h'
    rw [Array.getElem?_eq_none (by omega)]

private theorem bind_forIn_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : Array α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (f a b).run.value) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run := by
  rw [← Array.forIn_toList]
  have go : ∀ (l : List α) (b : β),
      (∀ a ∈ l, ∀ b', P b' → P (f a b').run.value) → P b → P (forIn l b f).run := by
    intro l
    induction l with
    | nil =>
      intro b _ hb
      simpa using hb
    | cons a as ih =>
      intro b hl hb
      rw [List.forIn_cons]
      have h1 := hl a List.mem_cons_self b hb
      cases h : f a b with
      | done b' =>
        rw [h] at h1
        exact h1
      | yield b' =>
        rw [h] at h1
        exact ih b' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h1
  exact hg _ (go xs.toList init (fun a ha => hf a (by simpa using ha)) h0)

/-- The values of the codes are those of the first `i` trail entries. -/
private def VP (s : EState) (v : ByteArray) (i : ℕ) : Prop :=
  v.size = 2 * s.vars.size ∧ ∀ ℓ, ℓ < 2 * s.vars.size →
    v.get! ℓ = if ℓ ∈ s.asg.trail.toList.take i then 1
      else if ℓ ^^^ 1 ∈ s.asg.trail.toList.take i then 2 else 0

/-- The slack counters of the live constraints are their slacks on the first `j` trail
entries. -/
private def SP (s : EState) (G : ℕ → Option PBConstr) (sl : Array ℤ) (j : ℕ) : Prop :=
  sl.size = s.cons.size ∧ ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    sl[c]! = VeriPB.slack (tlits s.vars s.asg.trail j) pc

private theorem restore (os : Array ℕ) : ∀ (m k : ℕ) (sl : Array ℤ), os.size - k = m →
    (EState.undo.restore os k sl).size = sl.size ∧ ∀ c, c < sl.size →
      (EState.undo.restore os k sl)[c]! =
        sl[c]! + ((((pairsL (os.toList.drop k)).filter (·.1 == c)).map (·.2)).sum : ℕ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k sl hm
    rw [EState.undo.restore]
    split
    · rename_i hk
      have hd : os.toList.drop k = os[k] :: os[k + 1] :: os.toList.drop (k + 2) := by
        rw [List.drop_eq_getElem_cons (by
            simp only [Array.length_toList]
            omega),
          List.drop_eq_getElem_cons (by
            simp only [Array.length_toList]
            omega)]
        simp
      obtain ⟨h1, h2⟩ := ih (os.size - (k + 2)) (by omega) (k + 2) _ rfl
      refine ⟨by
        rw [h1]
        simp, fun c hc => ?_⟩
      rw [h2 c (by simpa using hc), hd, Array.getElem!_eq_getD (xs := sl.modify _ _),
        Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        getElem!_pos os k (by omega), getElem!_pos os (k + 1) hk,
        Array.getElem!_eq_getD (xs := sl), Array.getD_eq_getD_getElem?]
      simp only [pairsL, List.filter_cons]
      by_cases hc' : os[k] = c
      · simp [hc', Array.getElem?_eq_getElem hc]
        omega
      · simp [hc']
    · refine ⟨rfl, fun c _ => ?_⟩
      rw [pairsL_short (by
        simp only [List.length_drop, Array.length_toList]
        omega)]
      simp

private theorem VP_step {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {i : ℕ}
    (hi : i < s.asg.trail.size) {v : ByteArray} (hv : VP s v (i + 1)) :
    VP s ((v.set! s.asg.trail[i]! 0).set! (s.asg.trail[i]! ^^^ 1) 0) i := by
  rw [getElem!_pos s.asg.trail i hi]
  have ht : s.asg.trail[i] < 2 * s.vars.size := h.asg.trail_lt _ (Array.getElem_mem hi)
  have hnt : s.asg.trail[i] ∉ s.asg.trail.toList.take i := fun hm =>
    var_notin h.asg hi hm rfl
  have hntx : s.asg.trail[i] ^^^ 1 ∉ s.asg.trail.toList.take i := fun hm =>
    var_notin h.asg hi hm (by simp [Nat.xor_div_two])
  refine ⟨(ByteArray.size_set! _ _ _).trans ((ByteArray.size_set! _ _ _).trans hv.1),
    fun ℓ hℓ => ?_⟩
  rw [ByteArray.get!_set!_zero, ByteArray.get!_set!_zero]
  by_cases h1 : ℓ = s.asg.trail[i] ^^^ 1
  · subst h1
    simp [hntx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, hnt]
  · by_cases h2 : ℓ = s.asg.trail[i]
    · subst h2
      simp [h1, hnt, hntx]
    · have h3 : ℓ ^^^ 1 ≠ s.asg.trail[i] := fun e =>
        h1 (by rw [← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
      rw [hv.2 ℓ hℓ, List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
      simp [h1, h2, h3]

private theorem SP_step {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {i : ℕ}
    (hi : i < s.asg.trail.size) {sl : Array ℤ} (hs : SP s G sl (min s.qhead (i + 1))) :
    SP s G (if i < s.qhead then EState.undo.restore s.occ[s.asg.trail[i]! ^^^ 1]! 0 sl
      else sl) (min s.qhead i) := by
  rw [getElem!_pos s.asg.trail i hi]
  split
  · rename_i hq
    rw [show min s.qhead (i + 1) = i + 1 by omega] at hs
    rw [show min s.qhead i = i by omega]
    obtain ⟨hr1, hr2⟩ := restore s.occ[s.asg.trail[i] ^^^ 1]! _ 0 sl rfl
    refine ⟨hr1 ▸ hs.1, fun c pc hG hreg => ?_⟩
    have hc : c < sl.size := by
      rw [hs.1]
      exact (h.live_pos hG).2
    have hw := h.occ_exact c pc hG hreg (s.asg.trail[i] ^^^ 1)
    simp only [wsum, psum] at hw
    have hss := slack_succ h.nodup h.asg hi (h.rep c pc hG) (reg_clause_false hreg)
    rw [getElem!_pos s.asg.trail i hi] at hss
    rw [hr2 c hc, List.drop_zero, hs.2 c pc hG hreg, hss, hw]
    omega
  · rename_i hq
    rwa [show min s.qhead (i + 1) = min s.qhead i by omega] at hs

private theorem undo_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {n : ℕ} :
    ∀ (i : ℕ) (v : ByteArray) (sl : Array ℤ), n ≤ i → i ≤ s.asg.trail.size →
      VP s v i → SP s G sl (min s.qhead i) →
      ∃ sl' v', EState.undo s.occ s.qhead n i sl { s.asg with value := v } =
          (sl', { s.asg with value := v', trail := s.asg.trail.take n }) ∧
        VP s v' n ∧ SP s G sl' (min s.qhead n) := by
  intro i
  induction i with
  | zero =>
    intro v sl hn _ hv hs
    have : n = 0 := by omega
    subst this
    rw [EState.undo]
    exact ⟨sl, v, by simp, hv, hs⟩
  | succ i ih =>
    intro v sl hn hi hv hs
    by_cases hlt : n < i + 1
    · rw [EState.undo]
      simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
      exact ih _ _ (by omega) (by omega) (VP_step h (by omega) hv) (SP_step h (by omega) hs)
    · have : n = i + 1 := by omega
      subst this
      rw [EState.undo]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact ⟨sl, v, by simp, hv, hs⟩

theorem backtrack_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {n : ℕ} (hn : n ≤ s.asg.trail.size) :
    let r := s.backtrack n
    (∃ slack asg, r = { s with slack, asg, qhead := min s.qhead n }) ∧ InvCore r G ∧
    SlackOk r G ∧ r.asg.trail = s.asg.trail.take n ∧ r.asg.reason = s.asg.reason := by
  have hV0 : VP s s.asg.value s.asg.trail.size :=
    ⟨h.asg.value_size, fun ℓ hℓ => by
      simpa only [Array.mem_def, List.take_of_length_le (Nat.le_of_eq Array.length_toList)]
        using h.asg.value_eq ℓ hℓ⟩
  have hS0 : SP s G s.slack (min s.qhead s.asg.trail.size) :=
    ⟨h.slack_size, by simpa only [Nat.min_eq_left h.qhead_le] using slackOk_iff.1 hs⟩
  obtain ⟨sl', v', hU, hV, hS⟩ := undo_inv h s.asg.trail.size s.asg.value s.slack hn le_rfl hV0 hS0
  have hb : s.backtrack n =
      { s with slack := sl', asg := { s.asg with value := v', trail := s.asg.trail.take n },
               qhead := min s.qhead n } := by
    have key : ∀ t : EState, t.backtrack n =
        { t with slack := (EState.undo t.occ t.qhead n t.asg.trail.size t.slack t.asg).1,
                 asg := (EState.undo t.occ t.qhead n t.asg.trail.size t.slack t.asg).2,
                 qhead := min t.qhead n } := by
      intro t
      cases t
      rfl
    rw [key, hU]
  have toList_take : (s.asg.trail.take n).toList = s.asg.trail.toList.take n := by simp
  dsimp only
  rw [hb]
  refine ⟨⟨_, _, rfl⟩,
    { h with
      asg := ?_
      qhead_le := by grind [Array.shrink_eq_take, Array.size_shrink]
      slack_size := hS.1 },
    ?_, rfl, rfl⟩
  · refine ⟨hV.1, h.asg.reason_size, h.asg.tpos_size,
      fun ℓ hℓ => h.asg.trail_lt ℓ
        (Array.mem_def.2 (List.mem_of_mem_take (toList_take ▸ Array.mem_def.1 hℓ))),
      toList_take ▸ h.asg.nodup.sublist ((List.take_sublist _ _).map _),
      fun ℓ hℓ => by simpa [Array.mem_def, toList_take] using hV.2 ℓ hℓ, fun k hk => ?_⟩
    have hk' : k < s.asg.trail.size := by
      dsimp only at hk
      rw [← Array.shrink_eq_take, Array.size_shrink] at hk
      omega
    simpa [← Array.shrink_eq_take, Array.getElem_shrink] using h.asg.tpos_eq k hk'
  · refine slackOk_iff.2 fun c pc hG hreg => ?_
    rw [hS.2 c pc hG hreg]
    unfold tlits
    simp only [toList_take, List.take_take, Nat.min_eq_left (Nat.min_le_right _ _)]

/-! ### Deletion and root rebuilding -/

/-- **Deleting a constraint** keeps the invariant for the constraints left. -/
theorem kill_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (i : ℕ) :
    Inv (s.kill i) (Function.update G i none) ∧ (s.kill i).cons = s.cons := by
  have hG : ∀ c pc, Function.update G i none c = some pc → c ≠ i ∧ G c = some pc := fun c pc hc =>
    if hci : c = i then by
      subst hci
      simp at hc
    else ⟨hci, by simpa [Function.update, hci] using hc⟩
  let s' : EState := { s with alive := s.alive.set! i 0 }
  have hcore : InvCore s' (Function.update G i none) := {
    h.toInvCore with
    alive_size := by
      simp only [s', ByteArray.size_set!]
      exact h.alive_size
    alive0 := by
      simp only [s', ByteArray.get!_set!_zero]
      split <;> simp [h.alive0]
    live := fun c => by
      simp only [s', ByteArray.get!_set!_zero]
      by_cases hci : c = i
      · subst hci
        simp
      · simp only [hci, ↓reduceIte, Function.update, dite_false]
        exact h.live c
    rep := fun c pc hc => h.rep c pc (hG c pc hc).2
    occ_name := fun ℓ p hp =>
      ⟨(h.occ_name ℓ p hp).1, fun hp' => (h.occ_name ℓ p hp).2 <| by
        simp only [s', ByteArray.get!_set!_zero] at hp'
        split at hp'
        · exact absurd rfl hp'
        · exact hp'⟩
    occ_exact := fun c pc hc => h.occ_exact c pc (hG c pc hc).2
    watch_count := fun c pc hc => h.watch_count c pc (hG c pc hc).2 }
  have hslack : SlackOk s' (Function.update G i none) :=
    slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 h.slack c pc (hG c pc hc).2 hreg
  refine ⟨?_, by
    unfold EState.kill
    dsimp only
    split <;> rfl⟩
  unfold EState.kill
  dsimp only
  split
  · exact Inv.of_dirty { hcore with }
      (slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 hslack c pc hc hreg) rfl
  · rename_i hn
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hn
    exact { hcore with
      slack := hslack, rootLen := h.rootLen, rr := h.rr
      chain := fun hd => chainFrom_iff.2 fun k hk hm => by
        obtain ⟨pc, hpc, hF⟩ := chainFrom_iff.1 (h.chain hd) k hk hm
        have hne : s.asg.reason[s.asg.trail[k] / 2]! ≠ i := fun he => h.rr hd k hk (he ▸ hn.1)
        exact ⟨pc, by simpa [Function.update, hne] using hpc, hF⟩
      conflict := fun hd => conflOk_iff.2 fun k hk => by
        obtain ⟨pc, hpc, hsl⟩ := conflOk_iff.1 (h.conflict hd) k hk
        have hne : k ≠ i := fun he => hn.2 (he ▸ hk)
        exact ⟨pc, by simpa [Function.update, hne] using hpc, hsl⟩ }

/-- **Rebuilding the root level** establishes the invariant. -/
private theorem rebuild_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) :
    Inv s.rebuild G ∧ s.rebuild.cons = s.cons ∧ s.rebuild.dirty = false := by
  obtain ⟨⟨sl0, a0, hb⟩, hbI, hbS, hbt, -⟩ := backtrack_spec h hs (Nat.zero_le s.asg.trail.size)
  simp only [EState.rebuild, Id.run]
  generalize s.backtrack 0 = s₁ at hb hbI hbS hbt ⊢
  have hcons : s₁.cons = s.cons := by rw [hb]
  have ht0 : s₁.asg.trail.size = 0 := hbt ▸ by simp
  let P (st : EState × Option ℕ) : Prop :=
    InvCore st.1 G ∧ SlackOk st.1 G ∧ ChainFrom st.1.vars G 0 st.1.asg ∧
    ConflOk st.1.vars G st.1.asg.trail st.2 ∧ st.1.cons = s.cons ∧ st.1.alive = s₁.alive ∧
    st.1.rootReason.size = s₁.rootReason.size ∧ ∀ i ∈ st.1.roots, s₁.alive.get! i ≠ 0
  refine bind_forIn_inv P (fun r => Inv r G ∧ r.cons = s.cons ∧ r.dirty = false)
    ⟨{ hbI with
        rr_size := by simpa only [ByteArray.size, Array.size_replicate] using hbI.rr_size
        roots := fun i hi => hbI.roots i (Array.mem_filter.1 hi).1 },
      slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 hbS c pc hc hreg,
      chainFrom_iff.2 fun k hk => absurd hk (by simp [ht0]), ConflOk.none, hcons, rfl,
      by simp only [ByteArray.size, Array.size_replicate],
      fun i hi => by simpa using (Array.mem_filter.1 hi).2⟩ ?_
    (fun ⟨st, cf⟩ ⟨hI, hS, hC, hK, hc, _, _, _⟩ =>
      let ⟨⟨_, hm⟩, _⟩ := markRootReasons_spec st 0
      ⟨Inv.of_mark hI hS hC (fun _ _ h => absurd h (Nat.not_lt_zero _))
          (conflOk_iff.1 hK) false, by simpa [hm] using hc, rfl⟩)
  rintro i hi ⟨st, cf⟩ ⟨hI, hS, hC, hK, hc, ha, hr, hroots⟩
  simp only at hI hS hC hK hc ha hr hroots ⊢
  have hil := hc.symm ▸ hcons ▸ hbI.roots i (Array.mem_filter.1 hi).1
  have hal : st.alive.get! i ≠ 0 := ha.symm ▸ by simpa using (Array.mem_filter.1 hi).2
  obtain ⟨pc, hG⟩ := Option.isSome_iff_exists.1 ((hI.live i).2 ⟨hil.1, hal⟩)
  have hrep := hI.rep i pc hG
  have hprop : ∀ st' : EState, InvCore st' G → SlackOk st' G → ChainFrom st'.vars G 0 st'.asg →
      st'.cons = st.cons → st'.alive = st.alive → st'.rootReason = st.rootReason →
      st'.roots = st.roots → P st'.propagate := fun st' hI' hS' hC' h1 h2 h3 h4 =>
    let hp := propagate_spec hI' hS'
    let ⟨epv, epc, epa, epo, epr, _, _⟩ := hp.static_eq
    ⟨hp.core, hp.slack, epv.symm ▸ hC'.ext hp.ext hp.chain, epv.symm ▸ hp.confl,
      epc.trans (h1.trans hc), epa.trans (h2.trans ha), epr ▸ h3 ▸ hr,
      by simpa [epo, h4] using hroots⟩
  cases cf with
  | some k0 => exact ⟨hI, hS, hC, hK, hc, ha, hr, hroots⟩
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    cases hcl : st.cons[i]!.clause with
    | false =>
      have hreg : reg st.cons[i]! = true := by
        simpa [reg, hcl] using hil.2.resolve_left (by simp [hcl])
      have hsl : VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc ≤ st.slack[i]! :=
        (slackOk_iff.1 hS i pc hG hreg) ▸ slack_anti tlits_take_sub pc
      by_cases hneg : st.slack[i]! < 0
      · exact ite_eq_left (by simpa [hcl] using hneg) ▸ ⟨hI, hS, hC, ConflOk.some hG
          (show VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc < 0 by omega),
          hc, ha, hr, hroots⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hneg, Bool.not_false]
        obtain ⟨ha', he, hn⟩ := propagatePB_spec hI.nodup hI.asg hrep hcl hG hsl
        obtain ⟨hI', hS'⟩ := InvCore.asg_ext hI hS ha' he
        exact hprop _ hI' hS' (hC.ext he hn) rfl rfl rfl rfl
    | true =>
      obtain ⟨-, -, h0⟩ := hrep.clause hcl
      have hsl := slack_le_coeffSum (tlits st.vars st.asg.trail st.asg.trail.size) pc
      by_cases hneg : st.cons[i]!.slack0 < 0
      · exact ite_eq_left (by simpa [hcl] using hneg) ▸ ⟨hI, hS, hC, ConflOk.some hG
          (show VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc < 0 by omega),
          hc, ha, hr, hroots⟩
      · simp only [↓reduceIte, hneg, Bool.not_true, Bool.false_eq_true]
        exact hprop st hI hS hC rfl rfl rfl rfl

/-- The state `rupHints` and `extend` start from: the root level rebuilt if it must be. -/
theorem rebuilt_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) :
    Inv (if s.dirty = true then s.rebuild else s) G ∧
      (if s.dirty = true then s.rebuild else s).cons = s.cons ∧
      (if s.dirty = true then s.rebuild else s).dirty = false := by
  split
  · exact rebuild_spec h.toInvCore h.slack
  · rename_i hd
    exact ⟨h, rfl, by simpa using hd⟩

/-! ### Removing the negation of a `rup` step -/

private theorem pop2_flatL {o : Array ℕ} {L : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h : o.toList = flatL (L ++ [p])) : o.pop.pop.toList = flatL L := by
  rw [Array.toList_pop, Array.toList_pop, h, flatL_append]
  simp [flatL]

/-- Popping one pair from the list of the code of each term removes the pairs of the negation. -/
private theorem popAll (PA : ℕ → List (ℕ × ℕ)) : ∀ (l : List (ℕ × ℕ)) (st : EState),
    (∀ x ∈ l, x.2 < st.occ.size) →
    (∀ ℓ : ℕ, ∃ PB : List (ℕ × ℕ), st.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧
      PB.length = (l.filter (·.2 == ℓ)).length) →
    let r := l.foldl (fun b x => { b with occ := b.occ.modify x.2 fun x => x.pop.pop }) st
    (∃ occ, r = { st with occ := occ }) ∧ r.occ.size = st.occ.size ∧
      ∀ ℓ : ℕ, r.occ[ℓ]!.toList = flatL (PA ℓ)
  | [], st, _, h => by
    refine ⟨⟨st.occ, rfl⟩, rfl, fun ℓ => ?_⟩
    obtain ⟨PB, h1, h2⟩ := h ℓ
    simp only [List.filter_nil, List.length_nil, List.length_eq_zero_iff] at h2
    simpa [h2] using h1
  | x :: l, st, hx, h => by
    let st' : EState := { st with occ := st.occ.modify x.2 fun x => x.pop.pop }
    have hst' : ∀ ℓ : ℕ, ∃ PB : List (ℕ × ℕ), st'.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧
        PB.length = (l.filter (·.2 == ℓ)).length := by
      intro ℓ
      obtain ⟨PB, h1, h2⟩ := h ℓ
      by_cases hℓ : x.2 = ℓ
      · subst hℓ
        have hne : PB ≠ [] := by
          intro he
          simp [he] at h2
        obtain ⟨PB', p, rfl⟩ := List.eq_nil_or_concat PB |>.resolve_left hne
        refine ⟨PB', ?_, ?_⟩
        · simp only [st', Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            Array.getElem?_modify]
          have hlt := hx x List.mem_cons_self
          rw [Array.getElem?_eq_getElem hlt]
          simp only [↓reduceIte, Option.map_some, Option.getD_some]
          rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem hlt] at h1
          simp only [Option.getD_some] at h1
          exact pop2_flatL (by rw [h1, List.concat_eq_append, List.append_assoc])
        · simp at h2 ⊢
          omega
      · refine ⟨PB, ?_, ?_⟩
        · simp only [st', Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
            Array.getElem?_modify, hℓ, ↓reduceIte] at h1 ⊢
          exact h1
        · simpa [hℓ] using h2
    obtain ⟨⟨occ, hocc⟩, hsz, hr⟩ := popAll PA l st' (fun y hy => by
      simpa [st'] using hx y (List.mem_cons_of_mem _ hy)) hst'
    exact ⟨⟨occ, by simpa [st'] using hocc⟩, by simpa [st'] using hsz, hr⟩

/-- Popping the last record preserves the record layout invariant. -/
private theorem removeNeg_layout {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s (Function.update G i (some pc))) (hi1 : 1 ≤ i) (hi : i + 1 = s.cons.size) :
    ∀ c, 1 ≤ c → c < s.cons.pop.size → s.cons.pop[c]!.start = s.cpos.pop[c]! ∧
      s.cons.pop[c]!.start + s.cons.pop[c]!.size =
        if c + 1 < s.cons.pop.size then s.cpos.pop[c + 1]!
        else (s.lits.shrink s.cons[i]!.start).size := by
  have hst : s.cons[i]!.start ≤ s.lits.size := by
    have := range_end h.layout _ i rfl hi1 (by omega)
    omega
  have hlsz : (s.lits.shrink s.cons[i]!.start).size = s.cons[i]!.start := by
    simp
    omega
  intro c h1 hc
  simp only [Array.size_pop] at hc
  rw [getElem!_pop _ (by omega),
    getElem!_pop _ (h.cpos_size ▸ show c + 1 < s.cons.size by omega)]
  obtain ⟨l1, l2⟩ := h.layout c h1 (by omega)
  refine ⟨l1, ?_⟩
  rw [l2, ite_eq_left (show c + 1 < s.cons.size by omega)]
  by_cases hci : c + 1 < s.cons.pop.size
  · rw [ite_eq_left hci,
      getElem!_pop _ (h.cpos_size ▸ show c + 1 + 1 < s.cons.size by
        simp only [Array.size_pop] at hci
        omega)]
  · rw [ite_eq_right hci, hlsz, show c + 1 = i by
        simp only [Array.size_pop] at hci
        omega,
      ← (h.layout i hi1 (by omega)).1]

/-- **Removing the negation**, the last constraint, once its occurrences are popped. -/
private theorem removeNeg_core {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    {occ : Array (Array ℕ)} {PA : ℕ → List (ℕ × ℕ)} {st : ℕ}
    (h : InvCore s (Function.update G i (some pc)))
    (hS : SlackOk s (Function.update G i (some pc)))
    (hGi : G i = none) (hi1 : 1 ≤ i) (hi : i + 1 = s.cons.size)
    (hcl : s.cons[i]!.clause = false) (hroots : ∀ j ∈ s.roots, j ≠ i) (hst : s.cons[i]!.start = st)
    (hos : occ.size = s.occ.size)
    (hocc : ∀ ℓ : ℕ, occ[ℓ]!.toList = flatL (PA ℓ) ∧ (∀ p ∈ PA ℓ, p.1 ≠ i) ∧
      ∃ PB : List (ℕ × ℕ), s.occ[ℓ]!.toList = flatL (PA ℓ ++ PB) ∧ ∀ p ∈ PB, p.1 = i) :
    InvCore { s with occ := occ
                     cons := s.cons.pop
                     cpos := s.cpos.pop
                     alive := s.alive.set! i 0
                     lits := s.lits.shrink st
                     coeffs := s.coeffs.shrink st
                     slack := s.slack.pop } G ∧
    SlackOk { s with occ := occ
                     cons := s.cons.pop
                     cpos := s.cpos.pop
                     alive := s.alive.set! i 0
                     lits := s.lits.shrink st
                     coeffs := s.coeffs.shrink st
                     slack := s.slack.pop } G := by
  subst hst
  have hupd : ∀ c pc', G c = some pc' → Function.update G i (some pc) c = some pc' :=
    fun _ _ => update_some_of hGi
  have hne : ∀ c pc', G c = some pc' → c ≠ i := fun _ _ hc he =>
    absurd (he ▸ hc) (by simp [hGi])
  have hlive : ∀ c pc', G c = some pc' → 1 ≤ c ∧ c < i := fun c pc' hc => by
    grind [h.live_pos (hupd c pc' hc), hne c pc' hc]
  have hcons : ∀ c, c < i → s.cons.pop[c]! = s.cons[c]! := fun c hc => getElem!_pop _ (by omega)
  have hrange : ∀ c, 1 ≤ c → c < i → s.cons[c]!.start + s.cons[c]!.size ≤ s.cons[i]!.start :=
    fun c h1 hc => range_le h.layout h1 i hc (by omega)
  have hcongr : ∀ c, 1 ≤ c → c < i →
      stored (s.lits.shrink s.cons[i]!.start) (s.coeffs.shrink s.cons[i]!.start) s.cons[c]! =
        stored s.lits s.coeffs s.cons[c]! ∧
      scodes (s.lits.shrink s.cons[i]!.start) s.cons[c]! = scodes s.lits s.cons[c]! :=
    fun c h1 hc => stored_congr fun k _ hk => by
      have := hrange c h1 hc
      exact ⟨getElem!_shrink _ (by omega), getElem!_shrink _ (by omega)⟩
  have hwsum : ∀ c pc', G c = some pc' → ∀ ℓ : ℕ, wsum c occ[ℓ]! = wsum c s.occ[ℓ]! :=
    fun c pc' hc ℓ => by
      obtain ⟨h0, -, PB, h1, h2⟩ := hocc ℓ
      have hnil : PB.filter (·.1 == c) = [] :=
        List.filter_eq_nil_iff.2 fun p hp => by
          simpa [beq_iff_eq] using h2 p hp ▸ (hne c pc' hc).symm
      simp [wsum, psum, h0, h1, pairsL_flatL, hnil]
  refine ⟨{ h with
    occ_size := hos ▸ h.occ_size
    cons_pos := by simpa only [Array.size_pop, ← hi, Nat.add_sub_cancel] using hi1
    cpos_size := by simp [h.cpos_size]
    slack_size := by simp [h.slack_size]
    alive_size := by
      simpa only [ByteArray.size_set!, Array.size_pop] using
        Nat.le_trans (Nat.sub_le _ _) h.alive_size
    rr_size := by simpa only [Array.size_pop] using Nat.le_trans (Nat.sub_le _ _) h.rr_size
    coeffs_size := by simp [h.coeffs_size]
    layout := removeNeg_layout h hi1 hi
    alive0 := by simp [ByteArray.get!_set!_zero, show (0 : ℕ) ≠ i by omega, h.alive0]
    live := fun c => by
      by_cases hci : c = i
      · subst hci
        simp [Array.size_pop, ByteArray.get!_set!_zero, hGi]
      · have := h.live c
        simp only [Function.update, hci, dite_false] at this
        simpa [Array.size_pop, ByteArray.get!_set!_zero, hci, this] using
          and_congr_left' (show c < s.cons.size ↔ c < s.cons.size - 1 by omega)
    rep := fun c pc' hc => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      obtain ⟨e1, e2⟩ := hcongr c h1 hc'
      exact hcons c hc' ▸ rep_congr (h.rep c pc' (hupd c pc' hc)) e1 e2
    occ_even := fun ℓ => by
      rw [← Array.length_toList, (hocc ℓ).1]
      exact flatL_even _
    occ_name := fun ℓ p hp => by
      obtain ⟨h0, hpa, PB, h1, -⟩ := hocc ℓ
      rw [h0, pairsL_flatL] at hp
      obtain ⟨hlt, hreg⟩ := h.occ_name ℓ p
        (by simpa [h1, pairsL_flatL] using List.mem_append_left PB hp)
      have hpi := hpa p hp
      refine ⟨by grind, fun ha => ?_⟩
      rw [hcons _ (by omega)]
      exact hreg (by simpa [ByteArray.get!_set!_zero, hpi] using ha)
    occ_exact := fun c pc' hc hreg ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      rw [hcons c hc'] at hreg ⊢
      rw [hwsum c pc' hc, (hcongr c h1 hc').1]
      exact h.occ_exact c pc' (hupd c pc' hc) hreg ℓ
    watch_name := fun ℓ c hc => by
      obtain ⟨h1, h2⟩ := h.watch_name ℓ c hc
      have : c ≠ i := fun he => by simp [he, hcl] at h2
      exact ⟨by grind, hcons c (by omega) ▸ h2⟩
    watch_count := fun c pc' hc hcc ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      rw [hcons c hc'] at hcc ⊢
      have hsz2 := ((h.rep c pc' (hupd c pc' hc)).clause hcc).2.1
      have := hrange c h1 hc'
      rw [getElem!_shrink _ (by omega), getElem!_shrink _ (by omega)]
      exact h.watch_count c pc' (hupd c pc' hc) hcc ℓ
    roots := fun j hj => by
      obtain ⟨h1, h2⟩ := h.roots j hj
      have := hroots j hj
      exact ⟨by grind, hcons j (by omega) ▸ h2⟩ }, ?_⟩
  refine slackOk_iff.2 fun c pc' hc hreg => ?_
  obtain ⟨-, hc'⟩ := hlive c pc' hc
  rw [getElem!_pop _ (h.slack_size ▸ show c + 1 < s.cons.size by omega)]
  exact slackOk_iff.1 hS c pc' (hupd c pc' hc) (hcons c hc' ▸ hreg)

theorem removeTail_snd (s : EState) (ts : Array (ℕ × ℕ)) (d i start : ℕ)
    (res : Option (Array Hint)) : (s.removeTail ts d i start res).2 = res := by
  unfold EState.removeTail
  simp only [Id.run]
  split <;> rfl

/-- **Removing the negation** after backtracking restores the invariant of the database. -/
theorem removal_spec {s₁ s₆ : EState} {G : ℕ → Option PBConstr} {neg : PBConstr}
    {ts : Array (ℕ × ℕ)} {d start : ℕ} {res : Option (Array Hint)}
    (h₁ : Inv s₁ G) (hd₁ : s₁.dirty = false)
    (hGi : G s₁.cons.size = none)
    (hI₆ : InvCore s₆ (Function.update G s₁.cons.size (some neg)))
    (hS₆ : SlackOk s₆ (Function.update G s₁.cons.size (some neg)))
    (he : AsgExt s₁.asg s₆.asg) (hv : s₁.vars.toList <+: s₆.vars.toList)
    (hcons : s₆.cons = s₁.cons.push s₆.cons[s₁.cons.size]!)
    (hcl : s₆.cons[s₁.cons.size]!.clause = false) (hst : s₆.cons[s₁.cons.size]!.start = start)
    (hrr : ∀ j, j ≠ s₁.cons.size → s₆.rootReason.get! j = s₁.rootReason.get! j)
    (hrl : s₆.rootLen = s₁.rootLen)
    (hrc6 : s₆.rootConflict = s₁.rootConflict) (hroots : s₆.roots = s₁.roots)
    (hocc : ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), s₆.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s₁.cons.size) ∧ (∀ p ∈ PB, p.1 = s₁.cons.size) ∧
      PB.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0)
    (hts : ∀ p ∈ ts, p.2 < s₆.occ.size) :
    Inv ((s₆.backtrack s₁.rootLen).removeTail ts d s₁.cons.size start res).1 G ∧
    ((s₆.backtrack s₁.rootLen).removeTail ts d s₁.cons.size start res).1.cons = s₁.cons := by
  have hrl₁ := h₁.rootLen hd₁
  obtain ⟨⟨sl7, as7, h7⟩, hI₇, hS₇, ht₇, hre₇⟩ :=
    backtrack_spec hI₆ hS₆ (hrl₁ ▸ he.size_le)
  generalize s₆.backtrack s₁.rootLen = s₇ at h7 hI₇ hS₇ ht₇ hre₇ ⊢
  have ho7 : s₇.occ = s₆.occ := by rw [h7]
  have hc7 : s₇.cons = s₆.cons := by rw [h7]
  choose PA PB hPA using hocc
  have htr : s₇.asg.trail = s₁.asg.trail := ht₇.trans (hrl₁ ▸ he.take_eq)
  have hfin : ∀ occ : Array (Array ℕ), occ.size = s₇.occ.size →
      (∀ ℓ : ℕ, occ[ℓ]!.toList = flatL (PA ℓ)) →
      Inv { s₇ with occ := occ, cons := s₇.cons.pop, cpos := s₇.cpos.pop,
                    alive := s₇.alive.set! s₁.cons.size 0, lits := s₇.lits.shrink start,
                    coeffs := s₇.coeffs.shrink start, slack := s₇.slack.pop } G ∧
      s₇.cons.pop = s₁.cons := fun occ hsz hF => by
    obtain ⟨hc, hs⟩ := removeNeg_core (s := s₇) (occ := occ) (PA := PA) (st := start) hI₇ hS₇
      hGi h₁.cons_pos ((congrArg Array.size (hc7.trans hcons)).trans (Array.size_push ..)).symm
      (hc7 ▸ hcl) (fun j hj => Nat.ne_of_lt (h₁.roots j (hroots ▸ congrArg (·.roots) h7 ▸ hj)).1)
      (hc7 ▸ hst) hsz
      (fun ℓ => ⟨hF ℓ, (hPA ℓ).2.1, PB ℓ, ho7 ▸ (hPA ℓ).1, (hPA ℓ).2.2.1⟩)
    exact ⟨Inv.of_root h₁ hd₁ hc hs (h7 ▸ hrl) (h7 ▸ hrc6) htr
      (fun ℓ hℓ => hre₇.symm ▸ (asgExt_iff.1 he).2 ℓ hℓ) (h7 ▸ hv)
      (fun j hj => h7 ▸ hrr j (Nat.ne_of_lt ((h₁.live j).1 hj).1)),
      (congrArg Array.pop (hc7.trans hcons)).trans (Array.pop_push ..)⟩
  unfold EState.removeTail
  simp only [Id.run]
  split
  · rename_i hd
    rw [Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList]
    have hpop := popAll PA ts.toList s₇ (fun x hx => ho7 ▸ hts x (by simpa using hx))
      (fun ℓ => ⟨PB ℓ, ho7 ▸ (hPA ℓ).1, by rw [(hPA ℓ).2.2.2, ite_eq_left hd]⟩)
    generalize ts.toList.foldl (fun b x => { b with occ := b.occ.modify x.2 fun x => x.pop.pop })
      s₇ = F at hpop ⊢
    obtain ⟨⟨occ, rfl⟩, hsz, hF⟩ := hpop
    exact hfin occ hsz hF
  · rename_i hd
    refine hfin s₇.occ rfl fun ℓ => ?_
    have h0 : PB ℓ = [] := List.length_eq_zero_iff.1 (by rw [(hPA ℓ).2.2.2, ite_eq_right hd])
    simpa [h0, ho7] using (hPA ℓ).1

end Cslib.Logic.PL.VeriPB.Elab.Sound

end
