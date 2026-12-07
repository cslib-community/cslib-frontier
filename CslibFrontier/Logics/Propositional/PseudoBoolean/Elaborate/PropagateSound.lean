/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
import CslibFrontier.Foundations.Data.Array.QSort
import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete
-- The proofs read the engine's private state and transitions (`EState`, `propLoop`, …).
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate

/-!
# Soundness of the propagation engine of the VeriPB elaborator

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) turns the hintless `rup C;` of the augmented format
into a hinted kernel step, with the hints its propagation engine finds
(`Cslib.Logic.PL.VeriPB.Elab.Engine.rupHints`). The kernel checks those hints when the step
reaches the kernel proof, but trimming drops the steps that nothing uses, and for those the
engine's verdict is all there is. This file proves the verdict sound: when the engine reports a
conflict for the negation of `C`, then `C` follows from the engine's constraints by reverse unit
propagation in the kernel's sense (`Cslib.Logic.PL.VeriPB.rup`), along some list of hints.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built e D`: the engine `e` is built from
  `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations (`add`, `kill`, `rupHints`,
  `extend`), and `D` gives the kernel hint and the constraint of each engine index added and not
  deleted since.

## Main results

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rupHints_sound`: if `rupHints neg` returns hints, then
  some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from `neg`
  and a database holding the constraints of `D` under their hints to a conflict.
* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rup_of_rupHints`: the same for `neg` the kernel's
  negation of `C`: `Cslib.Logic.PL.VeriPB.rup db C hs = true` for some `hs`.

The list of hints of these theorems is the reasons of the entries of the engine's trail, in trail
order, then the conflicting constraint (`Cslib.Logic.PL.VeriPB.rupHints_of_forces`). It need not be
the list `rupHints` returns, which keeps only the reasons the conflict needs; that the returned
list replays as well is not proved here.

## Proof

The engine's state (`Cslib.Logic.PL.VeriPB.Elab.EState`, private to its module) is related to the
constraints `G` of its live engine indices by an invariant, `Inv`:
* literal codes decode injectively to literals of the variables met (`dec`);
* the values agree with the trail, which assigns each variable once;
* each record represents its constraint: the codes of its terms with positive coefficients, and,
  for a constraint propagating through its slack counter, the coefficients too (`Rep`);
* the occurrence lists hold, for each live constraint with a slack counter, exactly its
  coefficients on each literal, and its counter is its slack on the processed part of the trail;
* a live clause is watched by a literal at most as often as the literal occurs among its first two
  terms;
* unless the root level is to be rebuilt, the entries of the trail are forced by live reasons,
  marked as root reasons, and a recorded root conflict is real.

Each operation keeps it (`add_spec`, `kill_spec`, `rebuild_spec`, `rupHints_spec`, `extend_spec`),
through the propagation loops (`propagate_spec`, with `pbLoop_spec` for the slack counters and
`watchLoop_spec` for the clauses), backtracking (`backtrack_spec`) and the addition and removal of
constraints (`pushCons_spec`, `checkFresh_spec`, `removal_spec`). A conflict is then a chain of
forced literals ending in a constraint of negative slack, and such a chain replays under the
kernel's propagation (`Cslib.Logic.PL.VeriPB.Forces.propagate`), since the kernel's slack only
falls as its trail grows.

The proofs need the engine's private definitions, hence the `import all` of its module; they live
here rather than beside the engine so that the engine's file stays readable and proof edits do not
rebuild its clients.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-! ### Arrays and byte arrays -/

private theorem getElem!_eq {α : Type} [Inhabited α] (a : Array α) (i : ℕ) :
    a[i]! = a[i]?.getD default := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

private theorem ByteArray.get!_eq (b : ByteArray) (i : ℕ) : b.get! i = b.data[i]! := by
  cases b; rfl

private theorem ByteArray.data_set! (b : ByteArray) (i : ℕ) (v : UInt8) :
    (b.set! i v).data = b.data.set! i v := by
  cases b; rfl

/-- A byte read after a write. -/
private theorem ByteArray.get!_set! (b : ByteArray) (i j : ℕ) (v : UInt8) :
    (b.set! i v).get! j = if i = j ∧ i < b.size then v else b.get! j := by
  simp only [ByteArray.get!_eq, ByteArray.data_set!, getElem!_eq, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, ← ByteArray.size_data]
  split_ifs <;> grind

private theorem ByteArray.get!_push (b : ByteArray) (j : ℕ) (v : UInt8) :
    (b.push v).get! j = if j = b.size then v else b.get! j := by
  simp only [ByteArray.get!_eq, ByteArray.data_push, getElem!_eq, Array.getElem?_push,
    ← ByteArray.size_data]
  split_ifs <;> simp

private theorem ByteArray.get!_ge (b : ByteArray) {j : ℕ} (h : b.size ≤ j) : b.get! j = 0 := by
  rw [ByteArray.get!_eq, getElem!_eq, Array.getElem?_eq_none (by rw [ByteArray.size_data]; exact h)]
  rfl

private theorem ByteArray.get!_set!_zero (b : ByteArray) (i c : ℕ) :
    (b.set! i 0).get! c = if c = i then 0 else b.get! c := by
  rw [ByteArray.get!_set!]
  by_cases hc : c = i
  · subst hc
    by_cases hl : c < b.size
    · simp [hl]
    · simp [hl, ByteArray.get!_ge _ (Nat.le_of_not_lt hl)]
  · simp [hc, Ne.symm hc]

private theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [getElem!_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split_ifs <;> grind

private theorem getElem!_set {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α)
    (hi : i < a.size) : (a.set i v hi)[j]! = if i = j then v else a[j]! := by
  simp only [getElem!_eq, Array.getElem?_set]
  split_ifs <;> grind

private theorem getElem!_set!_of_lt {α : Type} [Inhabited α] (a : Array α) {i : ℕ}
    (hi : i < a.size) (j : ℕ) (v : α) : (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [getElem!_set!]; simp only [hi, and_true]

private theorem filter_beq_eq_nil {α β : Type} [DecidableEq β] {l : List α} {f : α → β} {x : β}
    (h : ∀ a ∈ l, f a ≠ x) : l.filter (f · == x) = [] :=
  List.filter_eq_nil_iff.2 fun a ha => by simpa [beq_iff_eq] using h a ha

private theorem getElem!_push {α : Type} [Inhabited α] (a : Array α) (x : α) (i : ℕ) :
    (a.push x)[i]! = if i = a.size then x else a[i]! := by
  simp only [getElem!_eq, Array.getElem?_push]; split <;> rfl

private theorem getElem!_pop {α : Type} [Inhabited α] (a : Array α) {c : ℕ}
    (hc : c + 1 < a.size) : a.pop[c]! = a[c]! := by
  simp only [getElem!_eq, Array.getElem?_pop]
  rw [ite_eq_left (show c < a.size - 1 by omega)]

private theorem getElem!_shrink {α : Type} [Inhabited α] (a : Array α) {n c : ℕ} (hc : c < n) :
    (a.shrink n)[c]! = a[c]! := by
  simp only [getElem!_eq, Array.shrink_eq_take]
  congr 1
  rw [Array.take_eq_extract, Array.getElem?_extract]
  split
  · simp
  · rename_i h'; rw [Array.getElem?_eq_none (by omega)]

private theorem getElem?_swapIfInBounds {α : Type} (a : Array α) (i j k : ℕ) :
    (a.swapIfInBounds i j)[k]? =
      if i < a.size ∧ j < a.size then (if k = i then a[j]? else if k = j then a[i]? else a[k]?)
      else a[k]? := by
  by_cases hi : i < a.size <;> by_cases hj : j < a.size
  · rw [Array.swapIfInBounds_def]; simp only [hi, hj, dite_true]
    rw [Array.getElem?_swap]; grind
  all_goals simp [Array.swapIfInBounds_def, hi, hj]

/-- A pure `Id` `forIn` loop with a conditional update is a `List.foldl`. -/
private theorem forIn_ite_yield {α β : Type} (p : α → β → Prop) [∀ a b, Decidable (p a b)]
    (f : α → β → β) (L : List α) (init : β) :
    forIn (m := Id) L init (fun a b =>
      if p a b then pure (.yield (f a b)) else pure (.yield b)) =
    pure (L.foldl (fun b a => if p a b then f a b else b) init) := by
  have h : (fun a b => if p a b then (pure (.yield (f a b)) : Id (ForInStep β))
      else pure (.yield b)) =
      fun a b => pure (.yield (if p a b then f a b else b)) := by
    funext a b; split <;> rfl
  rw [h, List.forIn_pure_yield_eq_foldl]

/-! ### Literal codes -/

private theorem xor_one_div_two (ℓ : ℕ) : (ℓ ^^^ 1) / 2 = ℓ / 2 := by
  rw [Nat.xor_div_two]; simp

private theorem xor_one_mod_two (ℓ : ℕ) : (ℓ ^^^ 1) % 2 = (ℓ + 1) % 2 := by
  have := @Nat.xor_mod_two_eq_one ℓ 1; grind

private theorem xor_one_xor_one (ℓ : ℕ) : ℓ ^^^ 1 ^^^ 1 = ℓ := by
  rw [Nat.xor_assoc]; simp

private theorem xor_one_ne (ℓ : ℕ) : ℓ ^^^ 1 ≠ ℓ := fun h => by
  have := xor_one_mod_two ℓ; rw [h] at this; omega

private theorem xor_one_lt {ℓ n : ℕ} : ℓ ^^^ 1 < 2 * n ↔ ℓ < 2 * n := by
  have := xor_one_div_two ℓ; omega

/-- Two codes on the same variable with the same sign are equal. -/
private theorem code_eq {ℓ m : ℕ} (h1 : ℓ / 2 = m / 2) (h2 : ℓ % 2 = m % 2) : ℓ = m := by omega

/-- Codes on the same variable are equal or opposite. -/
private theorem code_eq_or_xor {ℓ m : ℕ} (h : ℓ / 2 = m / 2) : m = ℓ ∨ m = ℓ ^^^ 1 := by
  have h1 := xor_one_div_two ℓ
  have h2 := xor_one_mod_two ℓ
  by_cases hm : m % 2 = ℓ % 2
  · exact Or.inl (code_eq h.symm hm)
  · exact Or.inr (code_eq (by omega) (by omega))

/-- The literal of a code: `2 i` is the `i`-th variable met, `2 i + 1` its negation. -/
private def dec (vars : Array ℕ) (ℓ : ℕ) : Literal ℕ := (vars[ℓ / 2]!, ℓ % 2 == 0)

private theorem dec_xor (vars : Array ℕ) (ℓ : ℕ) :
    dec vars (ℓ ^^^ 1) = Std.Sat.Literal.negate (dec vars ℓ) := by
  simp only [dec, xor_one_div_two, Std.Sat.Literal.negate, xor_one_mod_two]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h <;> simp [h, Nat.add_mod]

/-- Decoding is injective on the codes of the variables met. -/
private theorem dec_inj {vars : Array ℕ} (hv : vars.toList.Nodup) {ℓ m : ℕ}
    (hℓ : ℓ < 2 * vars.size) (hm : m < 2 * vars.size) (h : dec vars ℓ = dec vars m) : ℓ = m := by
  simp only [dec, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hi : ℓ / 2 < vars.size := by omega
  have hj : m / 2 < vars.size := by omega
  rw [getElem!_pos vars _ hi, getElem!_pos vars _ hj] at h1
  have := (List.Nodup.getElem_inj_iff hv (i := ℓ / 2) (j := m / 2) (hi := by simpa using hi)
    (hj := by simpa using hj)).1 (by simpa using h1)
  refine code_eq this ?_
  rcases Nat.mod_two_eq_zero_or_one ℓ with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one m with b | b <;>
    simp_all

/-- The literals of the first `k` entries of a trail of codes. -/
private def tlits (vars : Array ℕ) (trail : Array ℕ) (k : ℕ) : List (Literal ℕ) :=
  (trail.toList.take k).map (dec vars)

/-- Membership of a decoded literal in a decoded trail is membership of the code. -/
private theorem dec_mem_tlits {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k : ℕ) :
    dec vars ℓ ∈ tlits vars trail k ↔ ℓ ∈ trail.toList.take k := by
  simp only [tlits, List.mem_map]
  constructor
  · rintro ⟨m, hm, he⟩
    have hm' : m < 2 * vars.size := ht m (by simpa using List.mem_of_mem_take hm)
    rw [dec_inj hv hℓ hm' he.symm]; exact hm
  · exact fun h => ⟨ℓ, h, rfl⟩

/-- Codes of the variables met decode the same once more variables are met. -/
private theorem dec_ext {vars vars' : Array ℕ} (h : vars.toList <+: vars'.toList) {ℓ : ℕ}
    (hℓ : ℓ < 2 * vars.size) : dec vars' ℓ = dec vars ℓ := by
  have hi : ℓ / 2 < vars.size := by omega
  have hi' : ℓ / 2 < vars'.size := by
    have := h.length_le; simp only [Array.length_toList] at this; omega
  simp only [dec]
  rw [getElem!_pos vars _ hi, getElem!_pos vars' _ hi']
  congr 1
  have := h.getElem (i := ℓ / 2) (by simpa using hi)
  simpa using this.symm

private theorem tlits_ext {vars vars' trail : Array ℕ} (h : vars.toList <+: vars'.toList)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) (k : ℕ) : tlits vars' trail k = tlits vars trail k := by
  simp only [tlits]
  refine List.map_congr_left fun m hm => dec_ext h (ht m ?_)
  simpa using List.mem_of_mem_take hm

private theorem tlits_take_sub {vars trail : Array ℕ} {k : ℕ} :
    ∀ l ∈ tlits vars trail k, l ∈ tlits vars trail trail.size := by
  intro l hl
  simp only [tlits, List.mem_map] at hl ⊢
  obtain ⟨m, hm, rfl⟩ := hl
  exact ⟨m, by rw [List.take_of_length_le (by simp)]; exact List.mem_of_mem_take hm, rfl⟩

private theorem take_succ {a : Array ℕ} {i : ℕ} (hi : i < a.size) :
    a.toList.take (i + 1) = a.toList.take i ++ [a[i]] := by
  simp [List.take_add_one, hi]

private theorem tlits_succ {vars trail : Array ℕ} {i : ℕ} (hi : i < trail.size) :
    tlits vars trail (i + 1) = tlits vars trail i ++ [dec vars trail[i]] := by
  simp [tlits, take_succ hi]

/-! ### The invariant -/

/-- The consecutive pairs of a list. -/
private def pairsL : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: pairsL r
  | _ => []

/-- The total of the second components of the pairs of `os` naming `c`. -/
private def wsum (c : ℕ) (os : Array ℕ) : ℕ :=
  (((pairsL os.toList).filter (·.1 == c)).map (·.2)).sum

/-- The terms of `c` with positive coefficients. -/
private def posTerms (c : PBConstr) : List (ℕ × Literal ℕ) := c.terms.filter (0 < ·.1)

/-- The terms the engine stores for the record `r`: coefficient and literal code by position. -/
private def stored (lits coeffs : Array ℕ) (r : CRec) : List (ℕ × ℕ) :=
  (List.range r.size).map fun k => (coeffs[r.start + k]!, lits[r.start + k]!)

/-- The codes at positions `[p, p + k)`. -/
private def seg (L : Array ℕ) (p k : ℕ) : List ℕ :=
  (List.range k).map fun t => L[p + t]!

/-- The literal codes the engine stores for the record `r`. -/
private abbrev scodes (lits : Array ℕ) (r : CRec) : List ℕ := seg lits r.start r.size

/-- The record `r` propagates through slack counters. -/
private def reg (r : CRec) : Bool := !r.clause && decide (0 < r.degree)

private theorem reg_clause_false {r : CRec} (h : reg r = true) : r.clause = false := by
  simp only [reg, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

private theorem reg_of_clause {r : CRec} (h : r.clause = true) : reg r = false := by
  simp [reg, h]

/-- A recorded conflict `cf` names a live constraint with negative slack on the full trail. -/
private def ConflOk (vars : Array ℕ) (G : ℕ → Option PBConstr) (trail : Array ℕ)
    (cf : Option ℕ) : Prop :=
  ∀ k, cf = some k → ∃ pc, G k = some pc ∧ VeriPB.slack (tlits vars trail trail.size) pc < 0

private theorem ConflOk.none {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ} :
    ConflOk vars G trail none := fun _ h => by cases h

private theorem ConflOk.some {vars : Array ℕ} {G : ℕ → Option PBConstr} {trail : Array ℕ}
    {k : ℕ} {pc : PBConstr} (hG : G k = some pc)
    (hsl : VeriPB.slack (tlits vars trail trail.size) pc < 0) :
    ConflOk vars G trail (some k) := fun _ h => by cases h; exact ⟨pc, hG, hsl⟩

/-- The assignment carried by a `Hot` loop result. -/
private abbrev Hot.asg (h : Hot) : Asg := ⟨h.value, h.reason, h.tpos, h.trail⟩

/-- A list of pairs, flattened. -/
private def flatL : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatL ps

/-- Every occurrence list is either unchanged or compacted by dropping dead constraints. -/
private def OccFiltered (alive : ByteArray) (occ occ' : Array (Array ℕ)) : Prop :=
  ∀ ℓ : ℕ, occ'[ℓ]! = occ[ℓ]! ∨
    occ'[ℓ]!.toList = flatL ((pairsL occ[ℓ]!.toList).filter fun p => alive.get! p.1 != 0)

private theorem OccFiltered.refl (alive : ByteArray) (occ : Array (Array ℕ)) :
    OccFiltered alive occ occ := fun _ => Or.inl rfl

/-- The engine record `r`, with the term arrays, represents the constraint `pc`: the same degree
and the codes of its terms with positive coefficients; for a constraint propagating through its
slack, the same coefficients too; for a clause, a positive degree, two terms at least, and a
slack of the empty trail at least the true one. -/
private structure Rep (vars lits coeffs : Array ℕ) (r : CRec) (pc : PBConstr) : Prop where
  degree : r.degree = pc.degree
  lt : ∀ ℓ ∈ scodes lits r, ℓ < 2 * vars.size
  codes : ((scodes lits r).map (dec vars)).Perm ((posTerms pc).map (·.2))
  terms : r.clause = false →
    ((stored lits coeffs r).map fun p => (p.1, dec vars p.2)).Perm (posTerms pc)
  clause : r.clause = true →
    0 < pc.degree ∧ 2 ≤ r.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ r.slack0

/-- A well-formed assignment over `n` variables: values agree with the trail, which assigns each
variable at most once, and the trail positions are recorded. -/
private structure AsgOk (n : ℕ) (a : Asg) : Prop where
  value_size : a.value.size = 2 * n
  reason_size : a.reason.size = n
  tpos_size : a.tpos.size = n
  trail_lt : ∀ ℓ ∈ a.trail, ℓ < 2 * n
  nodup : (a.trail.toList.map (· / 2)).Nodup
  value_eq : ∀ ℓ, ℓ < 2 * n →
    a.value.get! ℓ = if ℓ ∈ a.trail then 1 else if ℓ ^^^ 1 ∈ a.trail then 2 else 0
  tpos_eq : ∀ k (hk : k < a.trail.size), a.tpos[a.trail[k] / 2]! = k

/-- A code and its negation are not both on the trail. -/
private theorem not_both {n : ℕ} {a : Asg} (h : AsgOk n a) {m : ℕ} (hm : m ∈ a.trail)
    (hm' : m ^^^ 1 ∈ a.trail) : False := by
  have := List.inj_on_of_nodup_map h.nodup (Array.mem_def.1 hm) (Array.mem_def.1 hm')
    (xor_one_div_two m).symm
  exact xor_one_ne m this.symm

/-- Every trail entry from `m` on is forced, on the entries before it, by its reason. -/
private def ChainFrom (vars : Array ℕ) (G : ℕ → Option PBConstr) (m : ℕ) (a : Asg) : Prop :=
  ∀ k (hk : k < a.trail.size), m ≤ k → ∃ pc, G a.reason[a.trail[k] / 2]! = some pc ∧
    Forces (tlits vars a.trail k) pc (dec vars a.trail[k])

/-- `a'` extends the trail of `a`, keeping the reasons of its entries. -/
private def AsgExt (a a' : Asg) : Prop :=
  a.trail.toList <+: a'.trail.toList ∧ ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!

/-- The structural invariant of the engine, relative to the constraints `G` of its live engine
indices. -/
private structure InvCore (s : EState) (G : ℕ → Option PBConstr) : Prop where
  nodup : s.vars.toList.Nodup
  idx_some : ∀ x i, s.varIdx[x]? = some i → i < s.vars.size ∧ s.vars[i]! = x
  idx_mem : ∀ i, i < s.vars.size → s.varIdx[s.vars[i]!]? = some i
  asg : AsgOk s.vars.size s.asg
  watches_size : s.watches.size = 2 * s.vars.size
  occ_size : s.occ.size = 2 * s.vars.size
  qhead_le : s.qhead ≤ s.asg.trail.size
  cons_pos : 1 ≤ s.cons.size
  cpos_size : s.cpos.size = s.cons.size
  slack_size : s.slack.size = s.cons.size
  alive_size : s.cons.size ≤ s.alive.size
  rr_size : s.cons.size ≤ s.rootReason.size
  coeffs_size : s.coeffs.size = s.lits.size
  layout : ∀ c, 1 ≤ c → c < s.cons.size → s.cons[c]!.start = s.cpos[c]! ∧
    s.cons[c]!.start + s.cons[c]!.size =
      if c + 1 < s.cons.size then s.cpos[c + 1]! else s.lits.size
  alive0 : s.alive.get! 0 = 0
  live : ∀ c, (G c).isSome ↔ c < s.cons.size ∧ s.alive.get! c ≠ 0
  rep : ∀ c pc, G c = some pc → Rep s.vars s.lits s.coeffs s.cons[c]! pc
  occ_even : ∀ ℓ : ℕ, s.occ[ℓ]!.size % 2 = 0
  occ_name : ∀ ℓ : ℕ, ∀ p ∈ pairsL s.occ[ℓ]!.toList, p.1 < s.cons.size ∧
    (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true)
  occ_exact : ∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
    wsum c s.occ[ℓ]! = (((stored s.lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ s.watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    s.watches[ℓ]!.count c ≤ [s.lits[s.cons[c]!.start]!, s.lits[s.cons[c]!.start + 1]!].count ℓ
  roots : ∀ i ∈ s.roots, i < s.cons.size ∧ (s.cons[i]!.clause = true ∨ 0 < s.cons[i]!.degree)

/-- The slack counter of every live constraint propagating through it is its slack on the
processed part of the trail. -/
private def SlackOk (s : EState) (G : ℕ → Option PBConstr) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

/-- The slack counters are right, except perhaps that of the record `i`. -/
private def SlackOkBut (s : EState) (G : ℕ → Option PBConstr) (i : ℕ) : Prop :=
  ∀ c pc, G c = some pc → reg s.cons[c]! = true → c ≠ i →
    s.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc

/-- A record `i` that does not propagate through its slack counter needs no right counter. -/
private theorem SlackOkBut.of_not_reg {s : EState} {G : ℕ → Option PBConstr} {i : ℕ}
    (hs : SlackOkBut s G i) (hi : reg s.cons[i]! = false) : SlackOk s G :=
  fun c pc hc hreg => hs c pc hc hreg (by rintro rfl; rw [hi] at hreg; cases hreg)

/-- Setting the slack counter of the record `i` to its slack makes all the counters right. -/
private theorem SlackOkBut.set {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (hs : SlackOkBut s G i) (hG : G i = some pc) (hi : i < s.slack.size) :
    SlackOk { s with slack := s.slack.set! i (VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc) }
      G := by
  intro c pc' hc hreg
  by_cases hci : c = i
  · subst hci; rw [hG] at hc; cases hc; exact Array.getElem!_set!_self _ _ _ hi
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hci)]; exact hs c pc' hc hreg hci

/-- A live engine index names a record other than the dummy record `0`. -/
private theorem InvCore.live_pos {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {c : ℕ} {pc : PBConstr} (hc : G c = some pc) : 1 ≤ c ∧ c < s.cons.size := by
  have hl := (h.live c).1 (by simp [hc])
  exact ⟨Nat.pos_of_ne_zero fun he => hl.2 (he ▸ h.alive0), hl.1⟩

/-- The invariant of the engine between its operations: the structural invariant, the slack
counters and, unless the root level is to be rebuilt, a root level whose entries are forced by
live reasons, marked as root reasons, and whose conflict, if any, is real. -/
private structure Inv (s : EState) (G : ℕ → Option PBConstr) : Prop extends InvCore s G where
  slack : SlackOk s G
  rootLen : s.dirty = false → s.rootLen = s.asg.trail.size
  rr : s.dirty = false → ∀ k (hk : k < s.asg.trail.size),
    s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0
  chain : s.dirty = false → ChainFrom s.vars G 0 s.asg
  conflict : s.dirty = false → ConflOk s.vars G s.asg.trail s.rootConflict

/-- A state to be rebuilt needs only the structural invariant and the slack counters. -/
private theorem Inv.of_dirty {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hd : s.dirty = true) : Inv s G :=
  { h with
    slack := hs
    rootLen := by simp [hd]
    rr := by simp [hd]
    chain := by simp [hd]
    conflict := by simp [hd] }

/-! ### Slack through the stored terms -/

/-- Dropping the terms with a zero coefficient changes no sum of coefficients. -/
private theorem sum_posTerms (ts : List (ℕ × Literal ℕ)) (p : ℕ × Literal ℕ → Bool) :
    ((ts.filter p).map (·.1)).sum = (((ts.filter (0 < ·.1)).filter p).map (·.1)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h0 : 0 < t.1
    · by_cases hp : p t <;> simp [h0, hp, ih]
    · have : t.1 = 0 := by omega
      by_cases hp : p t <;> simp [hp, ih, this]

private theorem coeffSum_posTerms (c : PBConstr) : coeffSum (posTerms c) = coeffSum c.terms := by
  simpa [coeffSum, posTerms] using (sum_posTerms c.terms fun _ => true).symm

private theorem slack_posTerms (ρ : List (Literal ℕ)) (pc : PBConstr) :
    VeriPB.slack ρ pc =
      (coeffSum ((posTerms pc).filter fun t => !falsified ρ t) : ℤ) - pc.degree := by
  unfold VeriPB.slack coeffSum posTerms
  rw [sum_posTerms]

/-- The trail falsifies the term on the code `ℓ` exactly when it holds `ℓ ^^^ 1`. -/
private theorem falsified_dec {vars trail : Array ℕ} (hv : vars.toList.Nodup)
    (ht : ∀ m ∈ trail, m < 2 * vars.size) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (k a : ℕ) :
    falsified (tlits vars trail k) (a, dec vars ℓ) = decide (ℓ ^^^ 1 ∈ trail.toList.take k) := by
  rw [falsified, ← dec_xor]
  have := dec_mem_tlits hv ht (xor_one_lt.2 hℓ) k
  by_cases h : ℓ ^^^ 1 ∈ trail.toList.take k
  · simp [this.2 h, h]
  · simp only [h, decide_false, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact fun h' => h (this.1 h')

/-! ### Assignments -/

private theorem AsgExt.refl (a : Asg) : AsgExt a a := ⟨List.prefix_refl _, fun _ _ => rfl⟩

private theorem AsgExt.trans {a b c : Asg} (h₁ : AsgExt a b) (h₂ : AsgExt b c) : AsgExt a c :=
  ⟨h₁.1.trans h₂.1, fun ℓ hℓ => by
    rw [h₂.2 ℓ (Array.mem_def.2 (h₁.1.subset (Array.mem_def.1 hℓ))), h₁.2 ℓ hℓ]⟩

private theorem AsgExt.size_le {a b : Asg} (h : AsgExt a b) : a.trail.size ≤ b.trail.size := by
  simpa using h.1.length_le

/-- The entries of a trail prefix are those of the extended trail. -/
private theorem ext_getElem {a b : Asg} (h : AsgExt a b) {k : ℕ} (hk : k < a.trail.size) :
    b.trail[k]'(Nat.lt_of_lt_of_le hk h.size_le) = a.trail[k] := by
  have := h.1.getElem (i := k) (by simpa using hk)
  simpa using this.symm

private theorem AsgExt.take_eq {a b : Asg} (h : AsgExt a b) :
    b.trail.take a.trail.size = a.trail := by
  apply Array.toList_inj.1
  simpa using (List.prefix_iff_eq_take.1 h.1).symm

private theorem ext_tlits {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {k : ℕ}
    (hk : k ≤ a.trail.size) : tlits vars b.trail k = tlits vars a.trail k := by
  unfold tlits
  obtain ⟨t, ht⟩ := h.1
  rw [← ht, List.take_append_of_le_length (by simpa using hk)]

/-- The trail positions of an assignment hold distinct variables. -/
private theorem idx_unique {N : ℕ} {a : Asg} (h : AsgOk N a) {j k : ℕ}
    (hj : j < a.trail.size) (hk : k < a.trail.size) (he : a.trail[j] / 2 = a.trail[k] / 2) :
    j = k :=
  (List.Nodup.getElem_inj_iff h.nodup (hi := by simpa using hj) (hj := by simpa using hk)).1
    (by simpa using he)

private theorem var_notin {N : ℕ} {a : Asg} (h : AsgOk N a) {i : ℕ} (hi : i < a.trail.size)
    {m : ℕ} (hm : m ∈ a.trail.toList.take i) : m / 2 ≠ a.trail[i] / 2 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hm
  intro he
  have := idx_unique h (j := j) (k := i) (by simp at hj; omega) hi (by simpa using he)
  simp at hj; omega

/-- Extending a chain by an assignment whose new entries are forced. -/
private theorem ChainFrom.ext {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (h : ChainFrom vars G m a) (he : AsgExt a a') (hn : ChainFrom vars G a.trail.size a') :
    ChainFrom vars G m a' := by
  intro k hk hm
  by_cases hka : k < a.trail.size
  · obtain ⟨pc, hG, hF⟩ := h k hka hm
    have hmem : a.trail[k] ∈ a.trail := Array.getElem_mem hka
    refine ⟨pc, ?_, ?_⟩
    · rw [ext_getElem he hka, he.2 _ hmem]; exact hG
    · rw [ext_getElem he hka, ext_tlits he (Nat.le_of_lt hka)]; exact hF
  · exact hn k hk (by omega)

private theorem ChainFrom.of_size (vars : Array ℕ) (G : ℕ → Option PBConstr) (a : Asg) :
    ChainFrom vars G a.trail.size a := fun _ hk hm => absurd hk (by omega)

/-- An unassigned code is not on the trail, nor is its negation. -/
private theorem zero {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) : ℓ ∉ a.trail ∧ ℓ ^^^ 1 ∉ a.trail := by
  have hv0 := h.value_eq ℓ hℓ
  rw [h0] at hv0
  by_cases h1 : ℓ ∈ a.trail
  · simp [h1] at hv0
  · by_cases h2 : ℓ ^^^ 1 ∈ a.trail
    · simp [h1, h2] at hv0
    · exact ⟨h1, h2⟩

/-- An unassigned code is neither true nor false on the trail. -/
private theorem AsgOk.not_mem_of_zero {vars : Array ℕ} {a : Asg} (h : AsgOk vars.size a)
    (hv : vars.toList.Nodup) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0) :
    Std.Sat.Literal.negate (dec vars ℓ) ∉ tlits vars a.trail a.trail.size := by
  rw [← dec_xor, dec_mem_tlits hv h.trail_lt (xor_one_lt.2 hℓ)]
  exact fun hm => (zero h hℓ h0).2 (Array.mem_def.2 (List.mem_of_mem_take hm))

/-- The variable of an unassigned code is not on the trail. -/
private theorem var_ne {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) {m : ℕ} (hm : m ∈ a.trail) : m / 2 ≠ ℓ / 2 := fun he => by
  obtain ⟨h1, h2⟩ := zero h hℓ h0
  rcases code_eq_or_xor he.symm with rfl | rfl
  · exact h1 hm
  · exact h2 hm

private theorem AsgOk.assign {n : ℕ} {a : Asg} (h : AsgOk n a) {ℓ r : ℕ} (hℓ : ℓ < 2 * n)
    (h0 : a.value.get! ℓ = 0) :
    AsgOk n (a.assign ℓ r) ∧ AsgExt a (a.assign ℓ r) ∧ (a.assign ℓ r).trail = a.trail.push ℓ ∧
      (a.assign ℓ r).reason[ℓ / 2]! = r := by
  obtain ⟨hz1, hz2⟩ := zero h hℓ h0
  have hne : ∀ m ∈ a.trail, m / 2 ≠ ℓ / 2 := fun m hm => var_ne h hℓ h0 hm
  have hx : ℓ ^^^ 1 < 2 * n := xor_one_lt.2 hℓ
  have hv2 : ℓ / 2 < n := by omega
  obtain ⟨value, reason, tpos, trail⟩ := a
  obtain ⟨hvs, hrs, hts, htl, hnd, hve, htp⟩ := h
  simp only [Asg.assign]
  refine ⟨⟨by simp [hvs], by simp [hrs], by simp [hts], ?_, ?_, ?_, ?_⟩,
    ⟨by simp [List.prefix_append], ?_⟩, trivial, by rw [getElem!_set!]; simp [hrs, hv2]⟩
  · intro m hm
    rcases Array.mem_push.1 hm with hm | rfl
    · exact htl m hm
    · exact hℓ
  · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun x hx' y hy => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx'
    rw [List.mem_singleton.1 hy]
    exact hne _ (Array.mem_def.2 hm)
  · intro m hm
    rw [ByteArray.get!_set!, ByteArray.get!_set!, ByteArray.size_set!, hvs]
    by_cases h1 : m = ℓ ^^^ 1
    · subst h1
      have : ℓ ^^^ 1 ∉ trail.push ℓ := by
        rw [Array.mem_push]; rintro (h' | h'); exacts [hz2 h', xor_one_ne ℓ h']
      have h3 : ℓ ^^^ 1 ^^^ 1 ∈ trail.push ℓ := by rw [xor_one_xor_one]; exact Array.mem_push_self
      simp [hx, this, h3]
    · by_cases h2 : m = ℓ
      · rw [h2]; simp [xor_one_ne ℓ, hℓ]
      · have h3 : m ^^^ 1 ≠ ℓ := fun e => h1 (by rw [← e, xor_one_xor_one])
        simp only [show ¬(ℓ ^^^ 1 = m) by omega, show ¬(ℓ = m) by omega, false_and, ite_false,
          Array.mem_push, h2, h3, or_false]
        exact hve m hm
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hk' : k < trail.size
    · rw [Array.getElem_push_lt hk', getElem!_set!]
      have : ℓ / 2 ≠ trail[k] / 2 := fun e => hne _ (Array.getElem_mem hk') e.symm
      simp [this, htp k hk']
    · have hk2 : k = trail.size := by omega
      subst hk2; rw [Array.getElem_push_eq, getElem!_set!]; simp [hts, hv2]
  · intro m hm
    rw [getElem!_set!]
    simp [show ℓ / 2 ≠ m / 2 from fun e => hne _ hm e.symm]

private theorem AsgOk.assign_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (h : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    ChainFrom vars G a.trail.size (a.assign ℓ r) := by
  obtain ⟨-, -, ht, hr⟩ := h.assign (r := r) hℓ h0
  intro k hk hm
  have hk2 : k = a.trail.size := by simp only [ht, Array.size_push] at hk; omega
  subst hk2
  refine ⟨pc, by simp [ht, hr, hG], ?_⟩
  have htl : tlits vars (a.assign ℓ r).trail a.trail.size = tlits vars a.trail a.trail.size := by
    simp [tlits, ht, List.take_of_length_le]
  rw [htl]; simpa [ht] using hF

/-- A valid assignment extension whose new trail entries are all forced. -/
private structure AsgProgress (vars : Array ℕ) (G : ℕ → Option PBConstr) (a a' : Asg) :
    Prop where
  ok : AsgOk vars.size a'
  ext : AsgExt a a'
  chain : ChainFrom vars G a.trail.size a'

private theorem AsgProgress.refl {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) : AsgProgress vars G a a :=
  ⟨ha, AsgExt.refl a, ChainFrom.of_size vars G a⟩

private theorem AsgProgress.trans {vars : Array ℕ} {G : ℕ → Option PBConstr} {a b c : Asg}
    (h1 : AsgProgress vars G a b) (h2 : AsgProgress vars G b c) : AsgProgress vars G a c :=
  ⟨h2.ok, h1.ext.trans h2.ext, h1.chain.ext h2.ext h2.chain⟩

private theorem AsgProgress.assign {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    (ha : AsgOk vars.size a) {ℓ r : ℕ} (hℓ : ℓ < 2 * vars.size) (h0 : a.value.get! ℓ = 0)
    {pc : PBConstr} (hG : G r = some pc)
    (hF : Forces (tlits vars a.trail a.trail.size) pc (dec vars ℓ)) :
    AsgProgress vars G a (a.assign ℓ r) := by
  obtain ⟨h1, h2, -, -⟩ := ha.assign (r := r) hℓ h0
  exact ⟨h1, h2, ha.assign_chain hℓ h0 hG hF⟩

/-! ### Propagation -/

private theorem mem_stored_of_range {lits coeffs : Array ℕ} {r : CRec} {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, lits[k]!) ∈ stored lits coeffs r ∧ lits[k]! ∈ scodes lits r := by
  have e : r.start + (k - r.start) = k := by omega
  refine ⟨?_, ?_⟩
  · simp only [stored, List.mem_map, List.mem_range]; exact ⟨k - r.start, by omega, by rw [e]⟩
  · simp only [scodes, seg, List.mem_map, List.mem_range]; exact ⟨k - r.start, by omega, by rw [e]⟩

/-- A stored term of a constraint propagating through its slack is a term of the constraint. -/
private theorem term_mem {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) {k : ℕ} (h1 : r.start ≤ k)
    (h2 : k < r.start + r.size) :
    (coeffs[k]!, dec vars lits[k]!) ∈ pc.terms ∧ lits[k]! < 2 * vars.size := by
  obtain ⟨hm, hs⟩ := mem_stored_of_range (lits := lits) (coeffs := coeffs) h1 h2
  refine ⟨?_, hrep.lt _ hs⟩
  have : (coeffs[k]!, dec vars lits[k]!) ∈ posTerms pc :=
    (hrep.terms hcl).mem_iff.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
  exact List.mem_of_mem_filter this

private theorem tlits_sub {vars t : Array ℕ} {k k' : ℕ} (h : k ≤ k') {l : Literal ℕ}
    (hl : l ∈ tlits vars t k) : l ∈ tlits vars t k' := by
  unfold tlits at *
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  refine List.mem_map.2 ⟨m, ?_, rfl⟩
  have : List.take k t.toList = List.take k (List.take k' t.toList) := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [this] at hm; exact List.mem_of_mem_take hm

/-- The literals of a trail are among those of an extension. -/
private theorem tlits_ext_sub {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) {l : Literal ℕ}
    (hl : l ∈ tlits vars a.trail a.trail.size) : l ∈ tlits vars b.trail b.trail.size := by
  rw [← ext_tlits h (le_refl _)] at hl
  exact tlits_sub h.size_le hl

/-- The slack falls along an extension. -/
private theorem slack_ext {vars : Array ℕ} {a b : Asg} (h : AsgExt a b) (pc : PBConstr) :
    VeriPB.slack (tlits vars b.trail b.trail.size) pc ≤
      VeriPB.slack (tlits vars a.trail a.trail.size) pc :=
  slack_anti (fun _ hl => tlits_ext_sub h hl) pc

private theorem go {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {pc : PBConstr}
    (hv : vars.toList.Nodup) (hrep : Rep vars lits coeffs cons[c]! pc)
    (hcl : cons[c]!.clause = false) (hG : G c = some pc) :
    ∀ n k (a : Asg), cons[c]!.start + cons[c]!.size - k = n → cons[c]!.start ≤ k →
      AsgOk vars.size a → VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl →
      AsgProgress vars G a
        (propagatePB.go lits coeffs c sl (cons[c]!.start + cons[c]!.size) k a)
  | 0, k, a, hn, _, ha, _ => by
    rw [propagatePB.go]; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · exact AsgProgress.refl ha
  | n + 1, k, a, hn, hk, ha, hsl => by
    rw [propagatePB.go]; split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hmem, hlt⟩ := term_mem hrep hcl hk h.1
      have h1 : AsgProgress vars G a (if (litVal a.value lits[k]! == 0) = true then
          a.assign lits[k]! c else a) := by
        by_cases hz : a.value.get! lits[k]! = 0
        · simp only [litVal, hz, beq_self_eq_true, ↓reduceIte]
          exact AsgProgress.assign ha hlt hz hG ⟨ha.not_mem_of_zero hv hlt hz, _, hmem, by omega⟩
        · simp only [litVal, beq_iff_eq, hz, ↓reduceIte]
          exact AsgProgress.refl ha
      exact h1.trans (go hv hrep hcl hG n (k + 1) _ (by omega) (by omega) h1.ok
        (le_trans (slack_ext h1.ext pc) hsl))
    · exact AsgProgress.refl ha

private theorem propagatePB_spec {vars : Array ℕ} {G : ℕ → Option PBConstr} {cons : Array CRec}
    {lits coeffs : Array ℕ} {c : ℕ} {sl : ℤ} {a : Asg} {pc : PBConstr}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a)
    (hrep : Rep vars lits coeffs cons[c]! pc) (hcl : cons[c]!.clause = false)
    (hG : G c = some pc) (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc ≤ sl) :
    AsgProgress vars G a (Elab.propagatePB cons lits coeffs c sl a) :=
  go hv hrep hcl hG _ _ a rfl le_rfl ha hsl

private theorem pairsL_drop (l : List ℕ) (i : ℕ) (h : i + 1 < l.length) :
    pairsL (l.drop i) = (l[i], l[i + 1]) :: pairsL (l.drop (i + 2)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  rfl

private theorem pairsL_short {l : List ℕ} (h : l.length ≤ 1) : pairsL l = [] := by
  match l, h with
  | [], _ => rfl
  | [_], _ => rfl

private theorem flatL_append (A B : List (ℕ × ℕ)) : flatL (A ++ B) = flatL A ++ flatL B := by
  induction A with
  | nil => rfl
  | cons p A ih => simp [flatL, ih]

/-- The total of the second components of the pairs naming `c`. -/
private def psum (c : ℕ) (P : List (ℕ × ℕ)) : ℕ := ((P.filter (·.1 == c)).map (·.2)).sum

private theorem psum_append (c : ℕ) (A B : List (ℕ × ℕ)) :
    psum c (A ++ B) = psum c A + psum c B := by
  simp [psum, List.filter_append]

private theorem psum_single (c : ℕ) (p : ℕ × ℕ) :
    psum c [p] = if p.1 = c then p.2 else 0 := by
  by_cases h : p.1 = c <;> simp [psum, h]

private theorem mem_scodes {lits coeffs : Array ℕ} {r : CRec} {p : ℕ × ℕ}
    (hp : p ∈ stored lits coeffs r) : p.2 ∈ scodes lits r := by
  unfold stored at hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
  exact List.mem_map.2 ⟨k, hk, rfl⟩

/-- The coefficients of a constraint on a literal are those its stored terms put on the code. -/
private theorem sum_lit {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) (hv : vars.toList.Nodup)
    {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) :
    ((pc.terms.filter (·.2 == dec vars ℓ)).map (·.1)).sum =
      (((stored lits coeffs r).filter (·.2 == ℓ)).map (·.1)).sum := by
  rw [sum_posTerms, ← posTerms,
    ← (((hrep.terms hcl).filter (·.2 == dec vars ℓ)).map (·.1)).sum_nat, List.filter_map,
    List.map_map]
  have hf : (stored lits coeffs r).filter
      ((fun t => t.2 == dec vars ℓ) ∘ fun p => (p.1, dec vars p.2)) =
      (stored lits coeffs r).filter (·.2 == ℓ) := List.filter_congr fun p hp => by
    have hp2 : p.2 < 2 * vars.size := hrep.lt _ (mem_scodes hp)
    simp only [Function.comp_apply]
    by_cases he : p.2 = ℓ
    · simp [he]
    · have : dec vars p.2 ≠ dec vars ℓ := fun h => he (dec_inj hv hp2 hℓ h)
      simp [he, this]
  rw [hf]
  simp [Function.comp_def]

/-- Processing the trail entry at `q` lowers the slack by the coefficients of the terms on the
negation of its literal. -/
private theorem slack_succ {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    {q : ℕ} (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hq : q < a.trail.size)
    (hrep : Rep vars lits coeffs r pc) (hcl : r.clause = false) :
    VeriPB.slack (tlits vars a.trail (q + 1)) pc = VeriPB.slack (tlits vars a.trail q) pc -
      (((stored lits coeffs r).filter (·.2 == a.trail[q]! ^^^ 1)).map (·.1)).sum := by
  have htq : a.trail[q] < 2 * vars.size := ha.trail_lt _ (Array.getElem_mem hq)
  have hm : dec vars a.trail[q] ∉ tlits vars a.trail q := by
    rw [dec_mem_tlits hv ha.trail_lt htq]; exact fun hm => var_notin ha hq hm rfl
  rw [tlits_succ hq, slack_append_singleton hm]
  congr 2
  rw [getElem!_pos a.trail q hq, ← dec_xor]
  exact sum_lit hrep hcl hv (xor_one_lt.2 htq)

private theorem take_set_set (os : Array ℕ) (j c w : ℕ) (hj : j + 1 < os.size) :
    ((os.set! j c).set! (j + 1) w).toList.take (j + 2) = os.toList.take j ++ [c, w] := by
  apply List.ext_getElem?
  intro t
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_take,
    List.getElem?_set, List.getElem?_append, List.length_take, List.getElem?_cons,
    List.getElem?_nil]
  grind

/-- The postcondition of the slack-counter propagation loop on `h`. -/
private structure PBPost (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (h : Hot) : Prop where
  lits : h.lits = s.lits
  watches : h.watches = s.watches
  arr : h.arr.toList = flatL ((pairsL s.occ[f]!.toList).filter fun p => s.alive.get! p.1 != 0)
  slack_size : h.slack.size = s.cons.size
  slack : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
    h.slack[c]! = VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc
  prog : AsgProgress s.vars G s.asg h.asg
  confl : ConflOk s.vars G h.trail h.confl

private theorem pbLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hq : s.qhead < s.asg.trail.size)
    (hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc - wsum c s.occ[f]!) :
    ∀ n i j (os : Array ℕ) (confl : Option ℕ) (slack : Array ℤ) (a : Asg) (P : List (ℕ × ℕ)),
    os.size - i = n → os.size = s.occ[f]!.size → (∀ t, i ≤ t → os[t]! = s.occ[f]![t]!) →
    P ++ pairsL (s.occ[f]!.toList.drop i) = pairsL s.occ[f]!.toList → j ≤ i →
    os.toList.take j = flatL (P.filter fun p => s.alive.get! p.1 != 0) →
    slack.size = s.cons.size →
    (∀ c pc, G c = some pc → reg s.cons[c]! = true →
      slack[c]! + psum c P = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc) →
    AsgProgress s.vars G s.asg a → ConflOk s.vars G a.trail confl →
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches os i j confl slack
      a.value a.reason a.tpos a.trail) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j os confl slack a P hn hsz hun hP hji htake hss hsl hap hcf
  rw [pbLoop]
  by_cases hlt : i + 1 < os.size
  · simp only [hlt, ↓reduceIte]
    have hlt0 : i + 1 < s.occ[f]!.toList.length := by simpa [← hsz] using hlt
    have hci : os[i]! = s.occ[f]!.toList[i] := by
      rw [hun i le_rfl, getElem!_pos s.occ[f]! i (by simp at hlt0; omega)]; simp
    have hwi : os[i + 1]! = s.occ[f]!.toList[i + 1] := by
      rw [hun (i + 1) (by omega), getElem!_pos s.occ[f]! (i + 1) (by simpa using hlt0)]; simp
    have hP' : (P ++ [(os[i]!, os[i + 1]!)]) ++ pairsL (s.occ[f]!.toList.drop (i + 2)) =
        pairsL s.occ[f]!.toList := by
      rw [hci, hwi, List.append_assoc, List.singleton_append, ← pairsL_drop s.occ[f]!.toList i hlt0,
        hP]
    obtain ⟨hcs, hcreg⟩ := h.occ_name f (os[i]!, os[i + 1]!) (by rw [← hP']; simp)
    simp only at hcs hcreg
    by_cases hd0 : s.alive.get! os[i]! = 0
    · simp only [hd0, beq_self_eq_true, ↓reduceIte]
      refine ih _ (by omega) (i + 2) j os confl slack a _ rfl hsz
        (fun t ht => hun t (by omega)) hP' (by omega) ?_ hss ?_ hap hcf
      · rw [htake, List.filter_append]; simp [hd0]
      · intro c pc hG hr
        have hne : os[i]! ≠ c := fun e => ((h.live c).1 (by simp [hG])).2 (e ▸ hd0)
        rw [psum_append, psum_single]; simp only [hne, ↓reduceIte, Nat.add_zero]
        exact hsl c pc hG hr
    · have hb : (s.alive.get! os[i]! == 0) = false := by simpa using hd0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pc, hGc⟩ := Option.isSome_iff_exists.1 ((h.live _).2 ⟨hcs, hd0⟩)
      have hreg := hcreg hd0
      -- The new slack of the constraint bounds its true slack from above.
      have hbound : VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤
          slack[os[i]!]! - (os[i + 1]! : ℤ) := by
        have h1 := hsl _ pc hGc hreg
        have h2 := hW _ pc hGc hreg
        have h3 : psum os[i]! P + os[i + 1]! ≤ wsum os[i]! s.occ[f]! := by
          have : wsum os[i]! s.occ[f]! = psum os[i]! (pairsL s.occ[f]!.toList) := rfl
          rw [this, ← hP', psum_append, psum_append, psum_single]; simp
        have h4 : VeriPB.slack (tlits s.vars a.trail a.trail.size) pc ≤
            VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc := by
          rw [← ext_tlits hap.ext (by omega)]
          exact slack_anti (fun _ hl => tlits_sub (by have := hap.ext.size_le; omega) hl) pc
        omega
      have hos : ∀ t, i + 2 ≤ t →
          ((os.set! j os[i]!).set! (j + 1) os[i + 1]!)[t]! = s.occ[f]![t]! :=
        fun t ht => by
          rw [getElem!_set!, getElem!_set!]
          simp only [show ¬ (j + 1 = t) by omega, show ¬ (j = t) by omega, false_and, ↓reduceIte]
          exact hun t (by omega)
      have htake' : ((os.set! j os[i]!).set! (j + 1) os[i + 1]!).toList.take (j + 2) =
          flatL ((P ++ [(os[i]!, os[i + 1]!)]).filter fun p => s.alive.get! p.1 != 0) := by
        rw [take_set_set os j _ _ (by omega), htake, List.filter_append, flatL_append]
        simp [hd0, flatL]
      have hsl' : ∀ c pc', G c = some pc' → reg s.cons[c]! = true →
          (slack.set! os[i]! (slack[os[i]!]! - (os[i + 1]! : ℤ)))[c]! +
            psum c (P ++ [(os[i]!, os[i + 1]!)]) =
            VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc' := by
        intro c pc' hG hr
        rw [getElem!_set!, psum_append, psum_single]
        by_cases hc : os[i]! = c
        · subst hc; rw [hGc] at hG; cases hG
          have := hsl _ pc hGc hr
          simp only [hss ▸ hcs, and_self, ↓reduceIte]; push_cast; omega
        · simp only [hc, false_and, ↓reduceIte, Nat.add_zero]
          exact hsl c pc' hG hr
      have step := fun cf' (a' : Asg) =>
        ih (os.size - (i + 2)) (by omega) (i + 2) (j + 2)
          ((os.set! j os[i]!).set! (j + 1) os[i + 1]!) cf'
          (slack.set! os[i]! (slack[os[i]!]! - (os[i + 1]! : ℤ))) a' _ (by simp) (by simp [hsz])
          hos hP' (by omega) htake' (by simp [hss]) hsl'
      cases confl with
      | some k0 =>
        simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact step (some k0) a hap hcf
      | none =>
        by_cases hneg : slack[os[i]!]! - (os[i + 1]! : ℤ) < 0
        · simp only [Option.isNone_none, hneg, decide_true, Bool.and_self, ↓reduceIte]
          exact step (some os[i]!) a hap (ConflOk.some hGc (by omega))
        · simp only [Option.isNone_none, hneg, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte]
          have hprog := propagatePB_spec (G := G) h.nodup hap.ok (h.rep _ pc hGc)
            (reg_clause_false hreg) hGc hbound
          exact step none (Elab.propagatePB s.cons s.lits s.coeffs os[i]!
            (slack[os[i]!]! - ↑os[i + 1]!) a) (hap.trans hprog) ConflOk.none
  · simp only [hlt, ↓reduceIte]
    have hnil : pairsL (s.occ[f]!.toList.drop i) = [] := pairsL_short (by simp; omega)
    rw [hnil, List.append_nil] at hP
    subst hP
    refine ⟨rfl, rfl, by simp only [Array.toList_shrink]; exact htake, hss, ?_, hap, hcf⟩
    intro c pc hG hr
    dsimp only
    have h1 := hsl c pc hG hr
    rw [hW c pc hG hr]
    change slack[c]! + wsum c s.occ[f]! = _ at h1
    omega

private theorem pbLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (hq : s.qhead < s.asg.trail.size) :
    let f := s.asg.trail[s.qhead]! ^^^ 1
    PBPost s G f (pbLoop s.cons s.alive s.lits s.coeffs s.watches s.occ[f]! 0 0 none s.slack
      s.asg.value s.asg.reason s.asg.tpos s.asg.trail) := by
  have hW : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
      VeriPB.slack (tlits s.vars s.asg.trail (s.qhead + 1)) pc =
        VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc -
          wsum c s.occ[s.asg.trail[s.qhead]! ^^^ 1]! :=
    fun c pc hG hr => by
      rw [slack_succ h.nodup h.asg hq (h.rep c pc hG) (reg_clause_false hr),
        h.occ_exact c pc hG hr]
  exact pbLoop_inv h hq hW _ 0 0 s.occ[_]! none s.slack s.asg [] rfl rfl (fun _ _ => rfl)
    (by simp) le_rfl (by simp [flatL]) h.slack_size
    (fun c pc hG hr => by simp [psum, hs c pc hG hr]) (AsgProgress.refl h.asg) ConflOk.none

/-! #### The clause loop -/

private theorem take_set {ws : Array ℕ} {j : ℕ} (hj : j < ws.size) (c : ℕ) :
    (ws.set! j c).toList.take (j + 1) = ws.toList.take j ++ [c] := by
  apply List.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_take,
    List.getElem?_set, List.getElem?_append, List.length_take]
  grind

private theorem drop_set {ws : Array ℕ} {i j : ℕ} (hj : j < i + 1) (c : ℕ) :
    (ws.set! j c).toList.drop (i + 1) = ws.toList.drop (i + 1) := by
  apply List.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.getElem?_drop,
    List.getElem?_set]
  grind

private theorem keepLive_toList (alive : ByteArray) :
    ∀ (n : ℕ) (ws : Array ℕ) (i j : ℕ), ws.size - i = n → j ≤ i →
      (keepLive alive ws i j).toList =
        ws.toList.take j ++ (ws.toList.drop i).filter (fun c => alive.get! c != 0)
  | 0, ws, i, j, hn, hji => by
    rw [keepLive]
    have : ¬ i < ws.size := by omega
    simp only [this, ↓reduceIte, Array.toList_shrink]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | n + 1, ws, i, j, hn, hji => by
    rw [keepLive]
    have hi : i < ws.size := by omega
    have hd : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    simp only [hi, ↓reduceIte, getElem!_pos ws i hi]
    split
    · rename_i h0
      have h0' : alive.get! ws[i] = 0 := by simpa using h0
      rw [keepLive_toList alive n ws (i + 1) j (by omega) (by omega), hd]
      simp [h0']
    · rename_i h0
      have h0' : alive.get! ws[i] ≠ 0 := by simpa using h0
      rw [keepLive_toList alive n _ (i + 1) (j + 1) (by simp; omega) (by omega),
        take_set (by omega), drop_set (by omega), hd]
      simp [h0']

/-- `nonFalse` returns the first non-false position from `k`, or `e`. -/
private theorem nonFalse_spec (lits : Array ℕ) (value : ByteArray) :
    ∀ (n k e : ℕ), e - k = n → k ≤ e →
      k ≤ nonFalse lits value k e ∧ nonFalse lits value k e ≤ e ∧
      (nonFalse lits value k e < e → litVal value lits[nonFalse lits value k e]! ≠ 2) ∧
      ∀ q, k ≤ q → q < nonFalse lits value k e → litVal value lits[q]! = 2
  | 0, k, e, hn, hk => by
    have : k = e := by omega
    subst this
    rw [nonFalse]; simp only [lt_irrefl, ↓reduceIte]
    exact ⟨le_rfl, le_rfl, fun h => h.elim, fun q h1 h2 => by omega⟩
  | n + 1, k, e, hn, hk => by
    rw [nonFalse]
    have hke : k < e := by omega
    simp only [hke, ↓reduceIte]
    split
    · rename_i h
      refine ⟨le_rfl, by omega, fun _ => by simpa using h, fun q h1 h2 => by omega⟩
    · rename_i h
      obtain ⟨h1, h2, h3, h4⟩ := nonFalse_spec lits value n (k + 1) e (by omega) (by omega)
      refine ⟨by omega, h2, h3, fun q hq1 hq2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · simpa using h
      · exact h4 q hq hq2

private theorem perm_swap_map (g : ℕ → ℕ) {n x y : ℕ} (hx : x < n) (hy : y < n) :
    ((List.range n).map fun k => g (if k = x then y else if k = y then x else k)).Perm
      ((List.range n).map g) := by
  have hτ : ((List.range n).map fun k => if k = x then y else if k = y then x else k).Perm
      (List.range n) := by
    rw [List.perm_ext_iff_of_nodup ?_ List.nodup_range]
    · intro a
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩; grind
      · intro ha
        exact ⟨if a = x then y else if a = y then x else a, by grind, by grind⟩
    · exact List.pairwise_map.2 (List.Pairwise.imp (fun {a b} h => by grind) List.nodup_range)
  have := hτ.map g
  simpa [List.map_map, Function.comp_def] using this

private theorem get_swap (lits : Array ℕ) {x y : ℕ} (hx : x < lits.size) (hy : y < lits.size)
    (q : ℕ) : (lits.swapIfInBounds x y)[q]! =
      if q = x then lits[y]! else if q = y then lits[x]! else lits[q]! := by
  simp only [getElem!_eq, getElem?_swapIfInBounds, hx, hy, and_self, ↓reduceIte]
  split_ifs <;> rfl

/-- A swap inside the range of a record permutes its codes. -/
private theorem scodes_swap {lits : Array ℕ} {r : CRec} {x y : ℕ} (hx : x < r.size)
    (hy : y < r.size) (hr : r.start + r.size ≤ lits.size) :
    (scodes (lits.swapIfInBounds (r.start + x) (r.start + y)) r).Perm (scodes lits r) := by
  have : scodes (lits.swapIfInBounds (r.start + x) (r.start + y)) r =
      (List.range r.size).map fun k =>
        (fun k => lits[r.start + k]!) (if k = x then y else if k = y then x else k) := by
    unfold scodes seg
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_range] at hk
    rw [get_swap lits (by omega) (by omega)]
    by_cases h1 : k = x
    · subst h1; simp
    · by_cases h2 : k = y
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [this]
  exact perm_swap_map (fun k => lits[r.start + k]!) hx hy

private theorem stored_congr {lits lits' coeffs coeffs' : Array ℕ} {r : CRec}
    (hk : ∀ k, r.start ≤ k → k < r.start + r.size →
      lits'[k]! = lits[k]! ∧ coeffs'[k]! = coeffs[k]!) :
    stored lits' coeffs' r = stored lits coeffs r ∧ scodes lits' r = scodes lits r := by
  constructor
  · unfold stored
    refine List.map_congr_left fun k hk' => ?_
    have := hk (r.start + k) (by omega) (by simp at hk'; omega)
    rw [this.1, this.2]
  · unfold scodes seg
    refine List.map_congr_left fun k hk' => ?_
    rw [(hk (r.start + k) (by omega) (by simp at hk'; omega)).1]

private theorem rep_congr {vars lits lits' coeffs coeffs' : Array ℕ} {r : CRec} {pc : PBConstr}
    (hr : Rep vars lits coeffs r pc) (h1 : stored lits' coeffs' r = stored lits coeffs r)
    (h2 : scodes lits' r = scodes lits r) : Rep vars lits' coeffs' r pc where
  degree := hr.degree
  lt := h2 ▸ hr.lt
  codes := h2 ▸ hr.codes
  terms := h1 ▸ hr.terms
  clause := hr.clause

/-- Ranges of later records start after the end of earlier ones. -/
private theorem range_le {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n)
    {c : ℕ} (h1 : 1 ≤ c) : ∀ c', c < c' → c' < cons.size →
      cons[c]!.start + cons[c]!.size ≤ cons[c']!.start := by
  intro c' hlt hc'
  induction c' with
  | zero => omega
  | succ m ih =>
    have hm := (hlay m (by omega) (by omega)).2
    have hm1 := (hlay (m + 1) (by omega) hc').1
    simp only [show m + 1 < cons.size from hc', ↓reduceIte] at hm
    rcases Nat.lt_or_ge c m with h | h
    · have := ih h (by omega)
      have := (hlay m (by omega) (by omega)).2
      simp only [show m + 1 < cons.size from hc', ↓reduceIte] at this
      omega
    · have : c = m := by omega
      subst this; omega

/-- Every record ends within the term arrays. -/
private theorem range_end {cons : Array CRec} {cpos : Array ℕ} {n : ℕ}
    (hlay : ∀ c, 1 ≤ c → c < cons.size → cons[c]!.start = cpos[c]! ∧
      cons[c]!.start + cons[c]!.size = if c + 1 < cons.size then cpos[c + 1]! else n) :
    ∀ (d c : ℕ), cons.size - c = d → 1 ≤ c → c < cons.size →
      cons[c]!.start + cons[c]!.size ≤ n
  | 0, c, hd, _, hc => by omega
  | d + 1, c, hd, h1, hc => by
    have := (hlay c h1 hc).2
    by_cases h : c + 1 < cons.size
    · simp only [h, ↓reduceIte] at this
      have h2 := (hlay (c + 1) (by omega) h).1
      have := range_end hlay d (c + 1) (by omega) (by omega) h
      omega
    · simp only [h, ↓reduceIte] at this; omega

/-- On a well-formed assignment, the full trail falsifies a code's term exactly when the code is
false. -/
private theorem falsified_iff {vars : Array ℕ} {a : Asg} (hv : vars.toList.Nodup)
    (ha : AsgOk vars.size a) {ℓ : ℕ} (hℓ : ℓ < 2 * vars.size) (x : ℕ) :
    falsified (tlits vars a.trail a.trail.size) (x, dec vars ℓ) = decide (a.value.get! ℓ = 2) := by
  rw [falsified_dec hv ha.trail_lt hℓ, ha.value_eq ℓ hℓ]
  have htake : a.trail.toList.take a.trail.size = a.trail.toList :=
    List.take_of_length_le (by simp)
  rw [htake]
  by_cases h1 : ℓ ∈ a.trail
  · have h2 : ℓ ^^^ 1 ∉ a.trail.toList := fun h2 => not_both ha h1 (Array.mem_def.2 h2)
    simp [h1, h2]
  · by_cases h2 : ℓ ^^^ 1 ∈ a.trail <;> simp [h1, h2]

/-- The unfalsified terms of a represented constraint are those of its non-false codes. -/
private theorem filter_perm_value {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc) :
    (((posTerms pc).filter fun t => !falsified (tlits vars a.trail a.trail.size) t).map (·.2)).Perm
      (((scodes lits r).filter fun ℓ => a.value.get! ℓ != 2).map (dec vars)) := by
  have h1 : ((posTerms pc).filter fun t =>
      !falsified (tlits vars a.trail a.trail.size) t).map (·.2) =
      ((posTerms pc).map (·.2)).filter fun L =>
        !(tlits vars a.trail a.trail.size).contains (Std.Sat.Literal.negate L) := by
    rw [List.filter_map]; rfl
  have h2 : ((scodes lits r).filter fun ℓ => a.value.get! ℓ != 2).map (dec vars) =
      ((scodes lits r).map (dec vars)).filter fun L =>
        !(tlits vars a.trail a.trail.size).contains (Std.Sat.Literal.negate L) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun ℓ hℓ => ?_
    have := falsified_iff hv ha (hrep.lt ℓ hℓ) 0
    simp only [falsified] at this
    have this' : Std.Sat.Literal.negate (dec vars ℓ) ∈ tlits vars a.trail a.trail.size ↔
        a.value.get! ℓ = 2 := by simpa using this
    by_cases hx : a.value.get! ℓ = 2 <;> simp [hx, this']
  rw [h1, h2]
  exact (hrep.codes.symm).filter _

/-- A constraint with one non-false code, unassigned, forces it. -/
private theorem slack_one {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    {o : ℕ} (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [o])
    (hd : 0 < pc.degree) :
    ∃ x, (x, dec vars o) ∈ pc.terms ∧ VeriPB.slack (tlits vars a.trail a.trail.size) pc < x := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_singleton, List.perm_singleton, List.map_eq_singleton_iff] at hp
  obtain ⟨t, ht, hto⟩ := hp
  have hmem : t ∈ posTerms pc := List.mem_of_mem_filter (ht ▸ List.mem_singleton_self t)
  refine ⟨t.1, ?_, ?_⟩
  · have := List.mem_of_mem_filter hmem
    rw [← hto]; exact this
  · rw [slack_posTerms, ht]; simp [coeffSum]; omega

/-- A constraint with no non-false code has a negative slack. -/
private theorem slack_none {vars lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr} {a : Asg}
    (hv : vars.toList.Nodup) (ha : AsgOk vars.size a) (hrep : Rep vars lits coeffs r pc)
    (hf : (scodes lits r).filter (fun ℓ => a.value.get! ℓ != 2) = [])
    (hd : 0 < pc.degree) : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0 := by
  have hp := filter_perm_value hv ha hrep
  rw [hf, List.map_nil, List.perm_nil, List.map_eq_nil_iff] at hp
  rw [slack_posTerms, hp]; simp [coeffSum]; omega

/-- The codes of a record that are true for `P`, when only its first one can be. -/
private theorem scodes_filter {lits : Array ℕ} {r : CRec} {P : ℕ → Bool} (h1 : 1 ≤ r.size)
    (hrest : ∀ k, 1 ≤ k → k < r.size → P lits[r.start + k]! = false) :
    (scodes lits r).filter P = if P lits[r.start]! then [lits[r.start]!] else [] := by
  obtain ⟨m, hm⟩ : ∃ m, r.size = m + 1 := ⟨r.size - 1, by omega⟩
  unfold scodes seg
  rw [hm, List.range_succ_eq_map]
  have hnil : ((List.range m).map fun k => lits[r.start + (k + 1)]!).filter P = [] :=
    List.filter_eq_nil_iff.2 fun ℓ hℓ => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hℓ
      simp only [List.mem_range] at hk
      simpa using hrest (k + 1) (by omega) (by omega)
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, List.filter_cons, hnil]

/-- The first watch swap puts `f` second and keeps the pair of watched literals. -/
private theorem first_swap {lits : Array ℕ} {p f : ℕ} (hp : p + 1 < lits.size)
    (hf : f = lits[p]! ∨ f = lits[p + 1]!) :
    let lits1 := if (lits[p]! == f) = true then lits.swapIfInBounds p (p + 1) else lits
    lits1[p + 1]! = f ∧
    (∀ ℓ : ℕ, [lits1[p]!, lits1[p + 1]!].count ℓ = [lits[p]!, lits[p + 1]!].count ℓ) ∧
    lits1.size = lits.size ∧ (lits1 = lits ∨ lits1 = lits.swapIfInBounds p (p + 1)) := by
  intro lits1
  have g := get_swap lits (x := p) (y := p + 1) (by omega) hp
  by_cases h : lits[p]! = f
  · have e : lits1 = lits.swapIfInBounds p (p + 1) := by simp [lits1, h]
    refine ⟨?_, ?_, by rw [e]; simp, Or.inr e⟩
    · rw [e, g (p + 1)]; simp [h]
    · intro ℓ; rw [e, g p, g (p + 1)]; simp only [↓reduceIte, show p + 1 ≠ p by omega]
      exact (List.Perm.swap lits[p]! lits[p + 1]! []).count_eq ℓ
  · have e : lits1 = lits := by simp [lits1, h]
    rw [e]
    exact ⟨(hf.resolve_left (Ne.symm h)).symm, fun _ => rfl, rfl, Or.inl rfl⟩

/-- Effect of permuting the literal slice of a live clause `c0` from `lits` to `L`: every live
representation holds, non-clause stored terms are unchanged, and every other live clause keeps its
watched literals. -/
private structure LitsPerm (s : EState) (G : ℕ → Option PBConstr) (c0 : ℕ)
    (lits L : Array ℕ) : Prop where
  rep : ∀ c pc, G c = some pc → Rep s.vars L s.coeffs s.cons[c]! pc
  stored_nonclause : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored L s.coeffs s.cons[c]! = stored lits s.coeffs s.cons[c]!
  watches_other : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → c ≠ c0 →
    L[s.cons[c]!.start]! = lits[s.cons[c]!.start]! ∧
      L[s.cons[c]!.start + 1]! = lits[s.cons[c]!.start + 1]!

private theorem LitsPerm.refl {s : EState} {G : ℕ → Option PBConstr} {c0 : ℕ} {lits : Array ℕ}
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc) :
    LitsPerm s G c0 lits lits :=
  ⟨hrep, fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- Permuting the literal slice of a live clause `c0` keeps every live representation and leaves
every other live record untouched. -/
private theorem lits_perm_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits L : Array ℕ} (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    (hperm : (scodes L s.cons[c0]!).Perm (scodes lits s.cons[c0]!))
    (hout : ∀ q, q < s.cons[c0]!.start ∨ s.cons[c0]!.start + s.cons[c0]!.size ≤ q →
      L[q]! = lits[q]!) : LitsPerm s G c0 lits L := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hpos : ∀ c pc, G c = some pc → c ≠ c0 → ∀ q, s.cons[c]!.start ≤ q →
      q < s.cons[c]!.start + s.cons[c]!.size → L[q]! = lits[q]! := fun c pc hc hne q hq1 hq2 => by
    obtain ⟨h1, hlt⟩ := h.live_pos hc
    apply hout
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · have := range_le h.layout h1 c0 h' h0lt; omega
    · have := range_le h.layout h01 c h' hlt; omega
  have hsto : ∀ c pc, G c = some pc → c ≠ c0 →
      stored L s.coeffs s.cons[c]! = stored lits s.coeffs s.cons[c]! ∧
      scodes L s.cons[c]! = scodes lits s.cons[c]! :=
    fun c pc hc hne => stored_congr fun k h1 h2 => ⟨hpos c pc hc hne k h1 h2, rfl⟩
  refine ⟨fun c pc hc => ?_, fun c pc hc hcl => (hsto c pc hc fun h' => by
      subst h'; simp [hcl0] at hcl).1, fun c pc hc hcl hne => ?_⟩
  · by_cases hne : c = c0
    · subst hne; rw [hG0] at hc; cases hc
      have hr := hrep c pc0 hG0
      exact ⟨hr.degree, fun ℓ hℓ => hr.lt ℓ (hperm.subset hℓ),
        (hperm.map _).trans hr.codes, fun h' => absurd hcl0 (by simp [h']), hr.clause⟩
    · obtain ⟨e1, e2⟩ := hsto c pc hc hne
      exact rep_congr (hrep c pc hc) e1 e2
  · obtain ⟨-, h2, -⟩ := (hrep c pc hc).clause hcl
    exact ⟨hpos c pc hc hne _ le_rfl (by omega), hpos c pc hc hne _ (by omega) (by omega)⟩

/-- A swap inside the range of a live clause keeps every live representation and touches no
other live record. -/
private theorem swap_live {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits : Array ℕ} (hls : lits.size = s.lits.size)
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    {c0 : ℕ} {pc0 : PBConstr} (hG0 : G c0 = some pc0) (hcl0 : s.cons[c0]!.clause = true)
    {x y : ℕ} (hx1 : s.cons[c0]!.start ≤ x) (hx2 : x < s.cons[c0]!.start + s.cons[c0]!.size)
    (hy1 : s.cons[c0]!.start ≤ y) (hy2 : y < s.cons[c0]!.start + s.cons[c0]!.size) :
    LitsPerm s G c0 lits (lits.swapIfInBounds x y) := by
  obtain ⟨h01, h0lt⟩ := h.live_pos hG0
  have hend0 := range_end h.layout _ c0 rfl h01 h0lt
  refine lits_perm_live h hrep hG0 hcl0 ?_ fun q hq => by
    rw [get_swap lits (by omega) (by omega)]
    simp only [show q ≠ x by omega, show q ≠ y by omega, ↓reduceIte]
  have := scodes_swap (lits := lits) (r := s.cons[c0]!) (x := x - s.cons[c0]!.start)
    (y := y - s.cons[c0]!.start) (by omega) (by omega) (by omega)
  rwa [Nat.add_sub_cancel' hx1, Nat.add_sub_cancel' hy1] at this

private theorem count_modify (watches : Array (Array ℕ)) (g c0 c ℓ : ℕ) :
    (watches.modify g (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + (if ℓ = g ∧ g < watches.size ∧ c0 = c then 1 else 0) := by
  simp only [getElem!_eq, Array.getElem?_modify]
  by_cases h1 : g = ℓ
  · subst h1
    by_cases h2 : g < watches.size
    · simp only [Array.getElem?_eq_getElem h2, ↓reduceIte, Option.map_some, Option.getD_some,
        Array.count_push, true_and, h2]
      by_cases h3 : c0 = c <;> simp [h3]
    · simp [h2]
  · simp [h1, Ne.symm h1]

/-- Pushing `c0` on the watch lists of two literals adds, for `c0`, the occurrences of the
literal among the two. -/
private theorem count_modify₂ (watches : Array (Array ℕ)) {w0 w1 : ℕ} (c0 c ℓ : ℕ)
    (h0 : w0 < watches.size) (h1 : w1 < watches.size) :
    ((watches.modify w0 (·.push c0)).modify w1 (·.push c0))[ℓ]!.count c =
      watches[ℓ]!.count c + if c = c0 then [w0, w1].count ℓ else 0 := by
  rw [count_modify, count_modify]
  simp only [Array.size_modify, List.count_cons, List.count_nil, beq_iff_eq]
  by_cases hc : c = c0
  · subst hc; simp only [h0, h1, and_true, ↓reduceIte]
    split_ifs <;> omega
  · simp [hc, Ne.symm hc]

private theorem mem_modify {watches : Array (Array ℕ)} {g c0 c ℓ : ℕ}
    (h : c ∈ (watches.modify g (·.push c0))[ℓ]!) : c ∈ watches[ℓ]! ∨ c = c0 := by
  have := count_modify watches g c0 c ℓ
  have hpos : 0 < (watches.modify g (·.push c0))[ℓ]!.count c := Array.count_pos_iff.2 h
  by_cases h2 : ℓ = g ∧ g < watches.size ∧ c0 = c
  · exact Or.inr h2.2.2.symm
  · simp only [h2, ↓reduceIte, Nat.add_zero] at this
    exact Or.inl (Array.count_pos_iff.1 (this ▸ hpos))

private theorem value3 {n : ℕ} {a : Asg} (ha : AsgOk n a) {ℓ : ℕ} (hℓ : ℓ < 2 * n) :
    a.value.get! ℓ = 0 ∨ a.value.get! ℓ = 1 ∨ a.value.get! ℓ = 2 := by
  rw [ha.value_eq ℓ hℓ]; split_ifs <;> simp

/-- An assignment of an unassigned code keeps a false code false. -/
private theorem false_after {n : ℕ} {a : Asg} (ha : AsgOk n a) {f ℓ r : ℕ} (hf : f < 2 * n)
    (hℓ : ℓ < 2 * n) (hff : a.value.get! f = 2) (h0 : a.value.get! ℓ = 0) :
    (a.assign ℓ r).value.get! f = 2 := by
  obtain ⟨ha', -, htr, -⟩ := ha.assign (r := r) hℓ h0
  have e1 := ha.value_eq f hf
  rw [ha'.value_eq f hf, htr]
  have hne : f ≠ ℓ := fun h => by subst h; rw [hff] at h0; exact absurd h0 (by decide)
  have hn1 : f ∉ a.trail := fun h => by rw [e1] at hff; simp [h] at hff
  have hx : f ^^^ 1 ∈ a.trail := by
    rw [e1] at hff; by_contra hx; simp [hn1, hx] at hff
  simp [hne, hn1, hx]

private theorem modify_ne {watches : Array (Array ℕ)} {g ℓ : ℕ} (h : ℓ ≠ g) (c0 : ℕ) :
    (watches.modify g (·.push c0))[ℓ]! = watches[ℓ]! := by
  simp only [getElem!_eq, Array.getElem?_modify, Ne.symm h, ↓reduceIte]

/-- The postcondition of the clause watch loop on `h`. -/
private structure WatchPost (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (slack : Array ℤ)
    (a0 : Asg) (h : Hot) : Prop where
  slack : h.slack = slack
  lits_size : h.lits.size = s.lits.size
  rep : ∀ c pc, G c = some pc → Rep s.vars h.lits s.coeffs s.cons[c]! pc
  stored : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored h.lits s.coeffs s.cons[c]! = stored s.lits s.coeffs s.cons[c]!
  watches_size : h.watches.size = 2 * s.vars.size
  watches_f : h.watches[f]! = #[]
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ h.watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  arr_name : ∀ c ∈ h.arr, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    h.watches[ℓ]!.count c + (if ℓ = f then h.arr.count c else 0) ≤
      [h.lits[s.cons[c]!.start]!, h.lits[s.cons[c]!.start + 1]!].count ℓ
  prog : AsgProgress s.vars G a0 h.asg
  confl : ConflOk s.vars G h.trail h.confl

/-- The loop invariant of the clause watch loop. -/
private structure WatchState (s : EState) (G : ℕ → Option PBConstr) (f : ℕ) (a0 : Asg)
    (ws : Array ℕ) (i j : ℕ) (lits : Array ℕ) (watches : Array (Array ℕ)) (a : Asg) :
    Prop where
  jle : j ≤ i
  ile : i ≤ ws.size
  prog : AsgProgress s.vars G a0 a
  val_f : a.value.get! f = 2
  lits_size : lits.size = s.lits.size
  rep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc
  stored : ∀ c pc, G c = some pc → s.cons[c]!.clause = false →
    stored lits s.coeffs s.cons[c]! = stored s.lits s.coeffs s.cons[c]!
  kept : ∀ c ∈ ws.toList.take j, c < s.cons.size ∧ s.cons[c]!.clause = true
  pend : ∀ c ∈ ws.toList.drop i, c < s.cons.size ∧ s.cons[c]!.clause = true
  watch_name : ∀ ℓ : ℕ, ∀ c ∈ watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true
  watches_f : watches[f]! = #[]
  watches_size : watches.size = 2 * s.vars.size
  watch_count : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
    watches[ℓ]!.count c + (if ℓ = f then
      (ws.toList.take j).count c + (ws.toList.drop i).count c else 0) ≤
      [lits[s.cons[c]!.start]!, lits[s.cons[c]!.start + 1]!].count ℓ

/-- Finishing the clause watch loop from a valid `WatchState`, either at loop end or on conflict. -/
private theorem WatchState.toPost {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {slack : Array ℤ} {a0 : Asg} {ws : Array ℕ} {i j : ℕ} {lits : Array ℕ}
    {watches : Array (Array ℕ)} {a : Asg} (st : WatchState s G f a0 ws i j lits watches a)
    {arr : Array ℕ} {cf : Option ℕ}
    (harr : arr.toList =
      ws.toList.take j ++ (ws.toList.drop i).filter fun c => s.alive.get! c != 0)
    (hcf : ConflOk s.vars G a.trail cf) :
    WatchPost s G f slack a0
      ⟨cf, arr, lits, watches, slack, a.value, a.reason, a.tpos, a.trail⟩ where
  slack := rfl
  lits_size := st.lits_size
  rep := st.rep
  stored := st.stored
  watches_size := st.watches_size
  watches_f := st.watches_f
  watch_name := st.watch_name
  arr_name c hc := by
    have hm := Array.mem_toList_iff.2 hc; rw [harr] at hm
    rcases List.mem_append.1 hm with h' | h'
    · exact st.kept c h'
    · exact st.pend c (List.mem_of_mem_filter h')
  watch_count c pc hc hcl ℓ := by
    have hc' : (s.alive.get! c != 0) = true := by simpa using ((h.live c).1 (by simp [hc])).2
    have hcount : arr.count c = (ws.toList.take j).count c + (ws.toList.drop i).count c := by
      rw [← Array.count_toList, harr, List.count_append,
        List.count_filter (p := fun c => s.alive.get! c != 0) (a := c) hc']
    dsimp only; rw [hcount]; exact st.watch_count c pc hc hcl ℓ
  prog := st.prog
  confl := hcf

private theorem watchLoop_inv {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} {slack : Array ℤ} {a0 : Asg} (hf : f < 2 * s.vars.size) :
    ∀ (n : ℕ) (ws : Array ℕ) (i j : ℕ) (lits : Array ℕ) (watches : Array (Array ℕ)) (a : Asg),
    ws.size - i = n → WatchState s G f a0 ws i j lits watches a →
    WatchPost s G f slack a0
      (watchLoop s.cpos s.alive f ws i j lits watches slack a.value a.reason a.tpos a.trail)
  | 0, ws, i, j, lits, watches, a, hn, st => by
    have hi' : ¬ i < ws.size := by have := st.ile; omega
    rw [watchLoop]; simp only [hi', ↓reduceIte]
    exact st.toPost h (by simp [List.drop_eq_nil_of_le (show ws.toList.length ≤ i by simp; omega)])
      ConflOk.none
  | n + 1, ws, i, j, lits, watches, a, hn, st => by
    have hi' : i < ws.size := by have := st.ile; omega
    have hP0 : ws.toList.drop i = ws[i] :: ws.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (by simp; omega)
    have hPsub : ∀ c ∈ ws.toList.drop (i + 1), c < s.cons.size ∧ s.cons[c]!.clause = true :=
      fun c hc => st.pend c (by rw [hP0]; exact List.mem_cons_of_mem _ hc)
    rw [watchLoop]; simp only [hi', ↓reduceIte, getElem!_pos ws i hi']
    by_cases hal0 : s.alive.get! ws[i] = 0
    · simp only [hal0, beq_self_eq_true, ↓reduceIte]
      refine watchLoop_inv h hf n ws (i + 1) j lits watches a (by omega)
        { st with jle := by have := st.jle; omega, ile := by omega, pend := hPsub,
                  watch_count := fun c pc hc hcl ℓ => ?_ }
      have h0 := st.watch_count c pc hc hcl ℓ
      have hne : ws[i] ≠ c := fun h' => ((h.live c).1 (by simp [hc])).2 (h' ▸ hal0)
      rw [hP0, List.count_cons] at h0
      simpa [hne] using h0
    · simp only [show (s.alive.get! ws[i] == 0) = false by simpa using hal0,
        Bool.false_eq_true, ↓reduceIte]
      have hK1 := take_set (ws := ws) (j := j) (by have := st.jle; omega) ws[i]
      have hD1 := drop_set (ws := ws) (i := i) (j := j) (by have := st.jle; omega) ws[i]
      generalize hc0 : ws[i] = c0 at hP0 hal0 hK1 hD1 ⊢
      obtain ⟨hc0lt, hc0cl⟩ := st.pend c0 (by rw [hP0]; exact List.mem_cons_self)
      obtain ⟨pc0, hG0⟩ := Option.isSome_iff_exists.1 ((h.live c0).2 ⟨hc0lt, hal0⟩)
      have hc01 : 1 ≤ c0 := (h.live_pos hG0).1
      obtain ⟨hst0, hend0⟩ := h.layout c0 hc01 hc0lt
      obtain ⟨hd0, hsz0, -⟩ := (st.rep c0 pc0 hG0).clause hc0cl
      have hfin0 := range_end h.layout _ c0 rfl hc01 hc0lt
      rw [← hst0]
      have hfw : f = lits[s.cons[c0]!.start]! ∨ f = lits[s.cons[c0]!.start + 1]! := by
        have hcf := st.watch_count c0 pc0 hG0 hc0cl f
        by_contra hno; simp only [not_or] at hno
        simp only [↓reduceIte, hP0, List.count_cons_self, List.count_cons, List.count_nil,
          beq_iff_eq, Ne.symm hno.1, Ne.symm hno.2] at hcf; omega
      obtain ⟨hl1f, hl1c, hl1s, hl1e⟩ :=
        first_swap (lits := lits) (p := s.cons[c0]!.start) (by have := st.lits_size; omega) hfw
      generalize hl1 : (if (lits[s.cons[c0]!.start]! == f) = true then
        lits.swapIfInBounds s.cons[c0]!.start (s.cons[c0]!.start + 1) else lits) = lits1
        at hl1f hl1c hl1s hl1e ⊢
      have hp1 : LitsPerm s G c0 lits lits1 :=
        hl1e.elim (fun e => e.symm ▸ LitsPerm.refl st.rep) fun e => e.symm ▸
          swap_live h st.lits_size st.rep hG0 hc0cl le_rfl (by omega) (by omega) (by omega)
      -- Lift `st` across the first swap so every subsequent branch works directly on `lits1`.
      have st1 : WatchState s G f a0 ws i j lits1 watches a := {
        st with
        lits_size := hl1s.trans st.lits_size
        rep := hp1.rep
        stored := fun c pc hc hcl =>
          (hp1.stored_nonclause c pc hc hcl).trans (st.stored c pc hc hcl)
        watch_count := fun c pc hc hcl ℓ => by
          have h0 := st.watch_count c pc hc hcl ℓ
          by_cases hcc : c = c0
          · subst hcc; rwa [hl1c ℓ]
          · obtain ⟨ew0, ew1⟩ := hp1.watches_other c pc hc hcl hcc
            rwa [ew0, ew1] }
      -- Keeping `c0` watched by `f` (shared by the true, propagate, and conflict branches).
      have stKeep : WatchState s G f a0 (ws.set! j c0) (i + 1) (j + 1) lits1 watches a := {
        st1 with
        jle := by have := st.jle; omega
        ile := by simp; omega
        kept := fun c hc => by
          rw [hK1] at hc
          exact (List.mem_append.1 hc).elim (st.kept c) fun h' =>
            List.mem_singleton.1 h' ▸ ⟨hc0lt, hc0cl⟩
        pend := fun c hc => hPsub c (hD1 ▸ hc)
        watch_count := fun c pc hc hcl ℓ => by
          have h0 := st1.watch_count c pc hc hcl ℓ
          by_cases hℓ : ℓ = f
          · subst hℓ; rw [hK1, hD1]; rw [hP0] at h0
            simp only [↓reduceIte, List.count_append, List.count_cons, List.count_nil] at h0 ⊢
            omega
          · simpa only [hℓ, ↓reduceIte] using h0 }
      have ho : lits1[s.cons[c0]!.start]! < 2 * s.vars.size :=
        (st1.rep c0 pc0 hG0).lt _ (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), by simp⟩)
      split
      · exact watchLoop_inv h hf n _ (i + 1) (j + 1) lits1 watches a (by simp; omega) stKeep
      · rename_i hv1
        rw [show (if c0 + 1 < s.cpos.size then s.cpos[c0 + 1]! else lits1.size) =
            s.cons[c0]!.start + s.cons[c0]!.size by
          rw [h.cpos_size, st1.lits_size]; exact hend0.symm]
        obtain ⟨hk1, hk2, hk3, hk4⟩ := nonFalse_spec lits1 a.value _ (s.cons[c0]!.start + 2)
          (s.cons[c0]!.start + s.cons[c0]!.size) rfl (by omega)
        generalize hk : nonFalse lits1 a.value (s.cons[c0]!.start + 2)
          (s.cons[c0]!.start + s.cons[c0]!.size) = k at hk1 hk2 hk3 hk4 ⊢
        split
        · rename_i hke
          have hp2 := swap_live h st1.lits_size st1.rep hG0 hc0cl
            (x := s.cons[c0]!.start + 1) (y := k) (by omega) (by omega) (by omega) (by omega)
          have hg := get_swap lits1 (x := s.cons[c0]!.start + 1) (y := k)
            (by have := st1.lits_size; omega) (by have := st1.lits_size; omega)
          have hg0 : (lits1.swapIfInBounds (s.cons[c0]!.start + 1) k)[s.cons[c0]!.start]! =
              lits1[s.cons[c0]!.start]! := by rw [hg]; simp [show s.cons[c0]!.start ≠ k by omega]
          have hg1 : (lits1.swapIfInBounds (s.cons[c0]!.start + 1) k)[s.cons[c0]!.start + 1]! =
              lits1[k]! := by rw [hg]; simp
          rw [hg1]
          have hgf : lits1[k]! ≠ f := fun h' => hk3 hke (h' ▸ st.val_f)
          refine watchLoop_inv h hf n ws (i + 1) j _ _ a (by omega)
            { st1 with
              jle := by have := st.jle; omega
              ile := by omega
              lits_size := by simp [st1.lits_size]
              rep := hp2.rep
              stored := fun c pc hc hcl =>
                (hp2.stored_nonclause c pc hc hcl).trans (st1.stored c pc hc hcl)
              pend := hPsub
              watch_name := fun ℓ c hc =>
                (mem_modify hc).elim (st.watch_name ℓ c) fun h' => h' ▸ ⟨hc0lt, hc0cl⟩
              watches_f := by rw [modify_ne (Ne.symm hgf)]; exact st.watches_f
              watches_size := by simp [st.watches_size]
              watch_count := fun c pc hc hcl ℓ => ?_ }
          have h0 := st1.watch_count c pc hc hcl ℓ
          rw [count_modify]; rw [hP0] at h0
          by_cases hcc : c = c0
          · subst hcc; rw [hg0, hg1]; rw [hl1f] at h0
            simp only [List.count_cons, List.count_nil, beq_iff_eq] at h0 ⊢
            by_cases hℓf : ℓ = f
            · subst hℓf; simp only [↓reduceIte, Ne.symm hgf, false_and, hgf] at h0 ⊢; omega
            · by_cases hℓk : ℓ = lits1[k]!
              · subst hℓk; simp only [hℓf, Ne.symm hℓf, ↓reduceIte, true_and] at h0 ⊢
                split <;> omega
              · simp only [hℓf, Ne.symm hℓf, hℓk, Ne.symm hℓk, false_and, ↓reduceIte] at h0 ⊢
                omega
          · obtain ⟨ew0, ew1⟩ := hp2.watches_other c pc hc hcl hcc
            rw [ew0, ew1]
            by_cases hℓ : ℓ = f <;>
              simp only [hℓ, ↓reduceIte, List.count_cons, beq_iff_eq, Ne.symm hcc,
                and_false, Nat.add_zero] at h0 ⊢ <;> exact h0
        · rename_i hke
          have hall : (scodes lits1 s.cons[c0]!).filter (fun ℓ => a.value.get! ℓ != 2) =
              if a.value.get! lits1[s.cons[c0]!.start]! != 2 then [lits1[s.cons[c0]!.start]!]
              else [] :=
            scodes_filter (by omega) fun k' h1 h2 =>
              (Nat.eq_or_lt_of_le h1).elim
                (fun h' => by subst h'; rw [hl1f]; simpa using st.val_f)
                (fun h' => by
                  simpa [litVal] using hk4 (s.cons[c0]!.start + k') (by omega) (by omega))
          split
          · rename_i hv0
            have hv0' : a.value.get! lits1[s.cons[c0]!.start]! = 0 := by simpa [litVal] using hv0
            have hp1' := AsgProgress.assign st.prog.ok ho hv0' hG0
              ⟨st.prog.ok.not_mem_of_zero h.nodup ho hv0',
                slack_one h.nodup st.prog.ok (st1.rep c0 pc0 hG0) (by simpa [hv0'] using hall)
                  (by omega)⟩
            have hvf1 := false_after (r := c0) st.prog.ok hf ho st.val_f hv0'
            exact watchLoop_inv h hf n _ (i + 1) (j + 1) lits1 watches
              (a.assign lits1[s.cons[c0]!.start]! c0) (by simp; omega)
              { stKeep with prog := st.prog.trans hp1', val_f := hvf1 }
          · rename_i hv0
            have hv2 : a.value.get! lits1[s.cons[c0]!.start]! = 2 := by
              rcases value3 st.prog.ok ho with h' | h' | h'
              · simp [litVal, h'] at hv0
              · simp [litVal, h'] at hv1
              · exact h'
            exact stKeep.toPost h
              (keepLive_toList s.alive _ (ws.set! j c0) (i + 1) (j + 1) rfl
                (by have := st.jle; omega))
              (ConflOk.some hG0 (slack_none h.nodup st.prog.ok (st1.rep c0 pc0 hG0)
                (by simpa [hv2] using hall) (by omega)))

private theorem watchLoop_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {f : ℕ} (hf : f < s.watches.size) {slack : Array ℤ} {a : Asg} (ha : AsgOk s.vars.size a)
    (hff : a.value.get! f = 2) :
    WatchPost s G f slack a (watchLoop s.cpos s.alive f s.watches[f]! 0 0 s.lits
      (s.watches.set f #[] hf) slack a.value a.reason a.tpos a.trail) := by
  have hWget : ∀ ℓ, (s.watches.set f #[] hf)[ℓ]! = if f = ℓ then #[] else s.watches[ℓ]! :=
    fun ℓ => getElem!_set _ _ _ _ _
  refine watchLoop_inv h (h.watches_size ▸ hf) s.watches[f]!.size s.watches[f]! 0 0 s.lits
    (s.watches.set f #[] hf) a (by simp)
    { jle := le_rfl
      ile := Nat.zero_le _
      prog := AsgProgress.refl ha
      val_f := hff
      lits_size := rfl
      rep := h.rep
      stored := fun _ _ _ _ => rfl
      kept := by simp
      pend := fun c hc => h.watch_name f c (by simpa using hc)
      watch_name := fun ℓ c hc => by
        rw [hWget] at hc; split at hc
        · simp at hc
        · exact h.watch_name ℓ c hc
      watches_f := by rw [hWget]; simp
      watches_size := by simp [h.watches_size]
      watch_count := fun c pc hG hcl ℓ => by
        rw [hWget]
        simp only [List.take_zero, List.drop_zero, List.count_nil, Nat.zero_add, Array.count_toList]
        by_cases e : f = ℓ
        · subst e; simpa using h.watch_count c pc hG hcl f
        · simp only [e, show ¬ ℓ = f from fun x => e x.symm, ↓reduceIte, Nat.add_zero]
          exact h.watch_count c pc hG hcl ℓ }

private theorem pairsL_flatL (L : List (ℕ × ℕ)) : pairsL (flatL L) = L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [flatL, pairsL, ih]

private theorem flatL_even (L : List (ℕ × ℕ)) : (flatL L).length % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [flatL, List.length_cons]; omega

/-- Dropping the pairs of dead constraints keeps the weight of a live one. -/
private theorem wsum_filter {alive : ByteArray} {c : ℕ} (hc : alive.get! c ≠ 0)
    {os arr : Array ℕ}
    (harr : arr.toList = flatL ((pairsL os.toList).filter fun p => alive.get! p.1 != 0)) :
    wsum c arr = wsum c os := by
  unfold wsum
  rw [harr, pairsL_flatL, List.filter_filter]
  congr 2
  refine List.filter_congr fun p _ => ?_
  by_cases hp : p.1 = c
  · simp [hp, hc]
  · simp [hp]

/-- Filtering out the dead pairs twice is filtering once. -/
private theorem OccFiltered.trans {alive : ByteArray} {occ₀ occ₁ occ₂ : Array (Array ℕ)}
    (h1 : OccFiltered alive occ₀ occ₁) (h2 : OccFiltered alive occ₁ occ₂) :
    OccFiltered alive occ₀ occ₂ := fun ℓ => by
  rcases h2 ℓ with h2 | h2
  · rw [h2]; exact h1 ℓ
  · rcases h1 ℓ with h1 | h1
    · rw [← h1]; exact Or.inr h2
    · refine Or.inr ?_
      rw [h2, h1, pairsL_flatL, List.filter_filter]
      exact congrArg flatL (List.filter_congr fun p _ => by simp)

/-- The postcondition shared by `propLoop`, `propagate`, `checkFresh`, and `propagateFresh`. -/
private structure PropOut (s : EState) (G : ℕ → Option PBConstr) (r : EState × Option ℕ) :
    Prop where
  frame : ∃ lits watches occ slack asg qhead,
    r.1 = { s with lits, watches, occ, slack, asg, qhead }
  core : InvCore r.1 G
  slack : SlackOk r.1 G
  ext : AsgExt s.asg r.1.asg
  chain : ChainFrom s.vars G s.asg.trail.size r.1.asg
  occ : OccFiltered s.alive s.occ r.1.occ
  confl : ConflOk s.vars G r.1.asg.trail r.2

private theorem PropOut.refl {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : PropOut s G (s, none) :=
  ⟨⟨_, _, _, _, _, _, rfl⟩, h, hs, AsgExt.refl _, ChainFrom.of_size _ _ _,
    OccFiltered.refl _ _, ConflOk.none⟩

private theorem PropOut.trans {s s₁ s₂ : EState} {G : ℕ → Option PBConstr} {cf₁ cf₂ : Option ℕ}
    (h1 : PropOut s G (s₁, cf₁)) (h2 : PropOut s₁ G (s₂, cf₂)) : PropOut s G (s₂, cf₂) := by
  obtain ⟨⟨_, _, _, _, _, _, e1⟩, -, -, hx1, hc1, ho1, -⟩ := h1
  obtain ⟨⟨_, _, _, _, _, _, e2⟩, hI2, hS2, hx2, hc2, ho2, hk2⟩ := h2
  dsimp only at e1 e2
  have hv : s₁.vars = s.vars := by rw [e1]
  have ha : s₁.alive = s.alive := by rw [e1]
  exact ⟨⟨_, _, _, _, _, _, by rw [e2, e1]⟩, hI2, hS2, hx1.trans hx2,
    hc1.ext hx2 (hv ▸ hc2), ho1.trans (ha ▸ ho2), hv ▸ hk2⟩

private theorem PropOut.static_eq {s : EState} {G : ℕ → Option PBConstr} {r : EState × Option ℕ}
    (h : PropOut s G r) :
    r.1.vars = s.vars ∧ r.1.cons = s.cons ∧ r.1.alive = s.alive ∧ r.1.roots = s.roots ∧
      r.1.rootReason = s.rootReason ∧ r.1.rootLen = s.rootLen ∧
      r.1.rootConflict = s.rootConflict := by
  obtain ⟨_, _, _, _, _, _, e⟩ := h.frame; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The invariant after a change of the fields that propagation changes. -/
private theorem core {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {lits : Array ℕ} {watches occ : Array (Array ℕ)} {slack : Array ℤ} {asg : Asg}
    {qhead : ℕ} (hasg : AsgOk s.vars.size asg) (hq : qhead ≤ asg.trail.size)
    (hws : watches.size = 2 * s.vars.size) (hos : occ.size = 2 * s.vars.size)
    (hsl : slack.size = s.cons.size) (hls : lits.size = s.lits.size)
    (hrep : ∀ c pc, G c = some pc → Rep s.vars lits s.coeffs s.cons[c]! pc)
    (hoe : ∀ ℓ : ℕ, occ[ℓ]!.size % 2 = 0)
    (hon : ∀ ℓ : ℕ, ∀ p ∈ pairsL occ[ℓ]!.toList, p.1 < s.cons.size ∧
      (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true))
    (hox : ∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
      wsum c occ[ℓ]! = (((stored lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum)
    (hwn : ∀ ℓ : ℕ, ∀ c ∈ watches[ℓ]!, c < s.cons.size ∧ s.cons[c]!.clause = true)
    (hwc : ∀ c pc, G c = some pc → s.cons[c]!.clause = true → ∀ ℓ : ℕ,
      watches[ℓ]!.count c ≤ [lits[s.cons[c]!.start]!, lits[s.cons[c]!.start + 1]!].count ℓ) :
    InvCore { s with lits, watches, occ, slack, asg, qhead } G :=
  { h with
    asg := hasg, watches_size := hws, occ_size := hos, qhead_le := hq, slack_size := hsl,
    coeffs_size := hls.symm ▸ h.coeffs_size,
    layout := fun c h1 h2 => by rw [hls]; exact h.layout c h1 h2,
    rep := hrep, occ_even := hoe, occ_name := hon, occ_exact := hox, watch_name := hwn,
    watch_count := hwc }

/-- The occurrence lists after one literal's list is compacted. -/
private theorem occ_after {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {f : ℕ}
    (hf : f < s.occ.size) {arr : Array ℕ}
    (harr : arr.toList = flatL ((pairsL s.occ[f]!.toList).filter fun p => s.alive.get! p.1 != 0)) :
    let occ := (s.occ.set f #[] hf).set! f arr
    occ.size = 2 * s.vars.size ∧ (∀ ℓ : ℕ, occ[ℓ]!.size % 2 = 0) ∧
    (∀ ℓ : ℕ, ∀ p ∈ pairsL occ[ℓ]!.toList, p.1 < s.cons.size ∧
      (s.alive.get! p.1 ≠ 0 → reg s.cons[p.1]! = true)) ∧
    (∀ c pc, G c = some pc → reg s.cons[c]! = true → ∀ ℓ : ℕ,
      wsum c occ[ℓ]! = (((stored s.lits s.coeffs s.cons[c]!).filter (·.2 == ℓ)).map (·.1)).sum) ∧
    OccFiltered s.alive s.occ occ := by
  have hget : ∀ ℓ, ((s.occ.set f #[] hf).set! f arr)[ℓ]! = if f = ℓ then arr else s.occ[ℓ]! := by
    intro ℓ; rw [getElem!_set!_of_lt _ (by simp [hf]), getElem!_set]
    by_cases e : f = ℓ <;> simp [e]
  refine ⟨by simp [h.occ_size], ?_, ?_, ?_, ?_⟩
  · intro ℓ; rw [hget]; split
    · have := flatL_even ((pairsL s.occ[f]!.toList).filter fun p => s.alive.get! p.1 != 0)
      rw [← harr] at this; simpa using this
    · exact h.occ_even ℓ
  · intro ℓ p hp; rw [hget] at hp; split at hp
    · rw [harr, pairsL_flatL] at hp; exact h.occ_name f p (List.mem_of_mem_filter hp)
    · exact h.occ_name ℓ p hp
  · intro c pc hG hr ℓ; rw [hget]; split
    · rename_i e; subst e
      rw [wsum_filter ((h.live c).1 (by simp [hG])).2 harr]; exact h.occ_exact c pc hG hr f
    · exact h.occ_exact c pc hG hr ℓ
  · intro ℓ; rw [hget]; split
    · rename_i e; subst e; exact Or.inr harr
    · exact Or.inl rfl

/-- The state after propagation, from the results of `propLoop`. -/
private def res (s : EState) (q' : ℕ) (occ' : Array (Array ℕ)) (H : Hot) : EState :=
  { s with lits := H.lits, watches := H.watches, occ := occ', slack := H.slack, asg := H.asg,
           qhead := q' }

private theorem propLoop_inv {G : ℕ → Option PBConstr} :
    ∀ (fuel : ℕ) (s : EState), InvCore s G → SlackOk s G →
    ∀ q' occ' (H : Hot), propLoop s.cons s.cpos s.alive s.coeffs fuel s.qhead s.lits s.watches
      s.occ s.slack s.asg.value s.asg.reason s.asg.tpos s.asg.trail = (q', occ', H) →
    PropOut s G (res s q' occ' H, H.confl)
  | 0, s, h, hs, q', occ', H, hR => by
    simp only [propLoop, Prod.mk.injEq] at hR
    obtain ⟨rfl, rfl, rfl⟩ := hR
    exact PropOut.refl h hs
  | fuel + 1, s, h, hs, q', occ', H, hR => by
    rw [propLoop] at hR
    by_cases hq : s.qhead < s.asg.trail.size
    · simp only [hq, ↓reduceIte] at hR
      have htq : s.asg.trail[s.qhead] < 2 * s.vars.size := h.asg.trail_lt _ (Array.getElem_mem hq)
      have htqb : s.asg.trail[s.qhead]! = s.asg.trail[s.qhead] :=
        getElem!_pos s.asg.trail s.qhead hq
      have hf : s.asg.trail[s.qhead]! ^^^ 1 < 2 * s.vars.size := by
        rw [htqb]; exact xor_one_lt.2 htq
      have hfo : s.asg.trail[s.qhead]! ^^^ 1 < s.occ.size := h.occ_size ▸ hf
      have hfw : s.asg.trail[s.qhead]! ^^^ 1 < s.watches.size := h.watches_size ▸ hf
      rw [Array.swapAt!_def hfo] at hR; dsimp only at hR
      rw [(getElem!_pos s.occ _ hfo).symm] at hR
      have hP := pbLoop_spec h hs hq
      dsimp only at hP
      generalize pbLoop s.cons s.alive s.lits s.coeffs s.watches
        s.occ[s.asg.trail[s.qhead]! ^^^ 1]! 0 0 none s.slack s.asg.value s.asg.reason s.asg.tpos
        s.asg.trail = H1 at hP hR
      obtain ⟨cf1, arr1, lits1, watches1, slack1, value1, reason1, tpos1, trail1⟩ := H1
      obtain ⟨rfl, rfl, harr1, hsz1, hsl1, ⟨ha1, he1, hch1⟩, hcf1⟩ := hP
      dsimp only [Hot.asg] at ha1 he1 hch1 hcf1 hR
      obtain ⟨hosz, hoe, hon, hox, hocc⟩ := occ_after h hfo harr1
      set a1 : Asg := ⟨value1, reason1, tpos1, trail1⟩
      have hq1 : s.qhead + 1 ≤ trail1.size := by have := he1.size_le; simp only [a1] at this; omega
      have hsl1' : ∀ c pc, G c = some pc → reg s.cons[c]! = true →
          slack1[c]! = VeriPB.slack (tlits s.vars trail1 (s.qhead + 1)) pc := fun c pc hG hr => by
        rw [hsl1 c pc hG hr, show tlits s.vars trail1 (s.qhead + 1) =
          tlits s.vars s.asg.trail (s.qhead + 1) from ext_tlits he1 hq]
      by_cases hc1 : cf1.isSome = true
      · simp only [hc1, ↓reduceIte, Prod.mk.injEq] at hR
        obtain ⟨rfl, rfl, rfl⟩ := hR
        exact ⟨⟨_, _, _, _, _, _, rfl⟩, core h ha1 hq1 h.watches_size hosz hsz1 rfl h.rep hoe
          hon hox h.watch_name h.watch_count, hsl1', he1, hch1, hocc, hcf1⟩
      · simp only [show cf1.isSome = false by simpa using hc1, Bool.false_eq_true, ↓reduceIte] at hR
        rw [Array.swapAt!_def hfw] at hR; dsimp only at hR
        rw [(getElem!_pos s.watches _ hfw).symm] at hR
        set f := s.asg.trail[s.qhead]! ^^^ 1
        have hff : value1.get! f = 2 := by
          have hm : s.asg.trail[s.qhead] ∈ a1.trail :=
            Array.mem_def.2 (he1.1.subset (Array.mem_def.1 (Array.getElem_mem hq)))
          rw [ha1.value_eq _ hf]
          simp [f, htqb, show s.asg.trail[s.qhead] ^^^ 1 ∉ a1.trail from fun hm' =>
            not_both ha1 hm hm', xor_one_xor_one, hm]
        have hW := watchLoop_spec h hfw (slack := slack1) ha1 hff
        generalize watchLoop s.cpos s.alive f s.watches[f]! 0 0 s.lits
          (s.watches.set f #[] hfw) slack1 value1 reason1 tpos1 trail1 = H2 at hW hR
        obtain ⟨cf2, arr2, lits2, watches2, slack2, value2, reason2, tpos2, trail2⟩ := H2
        dsimp only at hW hR
        obtain ⟨rfl, hls2, hrep2, hst2, hwsz2, hwf2, hwn2, harr2, hwc2, ⟨ha2, he2, hch2⟩, hcf2⟩ :=
          hW
        have hWget2 : ∀ ℓ, (watches2.set! f arr2)[ℓ]! = if f = ℓ then arr2 else watches2[ℓ]! :=
          fun ℓ => getElem!_set!_of_lt watches2 (hwsz2 ▸ hf) ℓ arr2
        set a2 : Asg := ⟨value2, reason2, tpos2, trail2⟩
        have hq2 : s.qhead + 1 ≤ trail2.size := by
          have := he2.size_le; simp only [a1] at this; omega
        let s2 : EState :=
          { s with
            lits := lits2
            watches := watches2.set! f arr2
            occ := (s.occ.set f #[] hfo).set! f arr1
            slack := slack2
            asg := a2
            qhead := s.qhead + 1 }
        have hcore2 : InvCore s2 G := by
          refine core h ha2 hq2 (by simp [hwsz2]) hosz hsz1 hls2 hrep2 hoe hon
            (fun c pc hG hr ℓ => by rw [hst2 c pc hG (reg_clause_false hr)]; exact hox c pc hG hr ℓ)
            (fun ℓ c hc => by rw [hWget2] at hc; split at hc; exacts [harr2 c hc, hwn2 ℓ c hc])
            (fun c pc hG hcl ℓ => ?_)
          have h0 := hwc2 c pc hG hcl ℓ; rw [hWget2]
          by_cases e : f = ℓ
          · subst e; simp only [↓reduceIte] at h0 ⊢; rw [hwf2] at h0; simpa using h0
          · simp only [e, show ¬ ℓ = f from fun x => e x.symm, ↓reduceIte, Nat.add_zero] at h0 ⊢
            exact h0
        have hslack2 : SlackOk s2 G := fun c pc hG hr => by
          dsimp only [s2] at hr ⊢
          rw [hsl1' c pc hG hr, show tlits s.vars trail2 (s.qhead + 1) =
            tlits s.vars trail1 (s.qhead + 1) from ext_tlits he2 hq1]
        have hstep2 : PropOut s G (s2, cf2) :=
          ⟨⟨_, _, _, _, _, _, rfl⟩, hcore2, hslack2, he1.trans he2, hch1.ext he2 hch2, hocc, hcf2⟩
        by_cases hc2 : cf2.isSome = true
        · simp only [hc2, ↓reduceIte, Prod.mk.injEq] at hR
          obtain ⟨rfl, rfl, rfl⟩ := hR
          exact hstep2
        · simp only [show cf2.isSome = false by simpa using hc2, Bool.false_eq_true,
            ↓reduceIte] at hR
          exact hstep2.trans (propLoop_inv fuel s2 hcore2 hslack2 q' occ' H hR)
    · simp only [hq, ↓reduceIte, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl, rfl⟩ := hR
      exact PropOut.refl h hs

/-- **Propagation keeps the invariant**, extends the trail by forced entries, only drops pairs of
dead constraints from the occurrence lists, and reports only real conflicts. -/
private theorem propagate_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : PropOut s G s.propagate := by
  have key := propLoop_inv (G := G) (s.asg.value.size + 1) s h hs
  obtain ⟨varIdx, vars, cons, cpos, alive, lits, coeffs, watches, occ, roots,
    ⟨value, reason, tpos, trail⟩, qhead, slack, rootReason, rootLen, rootConflict, dirty, seen⟩ := s
  simp only at key ⊢
  dsimp only [EState.propagate]
  generalize propLoop cons cpos alive coeffs (value.size + 1) qhead lits watches occ slack value
    reason tpos trail = R at key ⊢
  obtain ⟨q', occ', ⟨cf, arr, lits', watches', slack', value', reason', tpos', trail'⟩⟩ := R
  exact key q' occ' _ rfl

/-! ### Backtracking -/

/-- A code is on the first `q` entries of the trail exactly when its recorded position is
below `q`. -/
private theorem mem_take_iff {N : ℕ} {a : Asg} (h : AsgOk N a) {m : ℕ} (hm : m ∈ a.trail)
    (q : ℕ) : m ∈ a.trail.toList.take q ↔ a.tpos[m / 2]! < q := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hm
  rw [h.tpos_eq k hk, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    have hj' : j < a.trail.size := by simp at hj; omega
    have := idx_unique h hj' hk (by simp only [Array.getElem_toList] at he; rw [he])
    simp at hj; omega
  · intro hq
    exact ⟨k, by simp; omega, by simp⟩

/-- A code is falsified by the processed part of the trail exactly when its value is false and
its variable was assigned before `q`. -/
private theorem falseProc {N : ℕ} {a : Asg} (h : AsgOk N a) {ℓ : ℕ} (hℓ : ℓ < 2 * N) (q : ℕ) :
    (litVal a.value ℓ == 2 && decide (a.tpos[ℓ / 2]! < q)) =
      decide (ℓ ^^^ 1 ∈ a.trail.toList.take q) := by
  unfold litVal
  rw [h.value_eq ℓ hℓ]
  by_cases hx : ℓ ^^^ 1 ∈ a.trail
  · have hn : ℓ ∉ a.trail := fun hl => not_both h hl hx
    have := mem_take_iff h hx q
    rw [xor_one_div_two] at this
    simp [hn, hx, this]
  · have : ℓ ^^^ 1 ∉ a.trail.toList.take q := fun h' =>
      hx (by simpa using List.mem_of_mem_take h')
    by_cases hl : ℓ ∈ a.trail <;> simp [hl, hx, this]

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
        rw [List.drop_eq_getElem_cons (by simp; omega),
          List.drop_eq_getElem_cons (by simp; omega)]
        simp
      obtain ⟨h1, h2⟩ := ih (os.size - (k + 2)) (by omega) (k + 2) _ rfl
      refine ⟨by rw [h1]; simp, fun c hc => ?_⟩
      rw [h2 c (by simpa using hc), hd, getElem!_eq (sl.modify _ _), Array.getElem?_modify,
        getElem!_pos os k (by omega), getElem!_pos os (k + 1) hk, getElem!_eq sl c]
      simp only [pairsL, List.filter_cons]
      by_cases hc' : os[k] = c
      · simp [hc', Array.getElem?_eq_getElem hc]
        omega
      · simp [hc']
    · refine ⟨rfl, fun c _ => ?_⟩
      rw [pairsL_short (by simp; omega)]
      simp

private theorem VP_step {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) {i : ℕ}
    (hi : i < s.asg.trail.size) {v : ByteArray} (hv : VP s v (i + 1)) :
    VP s ((v.set! s.asg.trail[i]! 0).set! (s.asg.trail[i]! ^^^ 1) 0) i := by
  rw [getElem!_pos s.asg.trail i hi]
  have ht : s.asg.trail[i] < 2 * s.vars.size := h.asg.trail_lt _ (Array.getElem_mem hi)
  have htx : s.asg.trail[i] ^^^ 1 < 2 * s.vars.size := xor_one_lt.2 ht
  have hnt : s.asg.trail[i] ∉ s.asg.trail.toList.take i := fun hm =>
    var_notin h.asg hi hm rfl
  have hntx : s.asg.trail[i] ^^^ 1 ∉ s.asg.trail.toList.take i := fun hm =>
    var_notin h.asg hi hm (xor_one_div_two _)
  refine ⟨by rw [ByteArray.size_set!, ByteArray.size_set!]; exact hv.1, fun ℓ hℓ => ?_⟩
  rw [ByteArray.get!_set!, ByteArray.get!_set!, ByteArray.size_set!, hv.1]
  by_cases h1 : ℓ = s.asg.trail[i] ^^^ 1
  · subst h1
    simp [htx, hntx, xor_one_xor_one, hnt]
  · by_cases h2 : ℓ = s.asg.trail[i]
    · subst h2
      simp [ht, hnt, hntx, xor_one_ne]
    · have h3 : ℓ ^^^ 1 ≠ s.asg.trail[i] := fun e => h1 (by rw [← e, xor_one_xor_one])
      rw [hv.2 ℓ hℓ, take_succ hi]
      simp [h2, h3, Ne.symm h1, Ne.symm h2]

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
    refine ⟨by rw [hr1]; exact hs.1, fun c pc hG hreg => ?_⟩
    have hc : c < sl.size := by rw [hs.1]; exact (h.live_pos hG).2
    have hw := h.occ_exact c pc hG hreg (s.asg.trail[i] ^^^ 1)
    unfold wsum at hw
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

private theorem backtrack_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {n : ℕ} (hn : n ≤ s.asg.trail.size) :
    let r := s.backtrack n
    (∃ slack asg, r = { s with slack, asg, qhead := min s.qhead n }) ∧ InvCore r G ∧
    SlackOk r G ∧ r.asg.trail = s.asg.trail.take n ∧ r.asg.reason = s.asg.reason := by
  have hV0 : VP s s.asg.value s.asg.trail.size := by
    refine ⟨h.asg.value_size, fun ℓ hℓ => ?_⟩
    rw [h.asg.value_eq ℓ hℓ, List.take_of_length_le (by simp)]
    simp only [Array.mem_def]
  have hS0 : SP s G s.slack (min s.qhead s.asg.trail.size) :=
    ⟨h.slack_size, by rw [Nat.min_eq_left h.qhead_le]; exact hs⟩
  obtain ⟨sl', v', hU, hV, hS⟩ := undo_inv h s.asg.trail.size s.asg.value s.slack hn le_rfl hV0 hS0
  have hU' : EState.undo s.occ s.qhead n s.asg.trail.size s.slack s.asg =
      (sl', { s.asg with value := v', trail := s.asg.trail.take n }) := hU
  have hb : s.backtrack n =
      { s with slack := sl', asg := { s.asg with value := v', trail := s.asg.trail.take n },
               qhead := min s.qhead n } := by
    have key : ∀ t : EState, t.backtrack n =
        { t with slack := (EState.undo t.occ t.qhead n t.asg.trail.size t.slack t.asg).1,
                 asg := (EState.undo t.occ t.qhead n t.asg.trail.size t.slack t.asg).2,
                 qhead := min t.qhead n } := by
      intro t; cases t; rfl
    rw [key, hU']
  have toList_take : (s.asg.trail.take n).toList = s.asg.trail.toList.take n := by simp
  dsimp only
  rw [hb]
  refine ⟨⟨_, _, rfl⟩, { h with asg := ?_, qhead_le := ?_, slack_size := hS.1 }, ?_, rfl, rfl⟩
  · refine ⟨hV.1, h.asg.reason_size, h.asg.tpos_size, fun ℓ hℓ => ?_, ?_, fun ℓ hℓ => ?_,
      fun k hk => ?_⟩
    · rw [Array.mem_def, toList_take] at hℓ
      exact h.asg.trail_lt ℓ (Array.mem_def.2 (List.mem_of_mem_take hℓ))
    · rw [toList_take]
      exact h.asg.nodup.sublist ((List.take_sublist _ _).map _)
    · dsimp only
      rw [hV.2 ℓ hℓ]
      simp only [Array.mem_def, toList_take]
    · have hk' : k < s.asg.trail.size := by
        rw [← Array.shrink_eq_take, Array.size_shrink] at hk; omega
      have : (s.asg.trail.take n)[k] = s.asg.trail[k] := by
        simp only [← Array.shrink_eq_take, Array.getElem_shrink]
      rw [this]
      exact h.asg.tpos_eq k hk'
  · dsimp only
    rw [← Array.shrink_eq_take, Array.size_shrink]
    omega
  · intro c pc hG hreg
    rw [hS.2 c pc hG hreg]
    unfold tlits
    simp only [toList_take, List.take_take]
    congr 3
    omega

/-! ### Adding constraints -/

private theorem freshSlack_eq {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {r : CRec} {pc : PBConstr}
    (hal : ((stored s.lits s.coeffs r).map fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc))
    (hlt : ∀ ℓ ∈ scodes s.lits r, ℓ < 2 * s.vars.size) (hd : r.degree = pc.degree) :
    s.freshSlack r.start r.size r.degree = VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc := by
  unfold EState.freshSlack
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', forIn_ite_yield, pure_bind,
    show [r.start:r.start + r.size].size = r.size by simp [Std.Legacy.Range.size],
    List.range'_eq_map_range, List.foldl_map]
  rw [slack_posTerms, hd]
  have hperm := (hal.filter (fun t => !falsified (tlits s.vars s.asg.trail s.qhead) t)).map (·.1)
  unfold coeffSum
  rw [← hperm.sum_nat, List.filter_map, List.map_map]
  have key : ∀ (L : List ℕ) (init : ℤ), (∀ k ∈ L, s.lits[r.start + k]! < 2 * s.vars.size) →
      L.foldl (fun acc k =>
        if (!(litVal s.asg.value s.lits[r.start + k]! == 2 &&
            decide (s.asg.tpos[s.lits[r.start + k]! / 2]! < s.qhead))) = true then
          acc + ((s.coeffs[r.start + k]! : ℕ) : ℤ) else acc) init =
      init + ((((L.map fun k => (s.coeffs[r.start + k]!, s.lits[r.start + k]!)).filter
        ((fun t => !falsified (tlits s.vars s.asg.trail s.qhead) t) ∘
          fun p => (p.1, dec s.vars p.2))).map
        ((fun x => x.1) ∘ fun p => (p.1, dec s.vars p.2))).sum : ℕ) := by
    intro L
    induction L with
    | nil => intro init _; simp
    | cons k L ih =>
      intro init hL
      have hk := hL k List.mem_cons_self
      simp only [List.foldl_cons, List.map_cons, List.filter_cons, Function.comp_apply]
      rw [ih _ fun k' hk' => hL k' (List.mem_cons_of_mem _ hk'), falseProc h.asg hk,
        ← falsified_dec h.nodup h.asg.trail_lt hk s.qhead s.coeffs[r.start + k]!]
      by_cases hb : falsified (tlits s.vars s.asg.trail s.qhead)
          (s.coeffs[r.start + k]!, dec s.vars s.lits[r.start + k]!) = true
      · simp [hb]
      · simp [hb]; omega
  simp only [stored]
  rw [key (List.range r.size) _ fun k hk =>
    hlt _ (by simp only [scodes, seg, List.mem_map]; exact ⟨k, hk, rfl⟩)]
  change -(pc.degree : ℤ) + _ = _
  omega

private theorem rep_ext {vars vars' lits coeffs : Array ℕ} {r : CRec} {pc : PBConstr}
    (hr : Rep vars lits coeffs r pc) (h : vars.toList <+: vars'.toList) :
    Rep vars' lits coeffs r pc where
  degree := hr.degree
  lt ℓ hℓ := lt_of_lt_of_le (hr.lt ℓ hℓ) (by have := h.length_le; simp at this; omega)
  codes := by
    rw [List.map_congr_left fun ℓ hℓ => dec_ext h (hr.lt ℓ hℓ)]; exact hr.codes
  terms hc := by
    rw [List.map_congr_left fun p hp => by rw [dec_ext h (hr.lt _ (mem_scodes hp))]]
    exact hr.terms hc
  clause := hr.clause

private theorem push2_empty (a : Array (Array ℕ)) (ℓ : ℕ) :
    ((a.push #[]).push #[])[ℓ]! = if ℓ < a.size then a[ℓ]! else #[] := by
  simp only [getElem!_eq, Array.getElem?_push, Array.size_push]
  by_cases h1 : ℓ < a.size
  · simp [h1, show ℓ ≠ a.size + 1 by omega, show ℓ ≠ a.size by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : ℓ = a.size + 1
    · simp [h2]
    · by_cases h3 : ℓ = a.size
      · simp [h3]
      · simp [h2, h3, Array.getElem?_eq_none (show a.size ≤ ℓ by omega)]; rfl

/-- Registering new variables keeps the invariants, the trail, and all non-variable fields. -/
private structure VarsExt (s s' : EState) (G : ℕ → Option PBConstr) : Prop where
  frame : ∃ varIdx vars value reason tpos watches occ,
    s' = { s with varIdx, vars, asg := ⟨value, reason, tpos, s.asg.trail⟩, watches, occ }
  core : InvCore s' G
  slack : SlackOk s' G
  vars_pre : s.vars.toList <+: s'.vars.toList
  asg_ext : AsgExt s.asg s'.asg

private theorem VarsExt.refl {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) : VarsExt s s G :=
  ⟨⟨_, _, _, _, _, _, _, rfl⟩, h, hs, List.prefix_refl _, AsgExt.refl _⟩

private theorem VarsExt.trans {s s₁ s₂ : EState} {G : ℕ → Option PBConstr}
    (h1 : VarsExt s s₁ G) (h2 : VarsExt s₁ s₂ G) : VarsExt s s₂ G := by
  obtain ⟨_, _, _, _, _, _, _, e1⟩ := h1.frame
  obtain ⟨_, _, _, _, _, _, _, e2⟩ := h2.frame
  exact ⟨⟨_, _, _, _, _, _, _, by rw [e2, e1]⟩, h2.core, h2.slack,
    h1.vars_pre.trans h2.vars_pre, h1.asg_ext.trans h2.asg_ext⟩

private theorem VarsExt.static_eq {s s' : EState} {G : ℕ → Option PBConstr}
    (h : VarsExt s s' G) :
    s'.cons = s.cons ∧ s'.asg.trail = s.asg.trail ∧ s'.rootReason = s.rootReason ∧
      s'.rootLen = s.rootLen ∧ s'.rootConflict = s.rootConflict ∧ s'.dirty = s.dirty ∧
      s'.roots = s.roots := by
  obtain ⟨_, _, _, _, _, _, _, e⟩ := h.frame; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem litCode_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (l : Literal ℕ) :
    let r := s.litCode l
    VarsExt s r.1 G ∧ r.2 < 2 * r.1.vars.size ∧ dec r.1.vars r.2 = l := by
  obtain ⟨x, b⟩ := l
  obtain ⟨varIdx, vars, cons, cpos, alive, lits, coeffs, watches, occ, roots,
    ⟨value, reason, tpos, trail⟩, qhead, slack, rootReason, rootLen, rootConflict, dirty, seen⟩ := s
  dsimp only; unfold EState.litCode; dsimp only
  split
  · rename_i i hi
    obtain ⟨hlt, hx⟩ := h.idx_some _ _ hi
    dsimp only at hlt hx ⊢
    exact ⟨VarsExt.refl h hs, by split <;> omega, by cases b <;> simp [dec, hx, Nat.add_div]⟩
  · rename_i hn
    dsimp only
    have hasg := h.asg; dsimp only at hasg hn
    have hxv : x ∉ vars.toList := fun hm => by
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
      have := h.idx_mem j (by simpa using hj)
      dsimp only at this
      rw [getElem!_pos vars j (by simpa using hj), show vars[j] = x from hjx, hn] at this
      cases this
    have hpre : vars.toList <+: (vars.push x).toList := by simp
    have hn2 : ∀ m ∈ trail, m < 2 * vars.size := hasg.trail_lt
    refine ⟨⟨⟨_, _, _, _, _, _, _, rfl⟩, ?_, ?_, hpre, ?_⟩,
      by split <;> simp only [Array.size_push] <;> omega, by cases b <;> simp [dec, Nat.add_div]⟩
    · exact { h with
        nodup := by
          rw [Array.toList_push, List.nodup_append]
          exact ⟨h.nodup, List.nodup_singleton x, fun y hy z hz he => by
            rw [List.mem_singleton.1 hz] at he; exact hxv (he ▸ hy)⟩
        idx_some := fun y i hy => by
          rw [Std.HashMap.getElem?_insert] at hy
          split at hy
          · rename_i hxy; cases hy; simp only [beq_iff_eq] at hxy; subst hxy; simp
          · obtain ⟨h1, h2⟩ := h.idx_some y i hy
            dsimp only at h1 h2
            exact ⟨by simp; omega, by rw [getElem!_push, ite_eq_right (by omega)]; exact h2⟩
        idx_mem := fun i hi => by
          simp only [Array.size_push] at hi
          by_cases hin : i = vars.size
          · subst hin; simp
          · rw [getElem!_push, ite_eq_right hin, Std.HashMap.getElem?_insert]
            have hne : (x == vars[i]!) = false := by
              rw [getElem!_pos vars i (by omega), beq_eq_false_iff_ne]
              exact fun he => hxv (he ▸ by simp)
            rw [hne]; exact h.idx_mem i (by dsimp only; omega)
        asg := {
          value_size := by simp [hasg.value_size]; omega
          reason_size := by simp [hasg.reason_size]
          tpos_size := by simp [hasg.tpos_size]
          trail_lt := fun m hm => by have := hn2 m hm; simp; omega
          nodup := hasg.nodup
          value_eq := fun ℓ hℓ => by
            rw [ByteArray.get!_push, ByteArray.get!_push, ByteArray.size_push, hasg.value_size]
            by_cases h1 : ℓ < 2 * vars.size
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hasg.value_eq ℓ h1
            · have hl : ℓ ∉ trail := fun hm => by have := hn2 ℓ hm; omega
              have hl' : ℓ ^^^ 1 ∉ trail := fun hm => by
                have := hn2 _ hm; have := xor_one_div_two ℓ; simp at hℓ; omega
              have : ℓ = 2 * vars.size ∨ ℓ = 2 * vars.size + 1 := by simp at hℓ; omega
              rcases this with rfl | rfl <;> simp [hl, hl']
          tpos_eq := fun k hk => by
            have := hn2 _ (Array.getElem_mem hk)
            rw [getElem!_push, ite_eq_right (by rw [hasg.tpos_size]; omega)]
            exact hasg.tpos_eq k hk }
        watches_size := by simp [h.watches_size]; omega
        occ_size := by simp [h.occ_size]; omega
        rep := fun c pc hc => rep_ext (h.rep c pc hc) hpre
        occ_even := fun ℓ => by rw [push2_empty]; split; exacts [h.occ_even ℓ, rfl]
        occ_name := fun ℓ p hp => by
          rw [push2_empty] at hp; split at hp
          · exact h.occ_name ℓ p hp
          · simp [pairsL] at hp
        occ_exact := fun c pc hc hreg ℓ => by
          rw [push2_empty]; split
          · exact h.occ_exact c pc hc hreg ℓ
          · rename_i hℓ; rw [h.occ_size] at hℓ
            have hnil := filter_beq_eq_nil (l := stored lits coeffs cons[c]!) (f := (·.2)) (x := ℓ)
              fun q hq => Nat.ne_of_lt (lt_of_lt_of_le ((h.rep c pc hc).lt _ (mem_scodes hq))
                (Nat.le_of_not_lt hℓ))
            simp [wsum, pairsL, hnil]
        watch_name := fun ℓ c hc => by
          rw [push2_empty] at hc; split at hc
          · exact h.watch_name ℓ c hc
          · simp at hc
        watch_count := fun c pc hc hcl ℓ => by
          rw [push2_empty]; split; exacts [h.watch_count c pc hc hcl ℓ, by simp] }
    · intro c pc hc hreg
      rw [hs c pc hc hreg]; dsimp only; rw [tlits_ext hpre hn2]
    · exact ⟨List.prefix_refl _, fun m hm => by
        have := hn2 m hm; rw [getElem!_push, ite_eq_right (by rw [hasg.reason_size]; omega)]⟩

/-- One step of the loop of `codes`. -/
private def codesStep (t : ℕ × Literal ℕ) (st : EState × Array (ℕ × ℕ)) :
    EState × Array (ℕ × ℕ) :=
  if t.1 > 0 then ((st.1.litCode t.2).1, st.2.push (t.1, (st.1.litCode t.2).2)) else st

private theorem codes_eq (s : EState) (c : PBConstr) :
    s.codes c = ((c.terms.foldl (fun st t => codesStep t st) (s, #[])).1,
      (c.terms.foldl (fun st t => codesStep t st) (s, #[])).2.qsort fun a b => a.1 > b.1) := by
  unfold EState.codes
  simp only [Id.run]
  rw [forIn_ite_yield (p := fun (t : ℕ × Literal ℕ) (_ : EState × Array (ℕ × ℕ)) => t.1 > 0)]
  rfl

/-- The invariant of the loop of `codes`, after the terms `done`. -/
private def CodesInv (s : EState) (G : ℕ → Option PBConstr) (done : List (ℕ × Literal ℕ))
    (st : EState × Array (ℕ × ℕ)) : Prop :=
  VarsExt s st.1 G ∧ (st.2.toList.map fun p => (p.1, dec st.1.vars p.2)) = done ∧
  ∀ p ∈ st.2, p.2 < 2 * st.1.vars.size

private theorem codesInv_step {s : EState} {G : ℕ → Option PBConstr}
    {done : List (ℕ × Literal ℕ)} {st : EState × Array (ℕ × ℕ)} (hI : CodesInv s G done st)
    (t : ℕ × Literal ℕ) :
    CodesInv s G (done ++ [t].filter fun t => 0 < t.1) (codesStep t st) := by
  obtain ⟨hv, hmap, hlt⟩ := hI
  unfold codesStep
  by_cases ht : 0 < t.1
  · simp only [show t.1 > 0 from ht, ↓reduceIte]
    obtain ⟨hv', hlt', hdec'⟩ := litCode_spec hv.core hv.slack t.2
    refine ⟨hv.trans hv', ?_, fun p hp => ?_⟩
    · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, hdec',
        List.filter_cons, ht, decide_true, ↓reduceIte, List.filter_nil]
      rw [← hmap]
      exact congrArg (· ++ _) (List.map_congr_left fun p hp => by
        rw [dec_ext hv'.vars_pre (hlt p (by simpa using hp))])
    · rcases Array.mem_push.1 hp with hp | rfl
      · dsimp only
        exact lt_of_lt_of_le (hlt p hp) (by have := hv'.vars_pre.length_le; simp at this; omega)
      · exact hlt'
  · simp only [show ¬t.1 > 0 from ht, ↓reduceIte]
    exact ⟨hv, by simp [hmap, ht], hlt⟩

private theorem codes_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (c : PBConstr) :
    let r := s.codes c
    VarsExt s r.1 G ∧ (r.2.toList.map fun p => (p.1, dec r.1.vars p.2)).Perm (posTerms c) ∧
    ∀ p ∈ r.2, p.2 < 2 * r.1.vars.size := by
  have hloop : ∀ (L : List (ℕ × Literal ℕ)) (done : List (ℕ × Literal ℕ))
      (st : EState × Array (ℕ × ℕ)), CodesInv s G done st →
      CodesInv s G (done ++ L.filter fun t => 0 < t.1)
        (L.foldl (fun st t => codesStep t st) st) := by
    intro L
    induction L with
    | nil => intro done st hI; simpa using hI
    | cons t L ih =>
      intro done st hI
      have e : done ++ (t :: L).filter (fun t => 0 < t.1) =
          (done ++ [t].filter (fun t => 0 < t.1)) ++ L.filter (fun t => 0 < t.1) := by
        rw [List.append_assoc, ← List.filter_append]; rfl
      rw [List.foldl_cons, e]; exact ih _ _ (codesInv_step hI t)
  obtain ⟨hv, hmap, hlt⟩ := hloop c.terms [] (s, #[]) ⟨VarsExt.refl h hs, rfl, by simp⟩
  rw [codes_eq]
  refine ⟨hv, ?_, fun p hp => hlt p (Array.mem_def.2 ((Array.qsort_perm _ _).mem_iff.1
    (Array.mem_def.1 hp)))⟩
  simp only [List.nil_append] at hmap
  rw [posTerms, ← hmap]
  exact (Array.qsort_perm _ _).map _

/-- The occurrence lists after `pushCons` registers the terms `L` of the constraint `i`. -/
private def occFold (i : ℕ) (L : List (ℕ × ℕ)) (o : Array (Array ℕ)) : Array (Array ℕ) :=
  L.foldl (fun o a => o.modify a.2 fun x => (x.push i).push a.1) o

private theorem occFold_size (i : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (o : Array (Array ℕ)), (occFold i L o).size = o.size
  | [], _ => rfl
  | a :: L, o => by
    simp only [occFold, List.foldl_cons] at *
    rw [show List.foldl _ _ L = occFold i L _ from rfl, occFold_size i L]
    simp

private theorem occFold_get (i : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (o : Array (Array ℕ)), (∀ a ∈ L, a.2 < o.size) → ∀ ℓ : ℕ,
      (occFold i L o)[ℓ]!.toList =
        o[ℓ]!.toList ++ flatL ((L.filter (·.2 == ℓ)).map fun a => (i, a.1))
  | [], _, _, ℓ => by simp [occFold, flatL]
  | a :: L, o, hL, ℓ => by
    have hrest := occFold_get i L (o.modify a.2 fun x => (x.push i).push a.1)
      (fun b hb => by simpa using hL b (List.mem_cons_of_mem _ hb)) ℓ
    simp only [occFold, List.foldl_cons] at hrest ⊢
    rw [hrest]
    have ha := hL a List.mem_cons_self
    simp only [getElem!_eq, Array.getElem?_modify]
    by_cases hal : a.2 = ℓ
    · subst hal
      simp [Array.getElem?_eq_getElem ha, flatL]
    · simp [hal]

private theorem fold_lits : ∀ (L : List (ℕ × ℕ)) (b : EState),
    L.foldl (fun b a => { b with lits := b.lits.push a.2, coeffs := b.coeffs.push a.1 }) b =
      { b with lits := b.lits ++ (L.map Prod.snd).toArray,
               coeffs := b.coeffs ++ (L.map Prod.fst).toArray }
  | [], b => by simp
  | a :: L, b => by
    rw [List.foldl_cons, fold_lits L]
    simp

private theorem fold_occ (i : ℕ) : ∀ (L : List (ℕ × ℕ)) (b : EState),
    L.foldl (fun b a => { b with occ := b.occ.modify a.2 fun x => (x.push i).push a.1 }) b =
      { b with occ := occFold i L b.occ }
  | [], b => rfl
  | a :: L, b => by
    rw [List.foldl_cons, fold_occ i L]
    rfl

private theorem pushCons_eq (s : EState) (ts : Array (ℕ × ℕ)) (d : ℕ) (s0 : ℤ) (cl : Bool)
    (hh : Hint) : s.pushCons ts d s0 cl hh =
      ({ s with cons := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
                cpos := s.cpos.push s.lits.size
                alive := EState.setPush s.alive s.cons.size 1
                lits := s.lits ++ (ts.toList.map Prod.snd).toArray
                coeffs := s.coeffs ++ (ts.toList.map Prod.fst).toArray
                slack := s.slack.push 0
                rootReason := EState.setPush s.rootReason s.cons.size 0
                occ := if (!cl && decide (0 < d)) = true then
                    occFold s.cons.size ts.toList s.occ else s.occ }, s.cons.size) := by
  unfold EState.pushCons
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, pure_bind, ← Array.foldl_toList,
    fold_lits, fold_occ]
  split <;> rfl

private theorem setPush_get (b : ByteArray) {i : ℕ} (j : ℕ) (v : UInt8) (hi : i ≤ b.size) :
    (EState.setPush b i v).get! j = if j = i then v else b.get! j := by
  unfold EState.setPush
  split
  · rw [ByteArray.get!_set!]
    by_cases hj : j = i
    · subst hj; simp [*]
    · simp [hj, Ne.symm hj]
  · rw [ByteArray.get!_push]
    have : i = b.size := by omega
    subst this; rfl

private theorem le_setPush_size (b : ByteArray) {i : ℕ} (v : UInt8) (hi : i ≤ b.size) :
    i + 1 ≤ (EState.setPush b i v).size := by
  unfold EState.setPush; split
  · rw [ByteArray.size_set!]; omega
  · rw [ByteArray.size_push]; omega

private theorem append_get_left (a : Array ℕ) (l : List ℕ) {k : ℕ} (hk : k < a.size) :
    (a ++ l.toArray)[k]! = a[k]! := by
  simp only [getElem!_eq, Array.getElem?_append_left hk]

private theorem append_get_right (a : Array ℕ) (l : List ℕ) (k : ℕ) :
    (a ++ l.toArray)[a.size + k]! = l[k]?.getD default := by
  simp only [getElem!_eq, Array.getElem?_append_right (show a.size ≤ a.size + k by omega),
    Nat.add_sub_cancel_left, List.getElem?_toArray]

private theorem pairsL_append : ∀ (A : List ℕ), A.length % 2 = 0 → ∀ B : List (ℕ × ℕ),
    pairsL (A ++ flatL B) = pairsL A ++ B
  | [], _, B => pairsL_flatL B
  | [_], h, _ => by simp at h
  | a :: b :: A, h, B => by
    simp only [List.cons_append, pairsL, List.cons_append, List.cons.injEq, true_and]
    exact pairsL_append A (by simp at h; omega) B

private theorem length_flatL : ∀ B : List (ℕ × ℕ), (flatL B).length = 2 * B.length
  | [] => rfl
  | p :: B => by simp [flatL, length_flatL B]; omega

private theorem wsum_append {os : Array ℕ} {A : List ℕ} {B : List (ℕ × ℕ)}
    (hos : os.toList = A ++ flatL B) (hA : A.length % 2 = 0) (c : ℕ) :
    wsum c os = (((pairsL A).filter (·.1 == c)).map (·.2)).sum +
      ((B.filter (·.1 == c)).map (·.2)).sum := by
  simp [wsum, hos, pairsL_append A hA B]

private theorem stored_new (s : EState) (ts : Array (ℕ × ℕ)) (r : CRec)
    (hst : r.start = s.lits.size) (hsz : r.size = ts.size) (hc : s.coeffs.size = s.lits.size) :
    stored (s.lits ++ (ts.toList.map Prod.snd).toArray)
      (s.coeffs ++ (ts.toList.map Prod.fst).toArray) r = ts.toList ∧
    scodes (s.lits ++ (ts.toList.map Prod.snd).toArray) r = ts.toList.map Prod.snd := by
  constructor
  · apply List.ext_getElem (by simp [stored, hsz])
    intro k h1 h2
    simp only [stored, List.getElem_map, List.getElem_range, hst]
    rw [append_get_right, ← hc, append_get_right]
    have hk : k < ts.toList.length := by simpa [stored, hsz] using h1
    simp [List.getElem?_eq_getElem hk]
  · apply List.ext_getElem (by simp [scodes, seg, hsz])
    intro k h1 h2
    simp only [scodes, seg, List.getElem_map, List.getElem_range, hst]
    rw [append_get_right]
    have hk : k < ts.toList.length := by simpa [scodes, seg, hsz] using h1
    simp [List.getElem?_eq_getElem hk]

/-- The postcondition of `pushCons`: the new record takes index `s.cons.size`, only the constraint
and occurrence arrays change, the structural invariant holds for the updated database, and the
occurrence lists have only the new record's pairs appended. -/
private structure PushOut (s : EState) (G : ℕ → Option PBConstr) (ts : Array (ℕ × ℕ))
    (pc : PBConstr) (d : ℕ) (s0 : ℤ) (cl : Bool) (hh : Hint) (r : EState × ℕ) : Prop where
  idx : r.2 = s.cons.size
  frame : ∃ alive lits coeffs slack rootReason occ,
    r.1 = { s with cons := s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh)
                   cpos := s.cpos.push s.lits.size
                   alive, lits, coeffs, slack, rootReason, occ }
  core : InvCore r.1 (Function.update G s.cons.size (some pc))
  slack_old : ∀ c, c < s.cons.size → r.1.slack[c]! = s.slack[c]!
  stored_perm : ((stored r.1.lits r.1.coeffs r.1.cons[r.2]!).map
    fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc)
  not_watched : ∀ ℓ : ℕ, r.2 ∉ r.1.watches[ℓ]!
  rr_old : ∀ j, j ≠ s.cons.size → r.1.rootReason.get! j = s.rootReason.get! j
  occ_ext : ∀ ℓ : ℕ, ∃ B : List (ℕ × ℕ), r.1.occ[ℓ]!.toList = s.occ[ℓ]!.toList ++ flatL B ∧
    (∀ p ∈ B, p.1 = s.cons.size) ∧
    B.length = if (!cl && decide (0 < d)) = true then (ts.toList.filter (·.2 == ℓ)).length
      else 0

private theorem PushOut.rec_eq {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.cons[s.cons.size]! = ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame; rw [e, getElem!_push]; simp

private theorem PushOut.cons_push {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.cons = s.cons.push r.1.cons[s.cons.size]! := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame; rw [hp.rec_eq, e]

private theorem PushOut.static_eq {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) :
    r.1.vars = s.vars ∧ r.1.asg = s.asg ∧ r.1.roots = s.roots ∧ r.1.dirty = s.dirty ∧
      r.1.rootLen = s.rootLen ∧ r.1.rootConflict = s.rootConflict := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame; rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After a constraint is pushed, the slack counters of the others are still right. -/
private theorem PushOut.slack_but {s : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint} {r : EState × ℕ}
    (hp : PushOut s G ts pc d s0 cl hh r) (h : InvCore s G) (hs : SlackOk s G) :
    SlackOkBut r.1 (Function.update G s.cons.size (some pc)) s.cons.size := by
  obtain ⟨_, _, _, _, _, _, e⟩ := hp.frame
  intro c pc' hc hreg hne
  have hG : G c = some pc' := by simpa [Function.update, hne] using hc
  have hlt : c < s.cons.size := (h.live_pos hG).2
  have hcc : r.1.cons[c]! = s.cons[c]! := by rw [e, getElem!_push, ite_eq_right (by omega)]
  rw [hp.slack_old c hlt, hs c pc' hG (hcc ▸ hreg), e]

private theorem pushCons_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    {ts : Array (ℕ × ℕ)} {pc : PBConstr} {d : ℕ} {s0 : ℤ} {cl : Bool} {hh : Hint}
    (hts : (ts.toList.map fun p => (p.1, dec s.vars p.2)).Perm (posTerms pc))
    (hlt : ∀ p ∈ ts, p.2 < 2 * s.vars.size) (hd : d = pc.degree)
    (hcl : cl = true → 0 < pc.degree ∧ 2 ≤ ts.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ s0) :
    PushOut s G ts pc d s0 cl hh (s.pushCons ts d s0 cl hh) := by
  rw [pushCons_eq]
  have hcs := h.coeffs_size
  have hend : ∀ c, 1 ≤ c → c < s.cons.size → s.cons[c]!.start + s.cons[c]!.size ≤ s.lits.size :=
    fun c => range_end h.layout _ c rfl
  let B (ℓ : ℕ) : List (ℕ × ℕ) := if (!cl && decide (0 < d)) = true then
    (ts.toList.filter (·.2 == ℓ)).map (fun a => (s.cons.size, a.1)) else []
  have hB1 : ∀ ℓ p, p ∈ B ℓ → p.1 = s.cons.size := fun ℓ p hp => by
    simp only [B] at hp; split at hp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
    · cases hp
  have hoccL : ∀ ℓ : ℕ, (if (!cl && decide (0 < d)) = true then
      occFold s.cons.size ts.toList s.occ else s.occ)[ℓ]!.toList =
      s.occ[ℓ]!.toList ++ flatL (B ℓ) := fun ℓ => by
    simp only [B]; split
    · exact occFold_get _ _ _ (fun a ha => by rw [h.occ_size]; exact hlt a (by simpa using ha)) ℓ
    · simp [flatL]
  have hnew := stored_new s ts ⟨s.lits.size, ts.size, d, s0, cl, hh⟩ rfl rfl hcs
  have hold : ∀ c, 1 ≤ c → c < s.cons.size →
      stored (s.lits ++ (ts.toList.map Prod.snd).toArray)
        (s.coeffs ++ (ts.toList.map Prod.fst).toArray) s.cons[c]! =
        stored s.lits s.coeffs s.cons[c]! ∧
      scodes (s.lits ++ (ts.toList.map Prod.snd).toArray) s.cons[c]! = scodes s.lits s.cons[c]! :=
    fun c h1 h2 => stored_congr fun k _ hk2 =>
      ⟨append_get_left _ _ (by have := hend c h1 h2; omega),
        append_get_left _ _ (by have := hend c h1 h2; omega)⟩
  have hcp : ∀ c, c < s.cons.size →
      (s.cons.push (CRec.mk s.lits.size ts.size d s0 cl hh))[c]! = s.cons[c]! := fun c hc => by
    rw [getElem!_push, ite_eq_right (by omega)]
  have hap : ∀ c, c ≠ s.cons.size →
      (EState.setPush s.alive s.cons.size 1).get! c = s.alive.get! c := fun c hc => by
    rw [setPush_get _ _ _ h.alive_size, ite_eq_right hc]
  refine ⟨rfl, ⟨_, _, _, _, _, _, rfl⟩, ?_,
    fun c hc => by rw [getElem!_push, ite_eq_right (by rw [h.slack_size]; omega)],
    by simp only [getElem!_push, ↓reduceIte, hnew.1]; exact hts,
    fun ℓ hm => by have := (h.watch_name ℓ _ hm).1; omega,
    fun j hj => by rw [setPush_get _ _ _ h.rr_size, ite_eq_right hj],
    fun ℓ => ⟨B ℓ, hoccL ℓ, hB1 ℓ, by simp only [B]; split <;> simp⟩⟩
  exact { h with
    occ_size := by split <;> simp [occFold_size, h.occ_size]
    cons_pos := by simp
    cpos_size := by simp [h.cpos_size]
    slack_size := by simp [h.slack_size]
    alive_size := by simpa only [Array.size_push] using le_setPush_size s.alive 1 h.alive_size
    rr_size := by simpa only [Array.size_push] using le_setPush_size s.rootReason 0 h.rr_size
    coeffs_size := by simp [hcs]
    layout := fun c h1 h2 => by
      simp only [Array.size_push] at h2 ⊢
      by_cases hc : c = s.cons.size
      · subst hc
        simp only [getElem!_push, ↓reduceIte, Array.size_append, List.size_toArray,
          List.length_map, Array.length_toList, Nat.lt_irrefl, h.cpos_size, and_true]
      · rw [hcp c (by omega), getElem!_push, ite_eq_right (by rw [h.cpos_size]; exact hc)]
        obtain ⟨l1, l2⟩ := h.layout c h1 (by omega)
        refine ⟨l1, ?_⟩
        rw [l2, getElem!_push]
        by_cases hc1 : c + 1 = s.cons.size
        · simp [hc1, h.cpos_size]
        · simp only [hc1, h.cpos_size, show c + 1 < s.cons.size by omega, ↓reduceIte,
            show c + 1 < s.cons.size + 1 by omega]
    alive0 := by rw [hap 0 (by have := h.cons_pos; omega)]; exact h.alive0
    live := fun c => by
      rw [Function.update_apply, setPush_get _ _ _ h.alive_size]
      by_cases hc : c = s.cons.size
      · subst hc; simp
      · simp only [hc, ↓reduceIte, Array.size_push, h.live c]
        exact and_congr_left' (by omega)
    rep := fun c pc' hc => by
      by_cases hci : c = s.cons.size
      · subst hci; simp only [Function.update_self, Option.some.injEq] at hc
        subst hc; simp only [getElem!_push, ↓reduceIte]
        exact ⟨hd, fun ℓ hℓ => by
            rw [hnew.2] at hℓ
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hℓ; exact hlt q (by simpa using hq),
          by rw [hnew.2]; simpa [List.map_map, Function.comp_def] using hts.map Prod.snd,
          fun _ => by rw [hnew.1]; exact hts, hcl⟩
      · simp only [Function.update, hci, dite_false] at hc
        obtain ⟨h1, h2⟩ := h.live_pos hc
        rw [hcp c h2]
        obtain ⟨e1, e2⟩ := hold c h1 h2
        exact rep_congr (h.rep c pc' hc) e1 e2
    occ_even := fun ℓ => by
      rw [← Array.length_toList, hoccL, List.length_append, length_flatL, Array.length_toList]
      have := h.occ_even ℓ; omega
    occ_name := fun ℓ p hp => by
      rw [hoccL ℓ, pairsL_append _ (by simpa using h.occ_even ℓ)] at hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨h1, h2⟩ := h.occ_name ℓ p hp
        exact ⟨by simp; omega, fun ha => by
          rw [hap p.1 (by omega)] at ha; rw [hcp p.1 h1]; exact h2 ha⟩
      · simp only [B] at hp; split at hp
        · rename_i hreg; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
          exact ⟨by simp, fun _ => by simpa [getElem!_push, reg] using hreg⟩
        · cases hp
    occ_exact := fun c pc' hc hreg ℓ => by
      rw [wsum_append (hoccL ℓ) (by simpa using h.occ_even ℓ)]
      by_cases hci : c = s.cons.size
      · subst hci; simp only [getElem!_push, ↓reduceIte, reg] at hreg ⊢
        rw [hnew.1, filter_beq_eq_nil (l := pairsL s.occ[ℓ]!.toList) (f := (·.1))
          (x := s.cons.size) fun q hq => Nat.ne_of_lt (h.occ_name ℓ q hq).1]
        simp [B, hreg, List.filter_map, Function.comp_def]
      · simp only [Function.update, hci, dite_false] at hc
        obtain ⟨h1, h2⟩ := h.live_pos hc
        rw [hcp c h2] at hreg ⊢
        rw [(hold c h1 h2).1, ← h.occ_exact c pc' hc hreg ℓ,
          filter_beq_eq_nil (l := B ℓ) (f := (·.1)) (x := c) fun q hq =>
            (hB1 ℓ q hq).symm ▸ Ne.symm hci]
        simp [wsum]
    watch_name := fun ℓ c hc =>
      let ⟨h1, h2⟩ := h.watch_name ℓ c hc; ⟨by simp; omega, by rw [hcp c h1]; exact h2⟩
    watch_count := fun c pc' hc hcl ℓ => by
      by_cases hci : c = s.cons.size
      · subst hci
        rw [Array.count_eq_zero_of_not_mem fun hm => by have := (h.watch_name ℓ _ hm).1; omega]
        exact Nat.zero_le _
      · simp only [Function.update, hci, dite_false] at hc
        obtain ⟨h1, h2⟩ := h.live_pos hc
        rw [hcp c h2] at hcl ⊢
        have hsz2 := ((h.rep c pc' hc).clause hcl).2.1
        have he := hend c h1 h2
        rw [append_get_left _ _ (by omega), append_get_left _ _ (by omega)]
        exact h.watch_count c pc' hc hcl ℓ
    roots := fun i hi =>
      let ⟨h1, h2⟩ := h.roots i hi; ⟨by simp; omega, by rw [hcp i h1]; exact h2⟩ }

/-- One step of the loop of `checkFresh` choosing the watches of a clause, on its term array. -/
private def cfStep (V : ByteArray) (p : ℕ) (st : Array ℕ × ℕ) (k : ℕ) : Array ℕ × ℕ :=
  if (decide (st.2 < 2) && litVal V st.1[p + k]! != 2) = true then
    (st.1.swapIfInBounds (p + st.2) (p + k), st.2 + 1) else st

private theorem cf_forIn (p : ℕ) : ∀ (l : List ℕ) (st : EState × ℕ),
    forIn (m := Id) l st (fun k (st : EState × ℕ) =>
      if (decide (st.2 < 2) && litVal st.1.asg.value st.1.lits[p + k]! != 2) = true then
        pure (ForInStep.yield
          ({ st.1 with lits := st.1.lits.swapIfInBounds (p + st.2) (p + k) }, st.2 + 1))
      else pure (ForInStep.yield (st.1, st.2))) =
      pure ({ st.1 with lits := (l.foldl (cfStep st.1.asg.value p) (st.1.lits, st.2)).1 },
        (l.foldl (cfStep st.1.asg.value p) (st.1.lits, st.2)).2)
  | [], _ => rfl
  | k :: l, st => by
    rw [List.forIn_cons, List.foldl_cons]
    by_cases hc : (decide (st.2 < 2) && litVal st.1.asg.value st.1.lits[p + k]! != 2) = true
    · simp only [hc, ↓reduceIte, pure_bind, cf_forIn p l]
      rw [show cfStep st.1.asg.value p (st.1.lits, st.2) k =
        (st.1.lits.swapIfInBounds (p + st.2) (p + k), st.2 + 1) by simp [cfStep, hc]]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind, cf_forIn p l]
      rw [show cfStep st.1.asg.value p (st.1.lits, st.2) k = (st.1.lits, st.2) by simp [cfStep, hc]]

private theorem seg_succ (L : Array ℕ) (p k : ℕ) :
    seg L p (k + 1) = seg L p k ++ [L[p + k]!] := by
  simp [seg, List.range_succ]

/-- The invariant of the watch-selection loop of `checkFresh` after `k` positions, from the term
array `L0`: only positions `[p, p + k)` moved, and among themselves; the first `j` hold literals
that are not false, and if `j < 2` the others are false. -/
private structure CfInv (V : ByteArray) (L0 : Array ℕ) (p k : ℕ) (st : Array ℕ × ℕ) :
    Prop where
  size : st.1.size = L0.size
  out : ∀ q, (q < p ∨ p + k ≤ q) → st.1[q]! = L0[q]!
  perm : (seg st.1 p k).Perm (seg L0 p k)
  jle : st.2 ≤ k ∧ st.2 ≤ 2
  nf : ∀ t, t < st.2 → litVal V st.1[p + t]! ≠ 2
  fl : st.2 < 2 → ∀ t, st.2 ≤ t → t < k → litVal V st.1[p + t]! = 2

private theorem cfInv_step {V : ByteArray} {L0 : Array ℕ} {p k : ℕ} {st : Array ℕ × ℕ}
    (hk : p + k < L0.size) (hI : CfInv V L0 p k st) :
    CfInv V L0 p (k + 1) (cfStep V p st k) := by
  obtain ⟨L, j⟩ := st
  obtain ⟨hsz, hout, hperm, ⟨hjk, hj2⟩, hnf, hfl⟩ := hI
  dsimp only at hsz hout hperm hjk hj2 hnf hfl
  have hpk : (seg L p (k + 1)).Perm (seg L0 p (k + 1)) := by
    rw [seg_succ, seg_succ, hout _ (Or.inr le_rfl)]; exact hperm.append_right _
  unfold cfStep
  by_cases hc : (decide (j < 2) && litVal V L[p + k]! != 2) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hj, hnk⟩ := hc
    have hget := get_swap L (x := p + j) (y := p + k) (by omega) (by omega)
    let σ : ℕ → ℕ := fun t => if t = j then k else if t = k then j else t
    have hσ : ∀ t, (L.swapIfInBounds (p + j) (p + k))[p + t]! = L[p + σ t]! := fun t => by
      rw [hget]; simp only [σ]; split_ifs <;> grind
    refine ⟨by simp [hsz], fun q hq => ?_, ?_, ⟨by omega, by omega⟩, fun t ht => ?_,
      fun hj1 t ht1 ht2 => ?_⟩
    · rw [hget, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hout q (by omega)
    · refine List.Perm.trans ?_ hpk
      have : seg (L.swapIfInBounds (p + j) (p + k)) p (k + 1) =
          (List.range (k + 1)).map fun t => (fun t => L[p + t]!) (σ t) :=
        List.map_congr_left fun t _ => hσ t
      rw [this]; exact perm_swap_map (fun t => L[p + t]!) (by omega) (by omega)
    · dsimp only at ht ⊢; rw [hσ t]; simp only [σ]
      split_ifs <;> first | exact hnk | exact hnf t (by omega) | omega
    · dsimp only at hj1 ht1 ht2 ⊢; rw [hσ t]; simp only [σ]
      have : j = 0 := by omega
      subst this; split_ifs
      · omega
      · exact hfl (by omega) 0 le_rfl (by omega)
      · exact hfl (by omega) t (by omega) (by omega)
  · rw [ite_eq_right hc]
    refine ⟨hsz, fun q hq => hout q (by omega), hpk, ⟨by omega, hj2⟩, hnf, fun hj t ht1 ht2 => ?_⟩
    by_cases htk : t = k
    · subst htk
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
        Decidable.not_not] at hc
      exact hc hj
    · exact hfl hj t ht1 (by omega)

private theorem cfInv_fold {V : ByteArray} {L0 : Array ℕ} {p : ℕ} :
    ∀ k, p + k ≤ L0.size →
      CfInv V L0 p k ((List.range k).foldl (cfStep V p) (L0, 0))
  | 0, _ => ⟨rfl, fun _ _ => rfl, List.Perm.refl _, ⟨le_refl _, Nat.zero_le 2⟩,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact cfInv_step (by omega) (cfInv_fold k (by omega))

/-- Extending the trail keeps the structural invariant and the slack counters. -/
private theorem InvCore.asg_ext {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) {a : Asg} (ha : AsgOk s.vars.size a) (he : AsgExt s.asg a) :
    InvCore { s with asg := a } G ∧ SlackOk { s with asg := a } G := by
  refine ⟨{ h with asg := ha, qhead_le := le_trans h.qhead_le he.size_le }, ?_⟩
  intro c pc hc hr
  rw [hs c pc hc hr]
  exact congrArg (VeriPB.slack · pc) (ext_tlits he h.qhead_le).symm

/-- Watching a new clause `i` by its first two literals keeps the invariant. -/
private theorem InvCore.watch_new {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s G) (hG : G i = some pc) (hcl : s.cons[i]!.clause = true)
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) :
    InvCore { s with
      watches := (s.watches.modify s.lits[s.cons[i]!.start]! (·.push i)).modify
        s.lits[s.cons[i]!.start + 1]! (·.push i) } G := by
  have hrep := h.rep i pc hG
  have hsz := (hrep.clause hcl).2.1
  have hw' : ∀ k, k < 2 → s.lits[s.cons[i]!.start + k]! < s.watches.size := fun k hk => by
    rw [h.watches_size]
    exact hrep.lt _ (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩)
  have hW2 := fun c ℓ => count_modify₂ s.watches i c ℓ (by simpa using hw' 0 (by omega))
    (hw' 1 (by omega))
  exact { h with
    watches_size := by simp [h.watches_size]
    watch_name := fun ℓ c hc => by
      have hm := Array.count_pos_iff.2 hc
      rw [hW2] at hm
      by_cases hci : c = i
      · subst hci; exact ⟨(h.live_pos hG).2, hcl⟩
      · rw [ite_eq_right hci, Nat.add_zero] at hm
        exact h.watch_name ℓ c (Array.count_pos_iff.1 hm)
    watch_count := fun c pc' hc hcl' ℓ => by
      dsimp only
      rw [hW2]
      by_cases hci : c = i
      · subst hci
        rw [Array.count_eq_zero_of_not_mem (hw ℓ), Nat.zero_add, ite_eq_left rfl]
      · rw [ite_eq_right hci, Nat.add_zero]
        exact h.watch_count c pc' hc hcl' ℓ }

private theorem checkFresh_spec {s : EState} {G : ℕ → Option PBConstr} {i : ℕ} {pc : PBConstr}
    (h : InvCore s G) (hs : SlackOkBut s G i) (hG : G i = some pc)
    (hal : ((stored s.lits s.coeffs s.cons[i]!).map fun p => (p.1, dec s.vars p.2)).Perm
      (posTerms pc))
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) : PropOut s G (s.checkFresh i) := by
  have hl := h.live_pos hG
  have hrep := h.rep i pc hG
  have hsl := freshSlack_eq h hal hrep.lt hrep.degree
  have hanti :=
    slack_anti (tlits_take_sub (vars := s.vars) (trail := s.asg.trail) (k := s.qhead)) pc
  unfold EState.checkFresh
  simp only [Id.run]
  rw [hsl]
  generalize hX : VeriPB.slack (tlits s.vars s.asg.trail s.qhead) pc = X at hanti ⊢
  split
  · rename_i hcl
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', cf_forIn, pure_bind,
      show [:s.cons[i]!.size].size = s.cons[i]!.size by simp [Std.Legacy.Range.size],
      ← List.range_eq_range']
    obtain ⟨_, hsz2, _⟩ := hrep.clause hcl
    have hF := cfInv_fold (V := s.asg.value) (L0 := s.lits) (p := s.cons[i]!.start)
      s.cons[i]!.size (range_end h.layout _ i rfl hl.1 hl.2)
    generalize List.foldl (cfStep s.asg.value s.cons[i]!.start) (s.lits, 0)
      (List.range s.cons[i]!.size) = F at hF ⊢
    obtain ⟨L, j⟩ := F
    obtain ⟨hLsz, hLout, hLperm, hjle, hLnf, hLfl⟩ := hF
    dsimp only at hLsz hLout hLperm hjle hLnf hLfl ⊢
    have hpL := lits_perm_live h h.rep hG hcl hLperm hLout
    have hrepL := hpL.rep i pc hG
    have hw0 : L[s.cons[i]!.start]! < 2 * s.vars.size :=
      hrepL.lt _ (List.mem_map.2 ⟨0, by simp; omega, rfl⟩)
    have hL : InvCore { s with lits := L } G := {
      h with
      coeffs_size := h.coeffs_size.trans hLsz.symm
      layout := fun c h1 h2 => by simpa [hLsz] using h.layout c h1 h2
      rep := hpL.rep
      occ_exact := fun c pc' hc hreg ℓ => by
        dsimp only; rw [hpL.stored_nonclause c pc' hc (reg_clause_false hreg)]
        exact h.occ_exact c pc' hc hreg ℓ
      watch_count := fun c pc' hc hcl' ℓ => by
        by_cases hci : c = i
        · subst hci; simp [Array.count_eq_zero_of_not_mem (hw ℓ)]
        · obtain ⟨ew0, ew1⟩ := hpL.watches_other c pc' hc hcl' hci
          dsimp only; rw [ew0, ew1]; exact h.watch_count c pc' hc hcl' ℓ }
    have hinv := hL.watch_new hG hcl hw
    have hslk : SlackOk s G := hs.of_not_reg (reg_of_clause hcl)
    by_cases hX0 : X < 0
    · rw [ite_eq_left hX0]
      exact ⟨⟨_, _, _, _, _, _, rfl⟩, hinv, hslk, AsgExt.refl _, ChainFrom.of_size _ _ _,
        OccFiltered.refl _ _, ConflOk.some hG (by dsimp only [pure]; omega)⟩
    rw [ite_eq_right hX0]
    by_cases hu : (j == 1 && litVal s.asg.value L[s.cons[i]!.start]! == 0) = true
    · rw [ite_eq_left hu]
      simp only [Bool.and_eq_true, beq_iff_eq] at hu
      obtain ⟨hj1, h0⟩ := hu
      have hf : (scodes L s.cons[i]!).filter (fun ℓ => s.asg.value.get! ℓ != 2) =
          [L[s.cons[i]!.start]!] := by
        rw [scodes_filter (by omega) fun k' h1 h2 => by
          simpa [litVal] using hLfl (by omega) k' (by omega) h2]
        have hnf0 := hLnf 0 (by omega)
        simp only [Nat.add_zero] at hnf0
        simp [show (s.asg.value.get! L[s.cons[i]!.start]! != 2) = true by
          simpa [litVal] using hnf0]
      obtain ⟨ha', he', hch⟩ := AsgProgress.assign h.asg hw0 h0 hG
        ⟨h.asg.not_mem_of_zero h.nodup hw0 h0,
          slack_one h.nodup h.asg hrepL hf (hrepL.clause hcl).1⟩
      obtain ⟨hI', hS'⟩ := InvCore.asg_ext hinv hslk ha' he'
      exact ⟨⟨_, _, _, _, _, _, rfl⟩, hI', hS', he', hch, OccFiltered.refl _ _, ConflOk.none⟩
    · rw [ite_eq_right hu]
      exact ⟨⟨_, _, _, _, _, _, rfl⟩, hinv, hslk, AsgExt.refl _, ChainFrom.of_size _ _ _,
        OccFiltered.refl _ _, ConflOk.none⟩
  · rename_i hcl
    have hcl' : s.cons[i]!.clause = false := by simpa using hcl
    have hinv : InvCore { s with slack := s.slack.set! i X } G :=
      { h with slack_size := by simp [h.slack_size] }
    have hslk := hX ▸ hs.set hG (h.slack_size ▸ hl.2)
    split
    · rename_i hneg
      exact ⟨⟨_, _, _, _, _, _, rfl⟩, hinv, hslk, AsgExt.refl _, ChainFrom.of_size _ _ _,
        OccFiltered.refl _ _, ConflOk.some hG (by dsimp only [pure]; omega)⟩
    · rename_i hneg
      obtain ⟨ha', he', hch'⟩ := propagatePB_spec (G := G) (sl := X) h.nodup h.asg hrep hcl' hG
        (by omega)
      obtain ⟨hI', hS'⟩ := InvCore.asg_ext hinv hslk ha' he'
      exact ⟨⟨_, _, _, _, _, _, rfl⟩, hI', hS', he', hch', OccFiltered.refl _ _, ConflOk.none⟩

/-- **Propagating a new constraint** from scratch, then the database, keeps the invariant. -/
private theorem propagateFresh_spec {s : EState} {G : ℕ → Option PBConstr} {i : ℕ}
    {pc : PBConstr} (h : InvCore s G) (hs : SlackOkBut s G i) (hG : G i = some pc)
    (hal : ((stored s.lits s.coeffs s.cons[i]!).map fun p => (p.1, dec s.vars p.2)).Perm
      (posTerms pc))
    (hw : ∀ ℓ : ℕ, i ∉ s.watches[ℓ]!) : PropOut s G (s.propagateFresh i) := by
  have h4 := checkFresh_spec h hs hG hal hw
  unfold EState.propagateFresh
  rcases hq : s.checkFresh i with ⟨s₄, cf⟩
  rw [hq] at h4
  cases cf with
  | some k => exact h4
  | none => exact h4.trans (propagate_spec h4.core h4.slack)

/-- One step of `markRootReasons`. -/
private def mark (b : EState) (a : ℕ) : EState :=
  { b with rootReason := b.rootReason.set! b.asg.reason[b.asg.trail[a]! / 2]! 1 }

private theorem markRootReasons_spec (s : EState) (n : ℕ) :
    (∃ rr, s.markRootReasons n = { s with rootReason := rr }) ∧
    (s.markRootReasons n).rootReason.size = s.rootReason.size ∧
    (∀ j, s.rootReason.get! j ≠ 0 → (s.markRootReasons n).rootReason.get! j ≠ 0) ∧
    ∀ k (hk : k < s.asg.trail.size), n ≤ k →
      s.asg.reason[s.asg.trail[k] / 2]! < s.rootReason.size →
      (s.markRootReasons n).rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0 := by
  have key : ∀ (L : List ℕ) (t : EState), t.asg = s.asg →
      ∃ rr, L.foldl mark t = { t with rootReason := rr } ∧ rr.size = t.rootReason.size ∧
        (∀ j, t.rootReason.get! j ≠ 0 → rr.get! j ≠ 0) ∧
        ∀ i ∈ L, s.asg.reason[s.asg.trail[i]! / 2]! < t.rootReason.size →
          rr.get! s.asg.reason[s.asg.trail[i]! / 2]! ≠ 0 := by
    intro L
    induction L with
    | nil => intro t _; exact ⟨t.rootReason, rfl, rfl, fun _ h => h, by simp⟩
    | cons i L ih =>
      intro t ht
      obtain ⟨rr, h1, h2, h3, h4⟩ := ih (mark t i) ht
      simp only [mark] at h1 h2 h3 h4
      refine ⟨rr, by simpa [mark] using h1, by rw [h2, ByteArray.size_set!],
        fun j hj => h3 j ?_, ?_⟩
      · rw [ByteArray.get!_set!]; split
        · decide
        · exact hj
      · intro i' hi' hlt
        rcases List.mem_cons.1 hi' with rfl | hi'
        · refine h3 _ ?_
          rw [ByteArray.get!_set!, ht]; simp [hlt]
        · exact h4 i' hi' (by rw [ByteArray.size_set!]; exact hlt)
  obtain ⟨rr, h1, h2, h3, h4⟩ := key (List.range' n [n:s.asg.trail.size].size) s rfl
  have hm : s.markRootReasons n = { s with rootReason := rr } := by
    unfold EState.markRootReasons
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    exact h1
  rw [hm]
  refine ⟨⟨rr, rfl⟩, h2, h3, fun k hk hnk hlt => ?_⟩
  have := h4 k (by simp [List.mem_range'_1, Std.Legacy.Range.size]; omega)
    (by rw [getElem!_pos s.asg.trail k hk]; exact hlt)
  rwa [getElem!_pos s.asg.trail k hk] at this

/-- Marking the reasons of the trail entries from `n` on as root reasons, those before `n` being
marked already, and recording the root level and a real conflict gives the invariant. -/
private theorem Inv.of_mark {s : EState} {G : ℕ → Option PBConstr} {n : ℕ} (h : InvCore s G)
    (hs : SlackOk s G) (hch : ChainFrom s.vars G 0 s.asg)
    (hrr : ∀ k (hk : k < s.asg.trail.size), k < n →
      s.rootReason.get! s.asg.reason[s.asg.trail[k] / 2]! ≠ 0)
    {rc : Option ℕ} (hrc : ∀ k, rc = some k → ∃ pc, G k = some pc ∧
      VeriPB.slack (tlits s.vars s.asg.trail s.asg.trail.size) pc < 0) (d : Bool) :
    Inv { s.markRootReasons n with
      rootLen := (s.markRootReasons n).asg.trail.size, rootConflict := rc, dirty := d } G := by
  obtain ⟨⟨rr, hm⟩, hsize, hmono, hmark⟩ := markRootReasons_spec s n
  rw [hm] at hsize hmono hmark ⊢
  refine { h with
    rr_size := hsize ▸ h.rr_size
    slack := hs
    rootLen := fun _ => rfl
    rr := fun _ k hk => ?_
    chain := fun _ => hch
    conflict := fun _ => hrc }
  by_cases hkn : k < n
  · exact hmono _ (hrr k hk hkn)
  · obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
    exact hmark k hk (by omega) (lt_of_lt_of_le (h.live_pos hpc).2 h.rr_size)

/-! ### The operations -/

/-- The slack of a constraint is at most the sum of its coefficients less its degree. -/
private theorem slack_le_coeffSum (ρ : List (Literal ℕ)) (c : PBConstr) :
    VeriPB.slack ρ c ≤ (coeffSum c.terms : ℤ) - c.degree := by
  have := slack_anti (ρ := []) (ρ' := ρ) (by simp) c
  have h0 : VeriPB.slack [] c = (coeffSum c.terms : ℤ) - c.degree := by
    simp [VeriPB.slack, falsified]
  omega

/-- A chain of forced trail entries ending in a conflict gives hints that the kernel's
propagation replays to a conflict: the reasons of the entries in trail order, then the
conflicting constraint. -/
private theorem rup_of_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    {cons : Array CRec} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hch : ChainFrom vars G 0 a)
    (hres : ∀ c pc, G c = some pc → resolve db neg cons[c]!.hint = some pc)
    {k : ℕ} {pc : PBConstr} (hk : G k = some pc)
    (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0) :
    ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  let xs : List (Hint × Literal ℕ) :=
    a.trail.toList.map fun ℓ => (cons[a.reason[ℓ / 2]!]!.hint, dec vars ℓ)
  refine ⟨xs.map (·.1) ++ [cons[k]!.hint], rupHints_of_forces xs [] [] (by simp) ?_ ?_⟩
  · intro j hj
    have hj' : j < a.trail.size := by simpa [xs] using hj
    obtain ⟨pc', hG', hF⟩ := hch j hj' (Nat.zero_le _)
    refine ⟨pc', ?_, ?_⟩
    · simpa [xs] using hres _ _ hG'
    · have : (xs.take j).map (·.2) = tlits vars a.trail j := by
        simp [xs, tlits, List.map_take, Function.comp_def]
      simpa [this, xs] using hF
  · refine ⟨pc, hres _ _ hk, ?_⟩
    have : xs.map (·.2) = tlits vars a.trail a.trail.size := by
      simp [xs, tlits, Function.comp_def, List.take_of_length_le]
    simpa [this] using hsl

/-- The analysis of a conflict changes only the marks. -/
private theorem analyze_fst (s : EState) (k : ℕ) :
    ∃ seen, (s.analyze k).1 = { s with seen } := ⟨_, rfl⟩

/-- **Deleting a constraint** keeps the invariant for the constraints left. -/
private theorem kill_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (i : ℕ) :
    Inv (s.kill i) (Function.update G i none) ∧ (s.kill i).cons = s.cons := by
  have hG : ∀ c pc, Function.update G i none c = some pc → c ≠ i ∧ G c = some pc := fun c pc hc =>
    if hci : c = i then by subst hci; simp at hc
    else ⟨hci, by simpa [Function.update, hci] using hc⟩
  let s' : EState := { s with alive := s.alive.set! i 0 }
  have hcore : InvCore s' (Function.update G i none) := {
    h.toInvCore with
    alive_size := by simp only [s', ByteArray.size_set!]; exact h.alive_size
    alive0 := by simp only [s', ByteArray.get!_set!_zero]; split <;> simp [h.alive0]
    live := fun c => by
      simp only [s', ByteArray.get!_set!_zero]
      by_cases hci : c = i
      · subst hci; simp
      · simp only [hci, ↓reduceIte, Function.update, dite_false]; exact h.live c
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
    fun c pc hc => h.slack c pc (hG c pc hc).2
  refine ⟨?_, by unfold EState.kill; dsimp only; split <;> rfl⟩
  unfold EState.kill; dsimp only; split
  · exact Inv.of_dirty { hcore with } hslack rfl
  · rename_i hn
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hn
    exact { hcore with
      slack := hslack, rootLen := h.rootLen, rr := h.rr
      chain := fun hd k hk hm => by
        obtain ⟨pc, hpc, hF⟩ := h.chain hd k hk hm
        have hne : s.asg.reason[s.asg.trail[k] / 2]! ≠ i := fun he => h.rr hd k hk (he ▸ hn.1)
        exact ⟨pc, by simpa [Function.update, hne] using hpc, hF⟩
      conflict := fun hd k hk => by
        obtain ⟨pc, hpc, hsl⟩ := h.conflict hd k hk
        have hne : k ≠ i := fun he => hn.2 (he ▸ hk)
        exact ⟨pc, by simpa [Function.update, hne] using hpc, hsl⟩ }

/-- The state a step of a `for` loop continues with. -/
private def stepVal {β : Type} : ForInStep β → β
  | .done b => b
  | .yield b => b

/-- An invariant of the steps of a `for` loop over a list holds after it. -/
private theorem forIn_list_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (xs : List α) (init : β), (∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) → P init →
      P (forIn xs init f).run
  | [], _, _, h0 => by simpa using h0
  | a :: as, init, hf, h0 => by
    rw [List.forIn_cons]
    have h1 := hf a List.mem_cons_self init h0
    cases h : f a init with
    | done b => rw [h] at h1; exact h1
    | yield b =>
      rw [h] at h1
      exact forIn_list_inv P f as b (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1

/-- An invariant of a `for` loop over a list, followed by a continuation. -/
private theorem bind_forIn_list_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : List α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run :=
  hg _ (forIn_list_inv P f xs init hf h0)

/-- An invariant of a `for` loop over an array, followed by a continuation. -/
private theorem bind_forIn_inv {α β γ : Type} (P : β → Prop) (Q : γ → Prop) {xs : Array α}
    {init : β} {f : α → β → Id (ForInStep β)} {g : β → Id γ} (h0 : P init)
    (hf : ∀ a ∈ xs, ∀ b, P b → P (stepVal (f a b).run)) (hg : ∀ b, P b → Q (g b).run) :
    Q (forIn xs init f >>= g).run := by
  rw [← Array.forIn_toList]
  exact bind_forIn_list_inv P Q h0 (fun a ha => hf a (by simpa using ha)) hg

/-- **Rebuilding the root level** establishes the invariant. -/
private theorem rebuild_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) :
    Inv s.rebuild G ∧ s.rebuild.cons = s.cons ∧ s.rebuild.dirty = false := by
  obtain ⟨⟨sl0, a0, hb⟩, hbI, hbS, hbt, -⟩ := backtrack_spec h hs (Nat.zero_le s.asg.trail.size)
  unfold EState.rebuild; simp only [Id.run]
  generalize s.backtrack 0 = s₁ at hb hbI hbS hbt ⊢
  have hcons : s₁.cons = s.cons := by rw [hb]
  have ht0 : s₁.asg.trail.size = 0 := by rw [hbt]; simp
  let P (st : EState × Option ℕ) : Prop :=
    InvCore st.1 G ∧ SlackOk st.1 G ∧ ChainFrom st.1.vars G 0 st.1.asg ∧
    ConflOk st.1.vars G st.1.asg.trail st.2 ∧ st.1.cons = s.cons ∧ st.1.alive = s₁.alive ∧
    st.1.rootReason.size = s₁.rootReason.size ∧ ∀ i ∈ st.1.roots, s₁.alive.get! i ≠ 0
  refine bind_forIn_inv P (fun r => Inv r G ∧ r.cons = s.cons ∧ r.dirty = false) ?_ ?_ ?_
  · refine ⟨{ hbI with
        rr_size := by simp only [ByteArray.size, Array.size_replicate]; exact hbI.rr_size
        roots := fun i hi => hbI.roots i (Array.mem_filter.1 hi).1 }, hbS,
      fun k hk => by simp only [ht0] at hk; omega, ConflOk.none, hcons, rfl,
      by simp only [ByteArray.size, Array.size_replicate],
      fun i hi => by simpa using (Array.mem_filter.1 hi).2⟩
  · rintro i hi ⟨st, cf⟩ ⟨hI, hS, hC, hK, hc, ha, hr, hroots⟩
    simp only at hI hS hC hK hc ha hr hroots ⊢
    have hil := hbI.roots i (Array.mem_filter.1 hi).1
    rw [hcons, ← hc] at hil
    have hal : st.alive.get! i ≠ 0 := by rw [ha]; simpa using (Array.mem_filter.1 hi).2
    obtain ⟨pc, hG⟩ := Option.isSome_iff_exists.1 ((hI.live i).2 ⟨hil.1, hal⟩)
    have hrep := hI.rep i pc hG
    have hprop : ∀ st' : EState, InvCore st' G → SlackOk st' G → ChainFrom st'.vars G 0 st'.asg →
        st'.cons = st.cons → st'.alive = st.alive → st'.rootReason = st.rootReason →
        st'.roots = st.roots → P st'.propagate := fun st' hI' hS' hC' h1 h2 h3 h4 => by
      have hp := propagate_spec hI' hS'
      obtain ⟨epv, epc, epa, epo, epr, -, -⟩ := hp.static_eq
      exact ⟨hp.core, hp.slack, epv.symm ▸ hC'.ext hp.ext hp.chain,
        epv.symm ▸ hp.confl, epc.trans (h1.trans hc),
        epa.trans (h2.trans ha), by rw [epr, h3, hr],
        by simpa [epo, h4] using hroots⟩
    cases cf with
    | some k0 =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hI, hS, hC, hK, hc, ha, hr, hroots⟩
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      cases hcl : st.cons[i]!.clause with
      | false =>
        have hreg : reg st.cons[i]! = true := by
          simp only [reg, hcl, Bool.not_false, Bool.true_and, decide_eq_true_eq]
          exact hil.2.resolve_left (by simp [hcl])
        have hsl : VeriPB.slack (tlits st.vars st.asg.trail st.asg.trail.size) pc ≤ st.slack[i]! :=
          (hS i pc hG hreg) ▸ slack_anti tlits_take_sub pc
        by_cases hneg : st.slack[i]! < 0
        · simp only [Bool.false_eq_true, ↓reduceIte, hneg]
          exact ⟨hI, hS, hC, ConflOk.some hG (by dsimp only [stepVal, Id.run, pure]; omega),
            hc, ha, hr, hroots⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hneg, Bool.not_false]
          obtain ⟨ha', he, hn⟩ := propagatePB_spec hI.nodup hI.asg hrep hcl hG hsl
          obtain ⟨hI', hS'⟩ := InvCore.asg_ext hI hS ha' he
          exact hprop _ hI' hS' (hC.ext he hn) rfl rfl rfl rfl
      | true =>
        obtain ⟨-, -, h0⟩ := hrep.clause hcl
        have hsl := slack_le_coeffSum (tlits st.vars st.asg.trail st.asg.trail.size) pc
        by_cases hneg : st.cons[i]!.slack0 < 0
        · simp only [↓reduceIte, hneg]
          exact ⟨hI, hS, hC, ConflOk.some hG (by dsimp only [stepVal, Id.run, pure]; omega),
            hc, ha, hr, hroots⟩
        · simp only [↓reduceIte, hneg, Bool.not_true, Bool.false_eq_true]
          exact hprop st hI hS hC rfl rfl rfl rfl
  · rintro ⟨st, cf⟩ ⟨hI, hS, hC, hK, hc, -, -, -⟩
    obtain ⟨⟨rr, hm⟩, -⟩ := markRootReasons_spec st 0
    exact ⟨Inv.of_mark hI hS hC (fun _ _ h => absurd h (Nat.not_lt_zero _)) hK false,
      by dsimp only; rw [hm]; exact hc, rfl⟩

private theorem ChainFrom.vars_ext {vars vars' : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ}
    {a : Asg} (hc : ChainFrom vars G m a) (h : vars.toList <+: vars'.toList)
    (ht : ∀ ℓ ∈ a.trail, ℓ < 2 * vars.size) : ChainFrom vars' G m a := fun k hk hm => by
  obtain ⟨pc, hpc, hF⟩ := hc k hk hm
  exact ⟨pc, hpc, by rw [tlits_ext h ht, dec_ext h (ht _ (by simp))]; exact hF⟩

private theorem ChainFrom.mono {vars : Array ℕ} {G G' : ℕ → Option PBConstr} {m : ℕ} {a : Asg}
    (hc : ChainFrom vars G m a) (hG : ∀ c pc, G c = some pc → G' c = some pc) :
    ChainFrom vars G' m a := fun k hk hm => by
  obtain ⟨pc, hpc, hF⟩ := hc k hk hm
  exact ⟨pc, hG _ _ hpc, hF⟩

/-- The constraints of a new engine index extend those before. -/
private theorem update_some_of {G : ℕ → Option PBConstr} {i : ℕ} (hi : G i = none)
    {pc : PBConstr} {c : ℕ} {pc' : PBConstr} (hc : G c = some pc') :
    Function.update G i (some pc) c = some pc' := by
  have : c ≠ i := fun he => by rw [he, hi] at hc; cases hc
  simpa [Function.update, this] using hc

/-- Lifting a root chain across new variables, a pushed constraint, and new forced propagations. -/
private theorem ChainFrom.extend_added {s s' : EState} {G : ℕ → Option PBConstr} {pc : PBConstr}
    (h : Inv s G) (hd : s.dirty = false) (hGi : G s.cons.size = none)
    (hv : s.vars.toList <+: s'.vars.toList) (he : AsgExt s.asg s'.asg)
    (hn : ChainFrom s'.vars (Function.update G s.cons.size (some pc)) s.asg.trail.size s'.asg) :
    ChainFrom s'.vars (Function.update G s.cons.size (some pc)) 0 s'.asg :=
  (((h.chain hd).vars_ext hv h.asg.trail_lt).mono fun _ _ => update_some_of hGi).ext he hn

private theorem foldl_fst_add (l : List (ℕ × ℕ)) :
    ∀ n, l.foldl (fun t x => t + x.1) n = n + (l.map (·.1)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => intro n; simp [ih]; omega

/-- The total of the coefficients computed by `add`. -/
private theorem foldl_fst_eq {vars : Array ℕ} {ts : Array (ℕ × ℕ)} {c : PBConstr}
    (h : (ts.toList.map fun p => (p.1, dec vars p.2)).Perm (posTerms c)) :
    ts.foldl (fun t x => t + x.1) 0 = coeffSum c.terms := by
  have hp : (ts.toList.map (·.1)).Perm ((posTerms c).map (·.1)) := by
    simpa [List.map_map, Function.comp_def] using h.map (·.1)
  rw [← coeffSum_posTerms, ← Array.foldl_toList, foldl_fst_add, Nat.zero_add, coeffSum, hp.sum_nat]

private theorem getD_zero_le_foldl (ts : Array (ℕ × ℕ)) :
    ((ts[0]?.map (·.1)).getD 0) ≤ ts.foldl (fun t x => t + x.1) 0 := by
  rw [← Array.foldl_toList]
  cases ts with
  | mk l => cases l with
    | nil => simp
    | cons x l => simp [foldl_fst_add]

/-- Record that the root level is to be rebuilt if it is in conflict. -/
private def markDirty (s : EState) : EState :=
  if s.rootConflict.isSome then { s with dirty := true } else s

/-- A state with a root level to be rebuilt or in conflict, marked so, keeps the invariant. -/
private theorem markDirty_spec {s : EState} {G : ℕ → Option PBConstr} (hs : SlackOk s G)
    (h : InvCore s G) (hd : (s.dirty || s.rootConflict.isSome) = true) :
    Inv (markDirty s) G ∧ (markDirty s).cons = s.cons := by
  unfold markDirty
  split
  · exact ⟨Inv.of_dirty { h with } hs rfl, rfl⟩
  · rename_i hrc
    exact ⟨Inv.of_dirty h hs (by simpa [hrc] using hd), rfl⟩

/-- The part of `Cslib.Logic.PL.VeriPB.Elab.EState.add` after the constraint is pushed and
registered as a root, restated as a function of that state for the proof (`add_eq`). -/
private def addTail (s : EState) (clause : Bool) (i : ℕ) : EState × ℕ :=
  if s.dirty || s.rootConflict.isSome then
    let r := s.cons[i]!
    let s := if !clause then
        { s with slack := s.slack.set! i (s.freshSlack r.start r.size r.degree) }
      else
        { s with
          watches := ((s.watches.modify s.lits[r.start]! (·.push i)).modify
            s.lits[r.start + 1]! (·.push i)) }
    (markDirty s, i)
  else
    let s' := (s.propagateFresh i).1.markRootReasons s.asg.trail.size
    ({ s' with
      rootLen := s'.asg.trail.size
      rootConflict := if (s.propagateFresh i).2.isSome then (s.propagateFresh i).2
        else s'.rootConflict }, i)

private theorem add_eq (s : EState) (c : PBConstr) (h : Hint) :
    s.add c h =
      let ts := (s.codes c).2
      let total : ℕ := ts.foldl (fun t x => t + x.1) 0
      let clause := 2 ≤ ts.size && 0 < c.degree && ts.all (c.degree ≤ ·.1)
      let p := (s.codes c).1.pushCons ts c.degree ((total : ℤ) - c.degree) clause h
      addTail (if (total : ℤ) - c.degree < (((ts[0]?.map (·.1)).getD 0 : ℕ) : ℤ) ||
          total < c.degree then { p.1 with roots := p.1.roots.push p.2 } else p.1) clause p.2 := by
  unfold EState.add addTail markDirty
  rcases s.codes c with ⟨s₁, ts⟩
  dsimp only
  generalize (2 ≤ ts.size && 0 < c.degree && ts.all (c.degree ≤ ·.1)) = cl
  rcases s₁.pushCons ts c.degree _ cl h with ⟨s₂, i⟩
  dsimp only
  generalize (((ts.foldl (fun t x => t + x.1) 0 : ℕ) : ℤ) - c.degree <
      (((ts[0]?.map (·.1)).getD 0 : ℕ) : ℤ) ||
      ts.foldl (fun t x => t + x.1) 0 < c.degree) = isRoot
  simp only [Id.run]
  cases isRoot <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases (s₂.dirty || s₂.rootConflict.isSome)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · simp only [↓reduceIte]
      cases cl <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
        cases s₂.rootConflict.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- No constraint has the next engine index. -/
private theorem InvCore.none_of_size {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G) :
    G s.cons.size = none := by
  cases hg : G s.cons.size with
  | none => rfl
  | some _ => have := ((h.live s.cons.size).1 (by simp [hg])).1; omega

/-- The state `rupHints` and `extend` start from: the root level rebuilt if it must be. -/
private theorem rebuilt_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) :
    Inv (if s.dirty = true then s.rebuild else s) G ∧
      (if s.dirty = true then s.rebuild else s).cons = s.cons ∧
      (if s.dirty = true then s.rebuild else s).dirty = false := by
  split
  · exact rebuild_spec h.toInvCore h.slack
  · rename_i hd; exact ⟨h, rfl, by simpa using hd⟩

private theorem flatL_pairsL : ∀ A : List ℕ, A.length % 2 = 0 → flatL (pairsL A) = A
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: A, h => by
    simp only [pairsL, flatL, List.cons.injEq, true_and]
    exact flatL_pairsL A (by simp at h; omega)

/-- The occurrence lists after a constraint is pushed and propagation has run: the old pairs, of
which only those of dead constraints may be gone, then the pairs of the pushed constraint. -/
private theorem occ_split {s₂ s₃ X : EState} {G : ℕ → Option PBConstr} (hI₂ : InvCore s₂ G)
    {ts : Array (ℕ × ℕ)} {d : ℕ}
    (hocc₃ : ∀ ℓ : ℕ, ∃ B : List (ℕ × ℕ), s₃.occ[ℓ]!.toList = s₂.occ[ℓ]!.toList ++ flatL B ∧
      (∀ p ∈ B, p.1 = s₂.cons.size) ∧
      B.length = if (!false && decide (0 < d)) = true then (ts.toList.filter (·.2 == ℓ)).length
        else 0)
    (hal : s₃.alive.get! s₂.cons.size ≠ 0) (hX : OccFiltered s₃.alive s₃.occ X.occ) :
    ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), X.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s₂.cons.size) ∧ (∀ p ∈ PB, p.1 = s₂.cons.size) ∧
      PB.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0 := fun ℓ => by
  obtain ⟨B, h1, h2, h3⟩ := hocc₃ ℓ
  have hP : ∀ p ∈ pairsL s₂.occ[ℓ]!.toList, p.1 ≠ s₂.cons.size := fun p hp =>
    Nat.ne_of_lt (hI₂.occ_name ℓ p hp).1
  have h3' : B.length = if 0 < d then (ts.toList.filter (·.2 == ℓ)).length else 0 := by
    rw [h3]; simp
  have hs3 : s₃.occ[ℓ]!.toList = flatL (pairsL s₂.occ[ℓ]!.toList ++ B) := by
    rw [h1, flatL_append, flatL_pairsL _ (by rw [Array.length_toList]; exact hI₂.occ_even ℓ)]
  rcases hX ℓ with hx | hx
  · exact ⟨_, B, by rw [hx, hs3], hP, h2, h3'⟩
  · refine ⟨(pairsL s₂.occ[ℓ]!.toList).filter fun p => s₃.alive.get! p.1 != 0, B, ?_,
      fun p hp => hP p (List.mem_of_mem_filter hp), h2, h3'⟩
    rw [hx, hs3, pairsL_flatL, List.filter_append]
    congr 2
    exact List.filter_eq_self.2 fun p hp => by rw [h2 p hp]; simpa using hal

/-- The postcondition of encoding (`codes`) and pushing (`pushCons`) a constraint `pc`,
re-indexed directly to `s.cons.size` for `add_spec` and `rupHints_spec`. -/
private structure AddedCons (s s₂ : EState) (G : ℕ → Option PBConstr) (ts : Array (ℕ × ℕ))
    (pc : PBConstr) (cl : Bool) (hh : Hint) (i : ℕ) : Prop where
  idx : i = s.cons.size
  vars_pre : s.vars.toList <+: s₂.vars.toList
  asg_ext : AsgExt s.asg s₂.asg
  trail_eq : s₂.asg.trail = s.asg.trail
  cons_push : s₂.cons = s.cons.push s₂.cons[s.cons.size]!
  rec_fields : s₂.cons[s.cons.size]!.degree = pc.degree ∧ s₂.cons[s.cons.size]!.clause = cl ∧
    s₂.cons[s.cons.size]!.hint = hh
  core : InvCore s₂ (Function.update G s.cons.size (some pc))
  slack_but : SlackOkBut s₂ (Function.update G s.cons.size (some pc)) s.cons.size
  stored_perm : ((stored s₂.lits s₂.coeffs s₂.cons[s.cons.size]!).map
    fun p => (p.1, dec s₂.vars p.2)).Perm (posTerms pc)
  not_watched : ∀ ℓ : ℕ, s.cons.size ∉ s₂.watches[ℓ]!
  rr_old : ∀ j, j ≠ s.cons.size → s₂.rootReason.get! j = s.rootReason.get! j
  static : s₂.roots = s.roots ∧ s₂.dirty = s.dirty ∧ s₂.rootLen = s.rootLen ∧
    s₂.rootConflict = s.rootConflict
  terms_lt : ∀ p ∈ ts, p.2 < 2 * s₂.vars.size
  occ_split : ∀ {X : EState}, cl = false → OccFiltered s₂.alive s₂.occ X.occ →
    ∀ ℓ : ℕ, ∃ PA PB : List (ℕ × ℕ), X.occ[ℓ]!.toList = flatL (PA ++ PB) ∧
      (∀ p ∈ PA, p.1 ≠ s.cons.size) ∧ (∀ p ∈ PB, p.1 = s.cons.size) ∧
      PB.length = if 0 < pc.degree then (ts.toList.filter (·.2 == ℓ)).length else 0

private theorem codes_pushCons_spec {s : EState} {G : ℕ → Option PBConstr} (h : InvCore s G)
    (hs : SlackOk s G) (pc : PBConstr) (s0 : Array (ℕ × ℕ) → ℤ) (cl : Array (ℕ × ℕ) → Bool)
    (hh : Hint)
    (hcl : ∀ {vars : Array ℕ} {ts : Array (ℕ × ℕ)},
      (ts.toList.map fun p => (p.1, dec vars p.2)).Perm (posTerms pc) → cl ts = true →
      0 < pc.degree ∧ 2 ≤ ts.size ∧ (coeffSum pc.terms : ℤ) - pc.degree ≤ s0 ts) :
    let cd := s.codes pc
    let r := cd.1.pushCons cd.2 pc.degree (s0 cd.2) (cl cd.2) hh
    AddedCons s r.1 G cd.2 pc (cl cd.2) hh r.2 := by
  have hcodes := codes_spec h hs pc
  rcases hcd : s.codes pc with ⟨s₁, ts⟩
  rw [hcd] at hcodes; dsimp only at hcodes ⊢
  obtain ⟨hv, hperm, hlt⟩ := hcodes
  obtain ⟨hcs, htr1, hrr1, hrl1, hrc1, hd1, ho1⟩ := hv.static_eq
  have hpush := pushCons_spec (hh := hh) hv.core hperm hlt rfl (hcl hperm)
  rcases hpc : s₁.pushCons ts pc.degree (s0 ts) (cl ts) hh with ⟨s₂, i⟩
  rw [hpc] at hpush; dsimp only at hpush ⊢
  have hi : i = s.cons.size := hpush.idx.trans (congrArg Array.size hcs)
  have hrec := hcs ▸ hpush.rec_eq
  obtain ⟨hv21, ha21, ho21, hd21, hrl21, hrc21⟩ := hpush.static_eq
  have hI₂ : InvCore s₂ (Function.update G s.cons.size (some pc)) := hcs ▸ hpush.core
  refine ⟨hi, hv21 ▸ hv.vars_pre, ha21 ▸ hv.asg_ext, by rw [ha21, htr1], hcs ▸ hpush.cons_push,
    by rw [hrec]; exact ⟨rfl, rfl, rfl⟩, hI₂, hcs ▸ hpush.slack_but hv.core hv.slack,
    hv21 ▸ hi ▸ hpush.stored_perm, hi ▸ hpush.not_watched,
    fun j hj => by rw [hpush.rr_old j (hcs.symm ▸ hj), hrr1],
    ⟨ho21.trans ho1, hd21.trans hd1, hrl21.trans hrl1, hrc21.trans hrc1⟩,
    fun p hp => hv21 ▸ hlt p hp, fun {X} hclf hX =>
      hcs ▸ occ_split (X := X) hv.core (by simpa [hclf] using hpush.occ_ext)
        (hcs.symm ▸ ((hI₂.live _).1 (by simp)).2) hX⟩

/-- **Adding a constraint** keeps the invariant, the constraint taking the next engine index. -/
private theorem add_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (c : PBConstr)
    (hh : Hint) :
    (s.add c hh).2 = s.cons.size ∧ Inv (s.add c hh).1 (Function.update G s.cons.size (some c)) ∧
    (s.add c hh).1.cons = s.cons.push (s.add c hh).1.cons[s.cons.size]! ∧
    (s.add c hh).1.cons[s.cons.size]!.hint = hh := by
  have hGi := h.toInvCore.none_of_size
  have hcp := codes_pushCons_spec h.toInvCore h.slack c
    (fun ts => ((ts.foldl (fun t x => t + x.1) 0 : ℕ) : ℤ) - c.degree)
    (fun ts => 2 ≤ ts.size && 0 < c.degree && ts.all (c.degree ≤ ·.1)) hh
    fun hperm hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.2, hc.1.1, by rw [foldl_fst_eq hperm]⟩
  rw [add_eq]; dsimp only
  rcases hcd : s.codes c with ⟨s₁, ts⟩
  rw [hcd] at hcp; dsimp only at hcp
  rcases hpc : s₁.pushCons ts c.degree _ _ hh with ⟨s₂, i⟩
  rw [hpc] at hcp; dsimp only at hcp
  have hi := hcp.idx; subst hi
  obtain ⟨-, hd21, -, -⟩ := hcp.static
  -- The record is a root or not; either way only `roots` changes, so the rest is proved once.
  generalize hX : (if _ = true then ({ s₂ with roots := s₂.roots.push s.cons.size } : EState)
    else s₂) = X
  obtain ⟨R, rfl, hRok⟩ : ∃ R, X = { s₂ with roots := R } ∧ ∀ j ∈ R, j < s₂.cons.size ∧
      (s₂.cons[j]!.clause = true ∨ 0 < s₂.cons[j]!.degree) := by
    subst hX; split
    · rename_i hcond
      refine ⟨_, rfl, fun j hj => ?_⟩
      rcases Array.mem_push.1 hj with hj | rfl
      · exact hcp.core.roots j hj
      · refine ⟨by rw [hcp.cons_push]; simp, ?_⟩
        rw [hcp.rec_fields.1]
        by_cases hd : 0 < c.degree
        · exact Or.inr hd
        · have := getD_zero_le_foldl ts
          rcases (by simpa using hcond : _ ∨ _) with h' | h' <;> omega
    · exact ⟨s₂.roots, rfl, hcp.core.roots⟩
  unfold addTail
  have hI₃ : InvCore { s₂ with roots := R } (Function.update G s.cons.size (some c)) :=
    { hcp.core with roots := hRok }
  have hS₃ : SlackOkBut { s₂ with roots := R } (Function.update G s.cons.size (some c))
      s.cons.size := hcp.slack_but
  have hGi' : Function.update G s.cons.size (some c) s.cons.size = some c := by simp
  have hrep := hcp.core.rep _ _ hGi'
  have fin : ∀ Z : EState, Inv Z (Function.update G s.cons.size (some c)) → Z.cons = s₂.cons →
      Inv Z (Function.update G s.cons.size (some c)) ∧
        Z.cons = s.cons.push Z.cons[s.cons.size]! ∧ Z.cons[s.cons.size]!.hint = hh :=
    fun Z hZ hc => ⟨hZ, by rw [hc]; exact hcp.cons_push, by rw [hc]; exact hcp.rec_fields.2.2⟩
  split
  · rename_i hdc
    cases hcb : (decide (2 ≤ ts.size) && decide (0 < c.degree) &&
        ts.all fun x => decide (c.degree ≤ x.1)) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    · rw [freshSlack_eq hI₃ (r := s₂.cons[s.cons.size]!) hcp.stored_perm hrep.lt hrep.degree]
      obtain ⟨h1, h2⟩ := markDirty_spec
        (hS₃.set hGi' (by rw [hcp.core.slack_size, hcp.cons_push]; simp))
        { hI₃ with slack_size := (Array.size_set! _ _ _).trans hcp.core.slack_size } hdc
      exact fin _ h1 h2
    · have hcl' : s₂.cons[s.cons.size]!.clause = true := hcp.rec_fields.2.1.trans hcb
      obtain ⟨h1, h2⟩ := markDirty_spec (s := { s₂ with roots := R, watches := _ })
        (hcp.slack_but.of_not_reg (reg_of_clause hcl'))
        (hI₃.watch_new hGi' hcl' hcp.not_watched) hdc
      exact fin _ h1 h2
  · rename_i hdc
    have hd2 : s₂.dirty = false ∧ s₂.rootConflict = none := by simpa using hdc
    have hds : s.dirty = false := hd21.symm.trans hd2.1
    have hp5 := propagateFresh_spec (s := { s₂ with roots := R }) hI₃ hcp.slack_but hGi'
      hcp.stored_perm hcp.not_watched
    rcases hpf : ({ s₂ with roots := R } : EState).propagateFresh s.cons.size with ⟨s₅, cf⟩
    rw [hpf] at hp5; dsimp only at hp5 ⊢
    obtain ⟨hv5, hc5, -, -, hr5, -, hrc5⟩ := hp5.static_eq
    have hes : AsgExt s.asg s₅.asg := hcp.asg_ext.trans hp5.ext
    have hn₀ : s₂.asg.trail.size = s.asg.trail.size := congrArg Array.size hcp.trail_eq
    have hch := ChainFrom.extend_added h hds hGi (hv5 ▸ hcp.vars_pre) hes
      (by rw [← hn₀, hv5]; exact hp5.chain)
    have hrr : ∀ k (hk : k < s₅.asg.trail.size), k < s₂.asg.trail.size →
        s₅.rootReason.get! s₅.asg.reason[s₅.asg.trail[k] / 2]! ≠ 0 := fun k hk hkn => by
      rw [hn₀] at hkn
      have htk : s₅.asg.trail[k] = s.asg.trail[k] := ext_getElem hes hkn
      obtain ⟨pc, hpc, -⟩ := h.chain hds k hkn (Nat.zero_le _)
      have hlt' := (h.live_pos hpc).2
      rw [htk, hes.2 _ (by simp), hr5, hcp.rr_old _ (by omega)]
      exact h.rr hds k hkn
    obtain ⟨⟨rr, hm⟩, -⟩ := markRootReasons_spec s₅ s₂.asg.trail.size
    refine ⟨rfl, fin _ (Inv.of_mark hp5.core hp5.slack hch hrr (fun k hk => ?_) _)
      (by rw [hm]; exact hc5)⟩
    split at hk
    · rw [hv5]; exact hp5.confl k hk
    · rw [hm, hrc5, hd2.2] at hk; cases hk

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
          intro he; simp [he] at h2
        obtain ⟨PB', p, rfl⟩ := List.eq_nil_or_concat PB |>.resolve_left hne
        refine ⟨PB', ?_, ?_⟩
        · simp only [st', getElem!_eq, Array.getElem?_modify]
          have hlt := hx x List.mem_cons_self
          rw [Array.getElem?_eq_getElem hlt]
          simp only [↓reduceIte, Option.map_some, Option.getD_some]
          rw [getElem!_eq, Array.getElem?_eq_getElem hlt] at h1
          simp only [Option.getD_some] at h1
          exact pop2_flatL (by rw [h1, List.concat_eq_append, List.append_assoc])
        · simp at h2 ⊢; omega
      · refine ⟨PB, ?_, ?_⟩
        · simp only [st', getElem!_eq, Array.getElem?_modify, hℓ, ↓reduceIte] at h1 ⊢
          exact h1
        · simpa [hℓ] using h2
    obtain ⟨⟨occ, hocc⟩, hsz, hr⟩ := popAll PA l st' (fun y hy => by
      simpa [st'] using hx y (List.mem_cons_of_mem _ hy)) hst'
    exact ⟨⟨occ, by simpa [st'] using hocc⟩, by simpa [st'] using hsz, hr⟩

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
  have hne : ∀ c pc', G c = some pc' → c ≠ i := fun _ _ hc he => by rw [he, hGi] at hc; cases hc
  have hlive : ∀ c pc', G c = some pc' → 1 ≤ c ∧ c < i := fun c pc' hc =>
    have := h.live_pos (hupd c pc' hc); have := hne c pc' hc; by omega
  have hcons : ∀ c, c < i → s.cons.pop[c]! = s.cons[c]! := fun c hc => getElem!_pop _ (by omega)
  have hst : s.cons[i]!.start ≤ s.lits.size := by
    have := range_end h.layout _ i rfl hi1 (by omega); omega
  have hrange : ∀ c, 1 ≤ c → c < i → s.cons[c]!.start + s.cons[c]!.size ≤ s.cons[i]!.start :=
    fun c h1 hc => range_le h.layout h1 i hc (by omega)
  have hcongr : ∀ c, 1 ≤ c → c < i →
      stored (s.lits.shrink s.cons[i]!.start) (s.coeffs.shrink s.cons[i]!.start) s.cons[c]! =
        stored s.lits s.coeffs s.cons[c]! ∧
      scodes (s.lits.shrink s.cons[i]!.start) s.cons[c]! = scodes s.lits s.cons[c]! :=
    fun c h1 hc => stored_congr fun k _ hk => by
      have := hrange c h1 hc; exact ⟨getElem!_shrink _ (by omega), getElem!_shrink _ (by omega)⟩
  have hlsz : (s.lits.shrink s.cons[i]!.start).size = s.cons[i]!.start := by simp; omega
  have hwsum : ∀ c pc', G c = some pc' → ∀ ℓ : ℕ, wsum c occ[ℓ]! = wsum c s.occ[ℓ]! := by
    intro c pc' hc ℓ
    obtain ⟨h0, -, PB, h1, h2⟩ := hocc ℓ
    have hnil := filter_beq_eq_nil (l := PB) (f := (·.1)) (x := c) fun p hp =>
      h2 p hp ▸ (hne c pc' hc).symm
    simp [wsum, h0, h1, pairsL_flatL, hnil]
  refine ⟨{ h with
    occ_size := hos ▸ h.occ_size
    cons_pos := by simp; omega
    cpos_size := by simp [h.cpos_size]
    slack_size := by simp [h.slack_size]
    alive_size := by simp only [ByteArray.size_set!, Array.size_pop]; have := h.alive_size; omega
    rr_size := by simp only [Array.size_pop]; have := h.rr_size; omega
    coeffs_size := by simp [h.coeffs_size]
    layout := fun c h1 hc => by
      simp only [Array.size_pop] at hc
      rw [hcons c (by omega), getElem!_pop _ (show c + 1 < s.cpos.size by rw [h.cpos_size]; omega)]
      obtain ⟨l1, l2⟩ := h.layout c h1 (by omega)
      refine ⟨l1, ?_⟩
      rw [l2, ite_eq_left (show c + 1 < s.cons.size by omega)]
      by_cases hci : c + 1 < s.cons.pop.size
      · rw [ite_eq_left hci,
          getElem!_pop _ (show c + 1 + 1 < s.cpos.size by rw [h.cpos_size]; simp at hci; omega)]
      · rw [ite_eq_right hci, hlsz, show c + 1 = i by simp at hci; omega,
          ← (h.layout i hi1 (by omega)).1]
    alive0 := by rw [ByteArray.get!_set!_zero]; simp [show (0 : ℕ) ≠ i by omega, h.alive0]
    live := fun c => by
      simp only [Array.size_pop, ByteArray.get!_set!_zero]
      by_cases hci : c = i
      · subst hci; simp [hGi]
      · simp only [hci, ↓reduceIte]
        have := h.live c
        simp only [Function.update, hci, dite_false] at this
        rw [this]; exact and_congr_left' (by omega)
    rep := fun c pc' hc => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      rw [hcons c hc']
      obtain ⟨e1, e2⟩ := hcongr c h1 hc'
      exact rep_congr (h.rep c pc' (hupd c pc' hc)) e1 e2
    occ_even := fun ℓ => by rw [← Array.length_toList, (hocc ℓ).1]; exact flatL_even _
    occ_name := fun ℓ p hp => by
      obtain ⟨h0, hpa, PB, h1, -⟩ := hocc ℓ
      rw [h0, pairsL_flatL] at hp
      obtain ⟨hlt, hreg⟩ := h.occ_name ℓ p
        (by rw [h1, pairsL_flatL]; exact List.mem_append_left _ hp)
      have hpi := hpa p hp
      simp only [Array.size_pop]
      refine ⟨by omega, fun ha => ?_⟩
      rw [hcons _ (by omega)]
      rw [ByteArray.get!_set!_zero, ite_eq_right hpi] at ha; exact hreg ha
    occ_exact := fun c pc' hc hreg ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      rw [hcons c hc'] at hreg ⊢
      rw [hwsum c pc' hc, (hcongr c h1 hc').1]
      exact h.occ_exact c pc' (hupd c pc' hc) hreg ℓ
    watch_name := fun ℓ c hc => by
      obtain ⟨h1, h2⟩ := h.watch_name ℓ c hc
      have : c ≠ i := fun he => by rw [he, hcl] at h2; cases h2
      simp only [Array.size_pop]; exact ⟨by omega, by rw [hcons c (by omega)]; exact h2⟩
    watch_count := fun c pc' hc hcc ℓ => by
      obtain ⟨h1, hc'⟩ := hlive c pc' hc
      rw [hcons c hc'] at hcc ⊢
      have hsz2 := ((h.rep c pc' (hupd c pc' hc)).clause hcc).2.1
      have := hrange c h1 hc'
      rw [getElem!_shrink _ (by omega), getElem!_shrink _ (by omega)]
      exact h.watch_count c pc' (hupd c pc' hc) hcc ℓ
    roots := fun j hj => by
      obtain ⟨h1, h2⟩ := h.roots j hj; have := hroots j hj
      simp only [Array.size_pop]; exact ⟨by omega, by rw [hcons j (by omega)]; exact h2⟩ }, ?_⟩
  intro c pc' hc hreg
  obtain ⟨-, hc'⟩ := hlive c pc' hc
  simp only at hreg ⊢
  rw [hcons c hc'] at hreg
  rw [getElem!_pop _ (show c + 1 < s.slack.size by rw [h.slack_size]; omega)]
  exact hS c pc' (hupd c pc' hc) hreg

/-- A chain carries over to an assignment with the same trail and the same reasons on it. -/
private theorem ChainFrom.congr {vars : Array ℕ} {G : ℕ → Option PBConstr} {m : ℕ} {a a' : Asg}
    (hc : ChainFrom vars G m a) (ht : a'.trail = a.trail)
    (hr : ∀ ℓ ∈ a.trail, a'.reason[ℓ / 2]! = a.reason[ℓ / 2]!) : ChainFrom vars G m a' := by
  intro k hk hm
  have hk' : k < a.trail.size := ht ▸ hk
  obtain ⟨pc, hpc, hF⟩ := hc k hk' hm
  have htk : a'.trail[k] = a.trail[k] := by simp [ht]
  exact ⟨pc, by rw [htk, hr _ (by simp)]; exact hpc, by rw [htk, ht]; exact hF⟩

/-- The end of `Cslib.Logic.PL.VeriPB.Elab.EState.rupHints`, after the trail is backtracked:
the negation is removed again (restated as a function for the proof). -/
private def removeTail (s : EState) (ts : Array (ℕ × ℕ)) (d i start : ℕ)
    (res : Option (Array Hint)) : EState × Option (Array Hint) := Id.run do
  let mut s := s
  if 0 < d then
    for (_, l) in ts do
      s := { s with occ := s.occ.modify l (·.pop.pop) }
  s := { s with cons := s.cons.pop }
  s := { s with cpos := s.cpos.pop }
  s := { s with alive := s.alive.set! i 0 }
  s := { s with slack := s.slack.pop }
  s := { s with lits := s.lits.shrink start }
  s := { s with coeffs := s.coeffs.shrink start }
  return (s, res)

private theorem removeTail_snd (s : EState) (ts : Array (ℕ × ℕ)) (d i start : ℕ)
    (res : Option (Array Hint)) : (removeTail s ts d i start res).2 = res := by
  unfold removeTail; simp only [Id.run]; split <;> rfl

/-- A state with the root trail, the reasons and the root marks of an invariant state, and more
variables, has its root level. -/
private theorem Inv.of_root {s₁ X : EState} {G : ℕ → Option PBConstr} (h₁ : Inv s₁ G)
    (hd₁ : s₁.dirty = false) (hX : InvCore X G) (hXS : SlackOk X G)
    (e2 : X.rootLen = s₁.rootLen) (e3 : X.rootConflict = s₁.rootConflict)
    (htr : X.asg.trail = s₁.asg.trail)
    (hre : ∀ ℓ ∈ s₁.asg.trail, X.asg.reason[ℓ / 2]! = s₁.asg.reason[ℓ / 2]!)
    (hv : s₁.vars.toList <+: X.vars.toList)
    (hrr : ∀ j, (G j).isSome → X.rootReason.get! j = s₁.rootReason.get! j) : Inv X G := by
  have hch := ((h₁.chain hd₁).vars_ext hv h₁.asg.trail_lt).congr htr hre
  exact { hX with
    slack := hXS
    rootLen := fun _ => by rw [e2, htr]; exact h₁.rootLen hd₁
    rr := fun _ k hk => by
      obtain ⟨pc, hpc, -⟩ := hch k hk (Nat.zero_le _)
      have hk' : k < s₁.asg.trail.size := htr ▸ hk
      have htk : X.asg.trail[k] = s₁.asg.trail[k] := by simp [htr]
      rw [hrr _ (by rw [hpc]; rfl), htk, hre _ (by simp)]
      exact h₁.rr hd₁ k hk'
    chain := fun _ => hch
    conflict := fun _ k hk => by
      obtain ⟨pc, hpc, hsl⟩ := h₁.conflict hd₁ k (e3 ▸ hk)
      exact ⟨pc, hpc, by rw [htr, tlits_ext hv h₁.asg.trail_lt]; exact hsl⟩ }

/-- **Removing the negation** after backtracking restores the invariant of the database. -/
private theorem removal_spec {s₁ s₆ : EState} {G : ℕ → Option PBConstr} {neg : PBConstr}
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
    Inv (removeTail (s₆.backtrack s₁.rootLen) ts d s₁.cons.size start res).1 G ∧
    (removeTail (s₆.backtrack s₁.rootLen) ts d s₁.cons.size start res).1.cons = s₁.cons := by
  have hrl₁ := h₁.rootLen hd₁
  obtain ⟨⟨sl7, as7, h7⟩, hI₇, hS₇, ht₇, hre₇⟩ :=
    backtrack_spec hI₆ hS₆ (hrl₁ ▸ he.size_le)
  generalize s₆.backtrack s₁.rootLen = s₇ at h7 hI₇ hS₇ ht₇ hre₇ ⊢
  have ho7 : s₇.occ = s₆.occ := by rw [h7]
  have hc7 : s₇.cons = s₆.cons := by rw [h7]
  choose PA PB hPA using hocc
  have htr : s₇.asg.trail = s₁.asg.trail := by rw [ht₇, hrl₁]; exact he.take_eq
  have hfin : ∀ occ : Array (Array ℕ), occ.size = s₇.occ.size →
      (∀ ℓ : ℕ, occ[ℓ]!.toList = flatL (PA ℓ)) →
      Inv { s₇ with occ := occ, cons := s₇.cons.pop, cpos := s₇.cpos.pop,
                    alive := s₇.alive.set! s₁.cons.size 0, lits := s₇.lits.shrink start,
                    coeffs := s₇.coeffs.shrink start, slack := s₇.slack.pop } G ∧
      s₇.cons.pop = s₁.cons := fun occ hsz hF => by
    obtain ⟨hc, hs⟩ := removeNeg_core (s := s₇) (occ := occ) (PA := PA) (st := start) hI₇ hS₇
      hGi h₁.cons_pos (by rw [hc7, hcons]; simp) (hc7 ▸ hcl)
      (fun j hj => Nat.ne_of_lt (h₁.roots j (by rw [h7, hroots] at hj; exact hj)).1)
      (hc7 ▸ hst) hsz
      (fun ℓ => ⟨hF ℓ, (hPA ℓ).2.1, PB ℓ, ho7 ▸ (hPA ℓ).1, (hPA ℓ).2.2.1⟩)
    refine ⟨Inv.of_root h₁ hd₁ hc hs (by rw [h7]; exact hrl) (by rw [h7]; exact hrc6) htr
      (fun ℓ hℓ => by change s₇.asg.reason[ℓ / 2]! = _; rw [hre₇]; exact he.2 ℓ hℓ)
      (by change s₁.vars.toList <+: s₇.vars.toList; rw [h7]; exact hv)
      (fun j hj => by
        change s₇.rootReason.get! j = s₁.rootReason.get! j
        have := ((h₁.live j).1 hj).1; rw [h7]; exact hrr j (by omega)),
      by rw [hc7, hcons]; simp⟩
  unfold removeTail; simp only [Id.run]; split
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

/-- **The hints of `rup`** keep the invariant, and a reported conflict is a real one. -/
private theorem rupHints_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (neg : PBConstr) :
    Inv (s.rupHints neg).1 G ∧ (s.rupHints neg).1.cons = s.cons ∧
    ∀ {db : List (ℕ × PBConstr)},
      (∀ c pc, G c = some pc → resolve db neg s.cons[c]!.hint = some pc) →
      (s.rupHints neg).2.isSome = true → ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  have h1 := rebuilt_spec h
  unfold EState.rupHints; simp only [Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]
  split
  · rename_i k hk
    obtain ⟨seen, hseen⟩ := analyze_fst s₁ k
    refine ⟨by change Inv (s₁.analyze k).1 G; rw [hseen]; exact { h₁ with },
      by change (s₁.analyze k).1.cons = s₁.cons; rw [hseen], fun hres _ => ?_⟩
    obtain ⟨pc, hpc, hsl⟩ := h₁.conflict hd₁ k hk
    exact rup_of_chain (h₁.chain hd₁) hres hpc hsl
  · rename_i hk
    have hGi := h₁.toInvCore.none_of_size
    have hcp := codes_pushCons_spec h₁.toInvCore h₁.slack neg (fun _ => 0) (fun _ => false) .neg
      (by simp)
    rcases hcd : s₁.codes neg with ⟨s₂, ts⟩
    rw [hcd] at hcp; dsimp only at hcp
    rcases hpc : s₂.pushCons ts neg.degree 0 false .neg with ⟨s₃, i⟩
    rw [hpc] at hcp; dsimp only at hcp
    have hi := hcp.idx; subst hi
    obtain ⟨ho3, -, hrl3, hrc3⟩ := hcp.static
    have hGi' : Function.update G s₁.cons.size (some neg) s₁.cons.size = some neg := by simp
    have hp5 := propagateFresh_spec hcp.core hcp.slack_but hGi' hcp.stored_perm hcp.not_watched
    rcases hpf : s₃.propagateFresh s₁.cons.size with ⟨s₅, cf⟩
    rw [hpf] at hp5; dsimp only at hp5 ⊢
    obtain ⟨hv5, hc5, -, ho5, hr5, hrl5, hrc5⟩ := hp5.static_eq
    have hrem : ∀ (seen' : ByteArray) (res : Option (Array Hint)),
        Inv (removeTail ({ s₅ with seen := seen' }.backtrack s₁.rootLen) ts neg.degree s₁.cons.size
            s₃.cons[s₁.cons.size]!.start res).1 G ∧
          (removeTail ({ s₅ with seen := seen' }.backtrack s₁.rootLen) ts neg.degree s₁.cons.size
            s₃.cons[s₁.cons.size]!.start res).1.cons = s₁.cons := fun seen' res =>
      removal_spec (neg := neg) (res := res) (start := s₃.cons[s₁.cons.size]!.start) h₁ hd₁ hGi
        { hp5.core with } hp5.slack (hcp.asg_ext.trans hp5.ext)
        (by change s₁.vars.toList <+: s₅.vars.toList; rw [hv5]; exact hcp.vars_pre)
        (by change s₅.cons = s₁.cons.push s₅.cons[s₁.cons.size]!; rw [hc5]; exact hcp.cons_push)
        (by change s₅.cons[s₁.cons.size]!.clause = false; rw [hc5]; exact hcp.rec_fields.2.1)
        (by change s₅.cons[s₁.cons.size]!.start = _; rw [hc5])
        (fun j hj => by change s₅.rootReason.get! j = _; rw [hr5, hcp.rr_old j hj])
        (hrl5.trans hrl3) (hrc5.trans hrc3) (ho5.trans ho3) (hcp.occ_split rfl hp5.occ)
        (fun p hp => by
          change p.2 < s₅.occ.size; rw [hp5.core.occ_size, hv5]; exact hcp.terms_lt p hp)
    cases cf with
    | some k =>
      obtain ⟨seen, hseen⟩ := analyze_fst s₅ k
      dsimp only; rw [hseen]
      refine ⟨(hrem seen _).1, (hrem seen _).2, fun hres _ => ?_⟩
      obtain ⟨pc, hpc, hsl⟩ := hp5.confl k rfl
      have hch := ChainFrom.extend_added h₁ hd₁ hGi (hv5 ▸ hcp.vars_pre)
        (hcp.asg_ext.trans hp5.ext)
        (by rw [← congrArg Array.size hcp.trail_eq, hv5]; exact hp5.chain)
      refine rup_of_chain (cons := s₅.cons) hch (fun c pc' hc => ?_) hpc (hv5 ▸ hsl)
      rw [hc5]
      by_cases hci : c = s₁.cons.size
      · subst hci; simp only [hGi', Option.some.injEq] at hc; rw [hcp.rec_fields.2.2, ← hc]; rfl
      · have hG : G c = some pc' := by simpa [Function.update, hci] using hc
        have hlt' := (h₁.live_pos hG).2
        rw [hcp.cons_push, getElem!_push, ite_eq_right (by omega)]; exact hres c pc' hG
    | none =>
      dsimp only
      refine ⟨(hrem s₅.seen none).1, (hrem s₅.seen none).2, fun _ hs => ?_⟩
      change (removeTail (s₅.backtrack s₁.rootLen) ts neg.degree s₁.cons.size
        s₃.cons[s₁.cons.size]!.start none).2.isSome = true at hs
      rw [removeTail_snd] at hs; simp at hs

/-- **Extending an assignment** keeps the invariant. -/
private theorem extend_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (ls : List (Literal ℕ)) :
    Inv (s.extend ls).1 G ∧ (s.extend ls).1.cons = s.cons := by
  have h1 := rebuilt_spec h
  unfold EState.extend; simp only [Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]; split
  · exact ⟨h₁, rfl⟩
  let P (Y : EState) : Prop :=
    InvCore Y G ∧ SlackOk Y G ∧ AsgExt s₁.asg Y.asg ∧ s₁.vars.toList <+: Y.vars.toList ∧
    Y.cons = s₁.cons ∧ Y.rootReason = s₁.rootReason ∧ Y.rootLen = s₁.rootLen ∧
    Y.rootConflict = s₁.rootConflict
  have fin : ∀ Y : EState, P Y →
      Inv (Y.backtrack s₁.rootLen) G ∧ (Y.backtrack s₁.rootLen).cons = s₁.cons :=
    fun Y ⟨hY, hYS, he, hv, e1, e2, e4, e5⟩ => by
      obtain ⟨⟨sl, as, hb⟩, hI, hS, ht, hre⟩ := backtrack_spec hY hYS (h₁.rootLen hd₁ ▸ he.size_le)
      have htr : (Y.backtrack s₁.rootLen).asg.trail = s₁.asg.trail := by
        rw [ht, h₁.rootLen hd₁]; exact he.take_eq
      exact ⟨Inv.of_root h₁ hd₁ hI hS (by rw [hb]; exact e4) (by rw [hb]; exact e5) htr
        (fun ℓ hℓ => by rw [hre]; exact he.2 ℓ hℓ) (by rw [hb]; exact hv)
        (fun j _ => by rw [hb, e2]), by rw [hb]; exact e1⟩
  refine bind_forIn_list_inv (fun st : EState × Bool => P st.1)
    (fun r : EState × Option (Array (Literal ℕ)) => Inv r.1 G ∧ r.1.cons = s₁.cons)
    (init := (s₁, true))
    ⟨h₁.toInvCore, h₁.slack, AsgExt.refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro l - ⟨st, ok⟩ ⟨hI, hS, he, hv, e1, e2, e4, e5⟩
    obtain ⟨hv', hlt, -⟩ := litCode_spec hI hS l
    obtain ⟨ec, -, er, el, ef, -, -⟩ := hv'.static_eq
    have hP : P (st.litCode l).1 :=
      ⟨hv'.core, hv'.slack, he.trans hv'.asg_ext, hv.trans hv'.vars_pre,
        ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
    dsimp only; split
    · rename_i h0
      obtain ⟨ha, hea, -, -⟩ := hv'.core.asg.assign (r := 0) hlt (by simpa [litVal] using h0)
      obtain ⟨hI'', hS''⟩ := InvCore.asg_ext hv'.core hv'.slack ha hea
      exact ⟨hI'', hS'', (he.trans hv'.asg_ext).trans hea, hv.trans hv'.vars_pre,
        ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
    · split <;> exact hP
  · rintro ⟨st, ok⟩ hP
    dsimp only; split
    · obtain ⟨hI, hS, he, hv, e1, e2, e4, e5⟩ := hP
      have hp := propagate_spec hI hS
      obtain ⟨ev, ec, -, -, er, el, ef⟩ := hp.static_eq
      exact fin st.propagate.1 ⟨hp.core, hp.slack, he.trans hp.ext, ev.symm ▸ hv,
        ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
    · exact fin st hP

private theorem empty_getElem! (ℓ : ℕ) : (#[] : Array (Array ℕ))[ℓ]! = #[] := by
  simp only [getElem!_eq, Array.getElem?_empty, Option.getD_none]; rfl

/-- The empty engine satisfies the invariant. -/
private theorem inv_new : Inv ({} : EState) fun _ => none where
  nodup := by simp
  idx_some := by simp
  idx_mem := by simp
  asg := ⟨rfl, rfl, rfl, by simp, by simp, by simp, by simp⟩
  watches_size := rfl
  occ_size := rfl
  qhead_le := le_rfl
  cons_pos := le_rfl
  cpos_size := rfl
  slack_size := rfl
  alive_size := le_rfl
  rr_size := le_rfl
  coeffs_size := rfl
  layout := fun _ _ h2 => by simp at h2; omega
  alive0 := rfl
  live := fun c => by
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro hc
    have : c = 0 := by simpa using hc
    subst this; decide
  rep := by simp
  occ_even := fun ℓ => by change (#[] : Array (Array ℕ))[ℓ]!.size % 2 = 0; rw [empty_getElem!]; rfl
  occ_name := fun ℓ p hp => by
    change p ∈ pairsL (#[] : Array (Array ℕ))[ℓ]!.toList at hp
    rw [empty_getElem!] at hp; simp [pairsL] at hp
  occ_exact := by simp
  watch_name := fun ℓ c hc => by
    change c ∈ (#[] : Array (Array ℕ))[ℓ]! at hc; rw [empty_getElem!] at hc; simp at hc
  watch_count := by simp
  roots := by simp
  slack := fun _ _ hc => by simp at hc
  rootLen := fun _ => rfl
  rr := by simp
  chain := fun _ _ hk => by simp at hk
  conflict := fun _ => ConflOk.none

end Cslib.Logic.PL.VeriPB.Elab

namespace Cslib.Logic.PL.VeriPB.Elab.Engine

open EState

/-- `e` is built from `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations, and `D`
gives the kernel hint and the constraint of each engine index added and not deleted since. -/
inductive Built : Engine → (ℕ → Option (Hint × PBConstr)) → Prop
  /-- The empty engine holds no constraint. -/
  | new : Built Engine.new fun _ => none
  /-- Adding a constraint gives it the returned index. -/
  | add {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (c : PBConstr) (h : Hint) :
      Built e D → Built (e.add c h).1 (Function.update D (e.add c h).2 (some (h, c)))
  /-- Deleting the constraint of an index. -/
  | kill {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (i : ℕ) :
      Built e D → Built (e.kill i) (Function.update D i none)
  /-- The search for the hints of a `rup` step keeps the constraints. -/
  | rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (neg : PBConstr) :
      Built e D → Built (e.rupHints neg).1 D
  /-- Extending an assignment keeps the constraints. -/
  | extend {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (ls : List (Literal ℕ)) :
      Built e D → Built (e.extend ls).1 D

private theorem add_eq' (e : Engine) (c : PBConstr) (h : Hint) :
    e.add c h = (⟨(e.st.add c h).1⟩, (e.st.add c h).2) := by
  unfold Engine.add; rcases e.st.add c h with ⟨s, i⟩; rfl

private theorem rupHints_eq' (e : Engine) (neg : PBConstr) :
    e.rupHints neg = (⟨(e.st.rupHints neg).1⟩, (e.st.rupHints neg).2) := by
  unfold Engine.rupHints; rcases e.st.rupHints neg with ⟨s, i⟩; rfl

private theorem extend_eq' (e : Engine) (ls : List (Literal ℕ)) :
    e.extend ls = (⟨(e.st.extend ls).1⟩, (e.st.extend ls).2) := by
  unfold Engine.extend; rcases e.st.extend ls with ⟨s, i⟩; rfl

/-- The invariant of a built engine, and its constraints. -/
private theorem Built.inv {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D) :
    ∃ G, Inv e.st G ∧ ∀ c, D c = (G c).map fun pc => (e.st.cons[c]!.hint, pc) := by
  induction hB with
  | new => exact ⟨fun _ => none, inv_new, fun _ => rfl⟩
  | @add e D c h _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hi, hI', hcons, hhint⟩ := add_spec hI c h
    refine ⟨Function.update G e.st.cons.size (some c), by rw [add_eq']; exact hI', fun c' => ?_⟩
    rw [add_eq']; dsimp only; rw [hi]
    by_cases hc : c' = e.st.cons.size
    · subst hc; simp [hhint]
    · simp only [Function.update, hc, dite_false]
      rw [hD c']
      cases hg : G c' with
      | none => rfl
      | some pc =>
        have hlt := (hI.live_pos hg).2
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        rw [hcons, getElem!_push, ite_eq_right (by omega)]
  | @kill e D i _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons⟩ := kill_spec hI i
    refine ⟨Function.update G i none, hI', fun c => ?_⟩
    by_cases hc : c = i
    · subst hc; simp
    · simp only [Function.update, hc, dite_false, Engine.kill]; rw [hD c, hcons]
  | @rupHints e D neg _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons, -⟩ := rupHints_spec hI neg
    exact ⟨G, by rw [rupHints_eq']; exact hI', fun c => by
      rw [rupHints_eq']; dsimp only; rw [hcons]; exact hD c⟩
  | @extend e D ls _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons⟩ := extend_spec hI ls
    exact ⟨G, by rw [extend_eq']; exact hI', fun c => by
      rw [extend_eq']; dsimp only; rw [hcons]; exact hD c⟩

/-- **Soundness of the propagation engine.** If the engine `e`, built by its operations with
the constraints `D`, reports a conflict for the negation `neg` (`Engine.rupHints` returns hints),
then some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from
`neg` and the database `db` to a conflict, provided `db` holds each constraint of `D` under its
hint. -/
theorem Built.rupHints_sound {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db neg h = some c)
    (hr : (e.rupHints neg).2.isSome = true) : ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  obtain ⟨G, hI, hD⟩ := hB.inv
  rw [rupHints_eq'] at hr
  refine (rupHints_spec hI neg).2.2 (fun c pc hc => hdb c _ _ ?_) hr
  rw [hD c, hc]; rfl

/-- **A conflict of the engine is a RUP proof**: if the engine reports a conflict for the
negation of `C`, then `C` follows from the database by reverse unit propagation
(`Cslib.Logic.PL.VeriPB.rup`) along some list of hints. -/
theorem Built.rup_of_rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {C : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db C.negate h = some c)
    (hr : (e.rupHints C.negate).2.isSome = true) : ∃ hs, rup db C hs = true :=
  hB.rupHints_sound hdb hr

end Cslib.Logic.PL.VeriPB.Elab.Engine
