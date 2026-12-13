/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TimeLayer.Fin

/-!
# Bounded-degree paired-port matrix representations

A `Matrix.PairedPorts M dOut dIn` structure equips a matrix `M : Matrix V V R` with explicit
outgoing ports `Fin dOut` at each row, incoming ports `Fin dIn` at each column, and outgoing port
weights such that:

* outgoing and incoming ports invert one another
  (`outPort u p = some (v, q) ↔ inPort v q = some (u, p)`),
* distinct outgoing ports from a source `u` target distinct vertices (`outPort_target_injective`),
* inactive ports carry weight `0` while active ports carry `M u v`, and
* every nonzero matrix entry `M u v ≠ 0` appears on an outgoing port.

Inactive or zero-weighted active ports are permitted so the representation works uniformly over
arbitrary rings without characteristic assumptions while still determining every matrix entry,
matrix-vector product, and transpose-matrix-vector product as a finite sum over local ports.

## Main definitions

* `Matrix.PairedPorts`: bounded-degree paired-port representation of a matrix.
* `Matrix.PairedPorts.inWeight`: incoming port weight induced by `inPort` and `outWeight`.
* `Matrix.PairedPorts.transpose`: dual paired-port structure on `Mᵀ`.
* `Matrix.PairedPorts.ofLists`: paired ports built from nodup outgoing and incoming lists.
* `Matrix.PairedPorts.finTimeLayer`: lifting paired ports from `P` to `Matrix.finTimeLayer T P`.

## Main results

* `Matrix.PairedPorts.inPort_source_injective`: distinct incoming ports at `v` have distinct
  sources.
* `Matrix.PairedPorts.entry_eq_sum_outPort`: each entry `M u v` is the sum over outgoing ports.
* `Matrix.PairedPorts.mulVec_apply_eq_sum_outPort`,
  `Matrix.PairedPorts.transpose_mulVec_apply_eq_sum_inPort`: local port formulas for `M *ᵥ x` and
  `Mᵀ *ᵥ x`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 2, Lemma 2.1 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Matrix

/-- Directed bounded-degree paired-port representation of `M : Matrix V V R`. -/
structure PairedPorts {V R : Type*} [Zero R] (M : Matrix V V R) (dOut dIn : ℕ) where
  /-- Outgoing port map sending `(u, p)` to `some (v, q)` or `none` when inactive. -/
  outPort : V → Fin dOut → Option (V × Fin dIn)
  /-- Incoming port map sending `(v, q)` to `some (u, p)` or `none` when inactive. -/
  inPort : V → Fin dIn → Option (V × Fin dOut)
  /-- Weight carried by outgoing port `(u, p)`. -/
  outWeight : V → Fin dOut → R
  /-- Outgoing and incoming ports are exact mutual inverses. -/
  outPort_eq_some_iff : ∀ u p v q, outPort u p = some (v, q) ↔ inPort v q = some (u, p)
  /-- Distinct outgoing ports from the same source target distinct vertices. -/
  outPort_target_injective :
    ∀ u {p₁ p₂ v q₁ q₂}, outPort u p₁ = some (v, q₁) → outPort u p₂ = some (v, q₂) → p₁ = p₂
  /-- Inactive outgoing ports carry zero weight. -/
  outWeight_eq_zero_of_none : ∀ u p, outPort u p = none → outWeight u p = 0
  /-- Every active outgoing port carries the matrix entry `M u v`. -/
  outWeight_eq_entry : ∀ {u p v q}, outPort u p = some (v, q) → outWeight u p = M u v
  /-- Every nonzero matrix entry is realized by an active outgoing port. -/
  exists_outPort_of_ne_zero : ∀ {u v}, M u v ≠ 0 → ∃ p q, outPort u p = some (v, q)

namespace PairedPorts

section Basic

variable {V R : Type*} [Zero R] {M : Matrix V V R} {dOut dIn : ℕ}

/-- Incoming-to-outgoing direction of mutual port inversion. -/
theorem inPort_eq_some_iff (hp : PairedPorts M dOut dIn) (v : V) (q : Fin dIn)
    (u : V) (p : Fin dOut) :
    hp.inPort v q = some (u, p) ↔ hp.outPort u p = some (v, q) :=
  (hp.outPort_eq_some_iff u p v q).symm

/-- Distinct incoming ports at the same target vertex originate from distinct source vertices. -/
theorem inPort_source_injective (hp : PairedPorts M dOut dIn) (v : V)
    {q₁ q₂ : Fin dIn} {u : V} {p₁ p₂ : Fin dOut}
    (h₁ : hp.inPort v q₁ = some (u, p₁)) (h₂ : hp.inPort v q₂ = some (u, p₂)) : q₁ = q₂ := by
  have h₁' := (hp.outPort_eq_some_iff u p₁ v q₁).mpr h₁
  have h₂' := (hp.outPort_eq_some_iff u p₂ v q₂).mpr h₂
  cases hp.outPort_target_injective u h₁' h₂'
  exact (Prod.mk.inj (Option.some.inj (h₁'.symm.trans h₂'))).2

/-- Every nonzero matrix entry is realized by an active incoming port. -/
theorem exists_inPort_of_ne_zero (hp : PairedPorts M dOut dIn) {u v : V} (h : M u v ≠ 0) :
    ∃ q p, hp.inPort v q = some (u, p) := by
  obtain ⟨p, q, hpq⟩ := hp.exists_outPort_of_ne_zero h
  exact ⟨q, p, (hp.outPort_eq_some_iff u p v q).mp hpq⟩

/-- Weight carried by incoming port `(v, q)`, defined via the paired outgoing port. -/
@[expose] def inWeight (hp : PairedPorts M dOut dIn) (v : V) (q : Fin dIn) : R :=
  match hp.inPort v q with
  | none => 0
  | some (u, p) => hp.outWeight u p

/-- Inactive incoming ports carry zero weight. -/
theorem inWeight_eq_zero_of_none (hp : PairedPorts M dOut dIn) (v : V) (q : Fin dIn)
    (h : hp.inPort v q = none) : hp.inWeight v q = 0 := by
  simp [inWeight, h]

/-- An active incoming port carries the same weight as its paired outgoing port. -/
theorem inWeight_eq_outWeight (hp : PairedPorts M dOut dIn) {v : V} {q : Fin dIn}
    {u : V} {p : Fin dOut} (h : hp.inPort v q = some (u, p)) :
    hp.inWeight v q = hp.outWeight u p := by
  simp [inWeight, h]

/-- Every active incoming port carries the matrix entry `M u v`. -/
theorem inWeight_eq_entry (hp : PairedPorts M dOut dIn) {v : V} {q : Fin dIn}
    {u : V} {p : Fin dOut} (h : hp.inPort v q = some (u, p)) :
    hp.inWeight v q = M u v := by
  rw [hp.inWeight_eq_outWeight h]
  exact hp.outWeight_eq_entry ((hp.outPort_eq_some_iff u p v q).mpr h)

/-- Dual paired-port representation of the transpose matrix `Mᵀ`, swapping outgoing and incoming
ports. -/
@[expose] def transpose (hp : PairedPorts M dOut dIn) : PairedPorts Mᵀ dIn dOut where
  outPort := hp.inPort
  inPort := hp.outPort
  outWeight := hp.inWeight
  outPort_eq_some_iff u q v p := (hp.outPort_eq_some_iff v p u q).symm
  outPort_target_injective := hp.inPort_source_injective
  outWeight_eq_zero_of_none := hp.inWeight_eq_zero_of_none
  outWeight_eq_entry h := hp.inWeight_eq_entry h
  exists_outPort_of_ne_zero h := hp.exists_inPort_of_ne_zero h

@[simp]
theorem transpose_outPort (hp : PairedPorts M dOut dIn) : hp.transpose.outPort = hp.inPort := rfl

@[simp]
theorem transpose_inPort (hp : PairedPorts M dOut dIn) : hp.transpose.inPort = hp.outPort := rfl

@[simp]
theorem transpose_outWeight (hp : PairedPorts M dOut dIn) :
    hp.transpose.outWeight = hp.inWeight := rfl

end Basic

section Algebra

/-- Every matrix entry `M u v` is the sum of `outWeight u p` over outgoing ports targeting `v`. -/
theorem entry_eq_sum_outPort {V R : Type*} [DecidableEq V] [AddCommMonoid R]
    {M : Matrix V V R} {dOut dIn : ℕ} (hp : PairedPorts M dOut dIn) (u v : V) :
    M u v = ∑ p : Fin dOut,
      match hp.outPort u p with
      | none => (0 : R)
      | some (w, _) => if w = v then hp.outWeight u p else 0 := by
  by_cases hex : ∃ p q, hp.outPort u p = some (v, q)
  · obtain ⟨p₀, q₀, hp₀⟩ := hex
    rw [eq_comm, Fintype.sum_eq_single p₀ fun p hp_ne => ?_]
    · simp [hp₀, hp.outWeight_eq_entry hp₀]
    · rcases h : hp.outPort u p with _ | ⟨w, q⟩
      · rfl
      · exact ite_eq_right fun (hw : w = v) => hp_ne (hp.outPort_target_injective u (hw ▸ h) hp₀)
  · rw [not_ne_iff.mp (mt hp.exists_outPort_of_ne_zero hex), eq_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases h : hp.outPort u p with _ | ⟨w, q⟩
    · rfl
    · exact ite_eq_right fun (hw : w = v) => hex ⟨p, q, hw ▸ h⟩

/-- Every matrix entry `M u v` is the sum of `inWeight v q` over incoming ports originating at
`u`. -/
theorem entry_eq_sum_inPort {V R : Type*} [DecidableEq V] [AddCommMonoid R]
    {M : Matrix V V R} {dOut dIn : ℕ} (hp : PairedPorts M dOut dIn) (u v : V) :
    M u v = ∑ q : Fin dIn,
      match hp.inPort v q with
      | none => (0 : R)
      | some (w, _) => if w = u then hp.inWeight v q else 0 :=
  hp.transpose.entry_eq_sum_outPort v u

/-- Local outgoing-port formula for `(M *ᵥ x) u`. -/
theorem mulVec_apply_eq_sum_outPort {V R : Type*} [Fintype V] [NonAssocSemiring R]
    {M : Matrix V V R} {dOut dIn : ℕ} (hp : PairedPorts M dOut dIn) (x : V → R) (u : V) :
    (M *ᵥ x) u = ∑ p : Fin dOut,
      match hp.outPort u p with
      | none => (0 : R)
      | some (v, _) => hp.outWeight u p * x v := by
  classical
  change (∑ v : V, M u v * x v) = _
  simp_rw [hp.entry_eq_sum_outPort u, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases hp.outPort u p with _ | ⟨v, q⟩ <;> simp [ite_mul]

/-- Local incoming-port formula for `(Mᵀ *ᵥ x) v` in terms of `inWeight`. -/
theorem transpose_mulVec_apply_eq_sum_inPort {V R : Type*} [Fintype V] [NonAssocSemiring R]
    {M : Matrix V V R} {dOut dIn : ℕ} (hp : PairedPorts M dOut dIn) (x : V → R) (v : V) :
    (Mᵀ *ᵥ x) v = ∑ q : Fin dIn,
      match hp.inPort v q with
      | none => (0 : R)
      | some (u, _) => hp.inWeight v q * x u :=
  hp.transpose.mulVec_apply_eq_sum_outPort x v

/-- Local incoming-port formula for `(Mᵀ *ᵥ x) v` in terms of `outWeight` at the paired source
port. -/
theorem transpose_mulVec_apply_eq_sum_inPort_outWeight {V R : Type*} [Fintype V]
    [NonAssocSemiring R] {M : Matrix V V R} {dOut dIn : ℕ} (hp : PairedPorts M dOut dIn)
    (x : V → R) (v : V) :
    (Mᵀ *ᵥ x) v = ∑ q : Fin dIn,
      match hp.inPort v q with
      | none => (0 : R)
      | some (u, p) => hp.outWeight u p * x u := by
  rw [hp.transpose_mulVec_apply_eq_sum_inPort]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases h : hp.inPort v q with _ | ⟨u, p⟩ <;> simp [inWeight, h]

end Algebra

section OfLists

variable {V R : Type*} [DecidableEq V] [Zero R]

/-- Lookup helper pairing the `idx`-th element `v` of `targets u` with the index of `u` in
`other v`, returning `none` if out of bounds. -/
@[expose] def listPortLookup {dOther : ℕ} (targets : V → List V) (other : V → List V)
    (u : V) (idx : ℕ) : Option (V × Fin dOther) :=
  match (targets u)[idx]? with
  | none => none
  | some v =>
    if hq : (other v).idxOf u < dOther then
      some (v, ⟨(other v).idxOf u, hq⟩)
    else
      none

private theorem listPortLookup_eq_some_iff {dOther : ℕ} {targets other : V → List V}
    (hother_len : ∀ v, (other v).length ≤ dOther)
    (hmem : ∀ u v, v ∈ targets u → u ∈ other v)
    (u : V) (idx : ℕ) (v : V) (q : Fin dOther) :
    listPortLookup targets other u idx = some (v, q) ↔
      (targets u)[idx]? = some v ∧ q.val = (other v).idxOf u := by
  unfold listPortLookup
  rcases hg : (targets u)[idx]? with _ | w
  · simp
  · have hq := (List.idxOf_lt_length_of_mem (hmem u w (List.mem_of_getElem? hg))).trans_le
      (hother_len w)
    simp only [dite_eq_left hq, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
    grind

private theorem listPortLookup_eq_none_iff {dOther : ℕ} {targets other : V → List V}
    (hother_len : ∀ v, (other v).length ≤ dOther)
    (hmem : ∀ u v, v ∈ targets u → u ∈ other v)
    (u : V) (idx : ℕ) :
    listPortLookup (dOther := dOther) targets other u idx = none ↔ (targets u)[idx]? = none := by
  unfold listPortLookup
  rcases hg : (targets u)[idx]? with _ | w
  · simp
  · have hq := (List.idxOf_lt_length_of_mem (hmem u w (List.mem_of_getElem? hg))).trans_le
      (hother_len w)
    simp [dite_eq_left hq]

section OfListsAPI

variable (M : Matrix V V R) (dOut dIn : ℕ)
  (outTargets : V → List V) (inSources : V → List V)
  (hout_nodup : ∀ u, (outTargets u).Nodup)
  (hin_nodup : ∀ v, (inSources v).Nodup)
  (hout_len : ∀ u, (outTargets u).length ≤ dOut)
  (hin_len : ∀ v, (inSources v).length ≤ dIn)
  (hmem_iff : ∀ u v, v ∈ outTargets u ↔ u ∈ inSources v)
  (hne_zero : ∀ {u v}, M u v ≠ 0 → v ∈ outTargets u)

/-- Construct a `PairedPorts` structure from duplicate-free bounded outgoing and incoming neighbor
lists satisfying `v ∈ outTargets u ↔ u ∈ inSources v` and covering all nonzero entries of `M`. -/
@[expose] def ofLists : PairedPorts M dOut dIn where
  outPort u p := listPortLookup outTargets inSources u p.val
  inPort v q := listPortLookup inSources outTargets v q.val
  outWeight u p :=
    match (outTargets u)[p.val]? with
    | none => 0
    | some v => M u v
  outPort_eq_some_iff u p v q := by
    rw [listPortLookup_eq_some_iff hin_len (fun a b => (hmem_iff a b).mp),
      listPortLookup_eq_some_iff hout_len (fun a b => (hmem_iff b a).mpr)]
    refine ⟨fun ⟨h, hq⟩ => ?_, fun ⟨h, hp⟩ => ?_⟩
    · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hq ▸ List.getElem?_idxOf ((hmem_iff ..).mp (List.getElem_mem hlt)),
        ((hout_nodup u).idxOf_getElem p.val hlt).symm⟩
    · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hp ▸ List.getElem?_idxOf ((hmem_iff ..).mpr (List.getElem_mem hlt)),
        ((hin_nodup v).idxOf_getElem q.val hlt).symm⟩
  outPort_target_injective u {p₁ p₂ v q₁ q₂} h₁ h₂ := by
    have hout := listPortLookup_eq_some_iff hin_len fun a b => (hmem_iff a b).mp
    obtain ⟨_, he₁⟩ := List.getElem?_eq_some_iff.mp ((hout u p₁.val v q₁).mp h₁).1
    obtain ⟨_, he₂⟩ := List.getElem?_eq_some_iff.mp ((hout u p₂.val v q₂).mp h₂).1
    exact Fin.ext ((hout_nodup u).getElem_inj_iff.mp (he₁.trans he₂.symm))
  outWeight_eq_zero_of_none u p h := by
    rw [(listPortLookup_eq_none_iff hin_len (fun a b => (hmem_iff a b).mp) u p.val).mp h]
  outWeight_eq_entry {u p v q} h := by
    rw [((listPortLookup_eq_some_iff hin_len (fun a b => (hmem_iff a b).mp) u p.val v q).mp h).1]
  exists_outPort_of_ne_zero {u v} hne := by
    have hv := hne_zero hne
    refine ⟨⟨(outTargets u).idxOf v, (List.idxOf_lt_length_of_mem hv).trans_le (hout_len u)⟩,
      ⟨(inSources v).idxOf u,
        (List.idxOf_lt_length_of_mem ((hmem_iff u v).mp hv)).trans_le (hin_len v)⟩,
      (listPortLookup_eq_some_iff hin_len (fun a b => (hmem_iff a b).mp) ..).mpr
        ⟨List.getElem?_idxOf hv, rfl⟩⟩

/-- Characterization of `(ofLists ...).outPort u p = some (v, q)`. -/
theorem ofLists_outPort_eq_some_iff (u : V) (p : Fin dOut) (v : V) (q : Fin dIn) :
    (ofLists M dOut dIn outTargets inSources hout_nodup hin_nodup hout_len hin_len hmem_iff
      hne_zero).outPort u p = some (v, q) ↔
      (outTargets u)[p.val]? = some v ∧ q.val = (inSources v).idxOf u :=
  listPortLookup_eq_some_iff hin_len (fun a b => (hmem_iff a b).mp) u p.val v q

/-- Characterization of `(ofLists ...).outPort u p = none`. -/
theorem ofLists_outPort_eq_none_iff (u : V) (p : Fin dOut) :
    (ofLists M dOut dIn outTargets inSources hout_nodup hin_nodup hout_len hin_len hmem_iff
      hne_zero).outPort u p = none ↔ (outTargets u)[p.val]? = none :=
  listPortLookup_eq_none_iff hin_len (fun a b => (hmem_iff a b).mp) u p.val

/-- Characterization of `(ofLists ...).inPort v q = some (u, p)`. -/
theorem ofLists_inPort_eq_some_iff (v : V) (q : Fin dIn) (u : V) (p : Fin dOut) :
    (ofLists M dOut dIn outTargets inSources hout_nodup hin_nodup hout_len hin_len hmem_iff
      hne_zero).inPort v q = some (u, p) ↔
      (inSources v)[q.val]? = some u ∧ p.val = (outTargets u).idxOf v :=
  listPortLookup_eq_some_iff hout_len (fun a b => (hmem_iff b a).mpr) v q.val u p

/-- Characterization of `(ofLists ...).inPort v q = none`. -/
theorem ofLists_inPort_eq_none_iff (v : V) (q : Fin dIn) :
    (ofLists M dOut dIn outTargets inSources hout_nodup hin_nodup hout_len hin_len hmem_iff
      hne_zero).inPort v q = none ↔ (inSources v)[q.val]? = none :=
  listPortLookup_eq_none_iff hout_len (fun a b => (hmem_iff b a).mpr) v q.val

/-- Explicit value of `(ofLists ...).outWeight u p`. -/
theorem ofLists_outWeight_apply (u : V) (p : Fin dOut) :
    (ofLists M dOut dIn outTargets inSources hout_nodup hin_nodup hout_len hin_len hmem_iff
      hne_zero).outWeight u p =
      match (outTargets u)[p.val]? with
      | none => 0
      | some v => M u v := rfl

end OfListsAPI

end OfLists

section FinTimeLayer

variable {n : ℕ} {R : Type*} [Zero R] {P : Matrix (Fin n) (Fin n) R} {dOut dIn : ℕ}

private theorem eq_symm_toLex_iff {T n : ℕ} {b : Fin ((T + 1) * n)}
    {i : Fin (T + 1)} {v : Fin n} :
    b = (timeLayerEquiv T n).symm (toLex (i, v)) ↔ b.val / n = i.val ∧ b.modNat = v := by
  rw [Equiv.eq_symm_apply, timeLayerEquiv_apply, toLex.injective.eq_iff, Prod.mk.injEq, Fin.ext_iff]
  rfl

private theorem shiftPort_eq_some_iff {T n d : ℕ} {Q : Prop} [Decidable Q]
    {k : ℕ} {hk : Q → k < T + 1} {opt : Option (Fin n × Fin d)}
    {b : Fin ((T + 1) * n)} {q : Fin d} :
    (if h : Q then
      opt.map fun vq => ((timeLayerEquiv T n).symm (toLex (⟨k, hk h⟩, vq.1)), vq.2)
    else none) = some (b, q) ↔
      Q ∧ b.val / n = k ∧ opt = some (b.modNat, q) := by
  split_ifs with h
  · rcases opt with _ | ⟨v, q'⟩
    · simp [h]
    · simp only [h, true_and, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        eq_comm (b := b), eq_symm_toLex_iff]
      tauto
  · simp [h]

private theorem shiftPort_map_val {T n d : ℕ} {Q : Prop} [Decidable Q]
    {k : ℕ} {hk : Q → k < T + 1} {opt : Option (Fin n × Fin d)} :
    (if h : Q then
      opt.map fun vq => ((timeLayerEquiv T n).symm (toLex (⟨k, hk h⟩, vq.1)), vq.2)
    else none).map (fun bq => (bq.1.val, bq.2)) =
      if Q then
        match opt with
        | none => none
        | some (v, q) => some (k * n + v.val, q)
      else none := by
  split_ifs with h
  · rcases opt with _ | ⟨v, q⟩
    · rfl
    · simp [timeLayerEquiv, Nat.mul_comm, Nat.add_comm]
  · rfl

/-- Lift a paired-port structure on `P : Matrix (Fin n) (Fin n) R` to the consecutive-index
time-layered matrix `Matrix.finTimeLayer T P` on `Fin ((T + 1) * n)`, preserving port degrees
`dOut` and `dIn`. -/
@[expose] def finTimeLayer (hp : PairedPorts P dOut dIn) (T : ℕ) :
    PairedPorts (Matrix.finTimeLayer T P) dOut dIn where
  outPort a p :=
    if h : a.val / n < T then
      (hp.outPort a.modNat p).map fun vq =>
        ((timeLayerEquiv T n).symm (toLex (⟨a.val / n + 1, Nat.succ_lt_succ h⟩, vq.1)), vq.2)
    else none
  inPort b q :=
    if _ : 0 < b.val / n then
      (hp.inPort b.modNat q).map fun up =>
        ((timeLayerEquiv T n).symm
          (toLex (⟨b.val / n - 1, (Nat.sub_le _ _).trans_lt b.divNat.isLt⟩, up.1)), up.2)
    else none
  outWeight a p :=
    if a.val / n < T then hp.outWeight a.modNat p else 0
  outPort_eq_some_iff a p b q := by
    rw [shiftPort_eq_some_iff, shiftPort_eq_some_iff]
    have : b.val / n < T + 1 := b.divNat.isLt
    exact ⟨fun ⟨_, hdiv, hbase⟩ =>
      ⟨hdiv ▸ Nat.succ_pos _, hdiv ▸ (Nat.add_sub_cancel _ 1).symm,
        (hp.outPort_eq_some_iff ..).mp hbase⟩,
      fun ⟨hb, hdiv, hbase⟩ => ⟨by omega, by omega, (hp.outPort_eq_some_iff ..).mpr hbase⟩⟩
  outPort_target_injective a {p₁ p₂ b q₁ q₂} h₁ h₂ := by
    rw [shiftPort_eq_some_iff] at h₁ h₂
    exact hp.outPort_target_injective a.modNat h₁.2.2 h₂.2.2
  outWeight_eq_zero_of_none a p h := by
    split_ifs with ha
    · rw [dite_eq_left ha, Option.map_eq_none_iff] at h
      exact hp.outWeight_eq_zero_of_none a.modNat p h
    · rfl
  outWeight_eq_entry {a p b q} h := by
    obtain ⟨ha, hdiv, hbase⟩ := shiftPort_eq_some_iff.mp h
    rw [ite_eq_left ha, Matrix.finTimeLayer_apply, ite_eq_left hdiv.symm]
    exact hp.outWeight_eq_entry hbase
  exists_outPort_of_ne_zero {a b} hne := by
    rw [Matrix.finTimeLayer_apply] at hne
    split_ifs at hne with hclock
    · obtain ⟨p, q, hpq⟩ := hp.exists_outPort_of_ne_zero hne
      have : b.val / n < T + 1 := b.divNat.isLt
      exact ⟨p, q, shiftPort_eq_some_iff.mpr ⟨by omega, hclock.symm, hpq⟩⟩
    · exact absurd rfl hne

/-- Explicit arithmetic value of `(hp.finTimeLayer T).outPort a p` on natural-number components. -/
theorem finTimeLayer_outPort_val (hp : PairedPorts P dOut dIn) (T : ℕ)
    (a : Fin ((T + 1) * n)) (p : Fin dOut) :
    ((hp.finTimeLayer T).outPort a p).map (fun bq => (bq.1.val, bq.2)) =
      if a.val / n < T then
        match hp.outPort a.modNat p with
        | none => none
        | some (v, q) => some ((a.val / n + 1) * n + v.val, q)
      else none :=
  shiftPort_map_val

/-- Explicit arithmetic value of `(hp.finTimeLayer T).inPort b q` on natural-number components. -/
theorem finTimeLayer_inPort_val (hp : PairedPorts P dOut dIn) (T : ℕ)
    (b : Fin ((T + 1) * n)) (q : Fin dIn) :
    ((hp.finTimeLayer T).inPort b q).map (fun up => (up.1.val, up.2)) =
      if 0 < b.val / n then
        match hp.inPort b.modNat q with
        | none => none
        | some (u, p) => some ((b.val / n - 1) * n + u.val, p)
      else none :=
  shiftPort_map_val

/-- Explicit value of `(hp.finTimeLayer T).outWeight a p`. -/
theorem finTimeLayer_outWeight_apply (hp : PairedPorts P dOut dIn) (T : ℕ)
    (a : Fin ((T + 1) * n)) (p : Fin dOut) :
    (hp.finTimeLayer T).outWeight a p =
      if a.val / n < T then hp.outWeight a.modNat p else 0 := rfl

end FinTimeLayer

end PairedPorts

end Matrix
