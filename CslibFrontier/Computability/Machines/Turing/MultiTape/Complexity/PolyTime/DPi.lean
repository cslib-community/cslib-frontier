/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Polynomial-time dependent and canonical-order finite table operations

The types of entries may depend on the table index. Each entry has its own encoding; the encoded
words form an ordinary finite table. Construction, fixed-index lookup and update therefore reuse
the existing finite-table calculus without requiring a decoder for any entry encoding.

For canonical-order `Fin count` tables encoded with `encFinFn` and indices encoded with
`encFinEnum (Fin count)`, construction reuses `ComputableInPolyTime.ofFn` directly via the
definitional identity `encFinFn_apply`, and fixed or computed lookups reuse `List.getD_ofFn` and
`finite_cases` without requiring a default inhabitant on the value type.

## Main results

* `prodFn_iff`, `sumFn_iff`, `prodFn_apply`, `sumFn_apply`: construct and read composite tables.
* `prodFn_list`, `sumFn_list`: enumerate composite tables in canonical order.
* `flattenFinFn`, `unflattenFinFn_word`: convert between row-major lists and table words with
  runtime dimensions. `unflattenFinFn_flatten` and `flatten_unflattenFinFn` prove the round trips.
* `Turing.MultiTapeTM.ComputableInPolyTime.dpi`: construct a dependent finite table.
* `Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply`: read a fixed entry.
* `Turing.MultiTapeTM.ComputableInPolyTime.dpi_update`: replace a fixed entry.
* `Turing.MultiTapeTM.ComputableInPolyTime.finVal`,
  `Turing.MultiTapeTM.ComputableInPolyTime.finVal_bin`: read `i.val` from `encFinEnum (Fin count)`
  into unary `encUnary` or binary `encNat`.
* `Turing.MultiTapeTM.ComputableInPolyTime.ofFn_finFn`,
  `Turing.MultiTapeTM.ComputableInPolyTime.finFn`: convert to `List.ofFn` and construct a
  canonical-order `Fin count` table via `ofFn`.
* `Turing.MultiTapeTM.ComputableInPolyTime.finFn_apply`,
  `Turing.MultiTapeTM.ComputableInPolyTime.finFn_apply'`,
  `Turing.MultiTapeTM.ComputableInPolyTime.finFn_update`,
  `Turing.MultiTapeTM.ComputableInPolyTime.finFn_update'`: fixed and computed index access and
  update for `encFinFn`.

## References

Extends the finite-table calculus in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α Index : Type} {Value : Index → Type} [Fintype Index]
    {input : α ↪ List Bool} {enc : ∀ i, Value i ↪ List Bool}

/-- Construct a fixed dependent family, retaining the original input for each entry. -/
@[fun_prop]
theorem dpi {values : α → ∀ i, Value i}
    (hvalues : ∀ i, ComputableInPolyTime (fun a => values a i) input (enc i)) :
    ComputableInPolyTime values input (encDPi enc) :=
  (pi (fun i => (hvalues i).of_enc_eq (encD := encBits)
    (g := fun a => enc i (values a i)) (fun _ => rfl))).of_enc_eq (fun _ => rfl)

/-- Read a fixed dependent-table entry, charging the stored prefix and requiring no default. -/
@[fun_prop]
theorem dpi_apply (enc : ∀ i, Value i ↪ List Bool) (i : Index) :
    ComputableInPolyTime (fun values : ∀ j, Value j => values i)
      (encDPi enc) (enc i) := by
  have htable : ComputableInPolyTime
      (fun values : ∀ j, Value j => fun j => enc j (values j))
      (encDPi enc) (encPi encBits) := of_eq (fun _ => rfl)
  exact ((pi_apply encBits i).comp htable).of_enc_eq (fun _ => rfl)

/-- Update one dependent-table entry while retaining and charging all other entries. -/
@[fun_prop]
theorem dpi_update [DecidableEq Index] {values : α → ∀ i, Value i} {i : Index}
    {value : α → Value i}
    (hvalues : ComputableInPolyTime values input (encDPi enc))
    (hvalue : ComputableInPolyTime value input (enc i)) :
    ComputableInPolyTime (fun a => Function.update (values a) i (value a))
      input (encDPi enc) := by
  apply dpi
  intro j
  by_cases h : j = i
  · subst j
    simpa using hvalue
  · simpa only [Function.update_of_ne h, Function.comp_def] using (dpi_apply enc j).comp hvalues

/-- Reading the underlying natural number `i.val` of `i : Fin count` encoded with
`encFinEnum (Fin count)` is polynomial-time. -/
@[fun_prop]
theorem finVal {count : ℕ} {γ : Type} {encIn : γ ↪ List Bool} {g : γ → Fin count}
    (hg : ComputableInPolyTime g encIn (encFinEnum (Fin count))) :
    ComputableInPolyTime (fun a => (g a).val) encIn encUnary :=
  hg.of_enc_eq fun a => (encFinEnum_fin_apply (g a)).symm

/-- Reading the underlying natural number `i.val` of `i : Fin count` encoded with
`encFinEnum (Fin count)` into binary `encNat` is polynomial-time. -/
@[fun_prop]
theorem finVal_bin {count : ℕ} {γ : Type} {encIn : γ ↪ List Bool} {g : γ → Fin count}
    (hg : ComputableInPolyTime g encIn (encFinEnum (Fin count))) :
    ComputableInPolyTime (fun a => (g a).val) encIn encNat :=
  unary_to_binary.comp (finVal hg)

/-- Converting a canonical-order `Fin count → Value` table encoded with `encFinFn count enc` to
`List.ofFn` is polynomial-time. -/
@[fun_prop]
theorem ofFn_finFn {count : ℕ} {Value γ : Type} {enc : Value ↪ List Bool}
    {encIn : γ ↪ List Bool} {g : γ → Fin count → Value}
    (hg : ComputableInPolyTime g encIn (encFinFn count enc)) :
    ComputableInPolyTime (fun a => List.ofFn (g a)) encIn (encList enc) :=
  hg.of_enc_eq fun _ => rfl

/-- Construct a canonical-order `Fin count → Value` table by computing each entry, retaining the
original input in each computation. Reuses `ComputableInPolyTime.ofFn` followed by the definitional
identity `encFinFn_apply`. -/
@[fun_prop]
theorem finFn {count : ℕ} {Value γ : Type} {enc : Value ↪ List Bool}
    {encIn : γ ↪ List Bool} {values : γ → Fin count → Value}
    (hvalues : ∀ i : Fin count, ComputableInPolyTime (fun a => values a i) encIn enc) :
    ComputableInPolyTime values encIn (encFinFn count enc) :=
  (ofFn hvalues).of_enc_eq fun _ => rfl

/-- Read a fixed entry of a canonical-order `Fin count → Value` table, charging the stored prefix
without requiring a default value. Uses `List.getD_ofFn` on the underlying framed list. -/
@[fun_prop]
theorem finFn_apply {count : ℕ} {Value : Type} (enc : Value ↪ List Bool) (i : Fin count) :
    ComputableInPolyTime (fun values : Fin count → Value => values i)
      (encFinFn count enc) enc := by
  classical
  cases isEmpty_or_nonempty Value with
  | inl hempty =>
    let : IsEmpty (Fin count → Value) := ⟨fun values => isEmptyElim (values i)⟩
    exact of_finite _
  | inr hnonempty =>
    have hlist : ComputableInPolyTime (fun values : Fin count → Value => List.ofFn values)
        (encFinFn count enc) (encList enc) := of_eq (fun _ => rfl)
    simpa only [List.getD_ofFn] using
      listGetDWithInput hlist (const i.val) (Classical.choice hnonempty)

/-- Read a computed index of a canonical-order `Fin count → Value` table, charging the index and
stored entries without requiring a default value. -/
theorem finFn_apply' {count : ℕ} {Value γ : Type} {indexEncoding : Fin count ↪ List Bool}
    {enc : Value ↪ List Bool} {encIn : γ ↪ List Bool}
    {values : γ → Fin count → Value} {index : γ → Fin count}
    (hvalues : ComputableInPolyTime values encIn (encFinFn count enc))
    (hindex : ComputableInPolyTime index encIn indexEncoding) :
    ComputableInPolyTime (fun a => values a (index a)) encIn enc :=
  hindex.finite_cases fun i => (finFn_apply enc i).comp hvalues

/-- Replace a computed entry of a canonical-order `Fin count → Value` table under an arbitrary
finite index encoding `indexEncoding`, retaining the original input in each sub-computation. -/
theorem finFn_update' {count : ℕ} {Value γ : Type}
    {indexEncoding : Fin count ↪ List Bool} {enc : Value ↪ List Bool} {encIn : γ ↪ List Bool}
    {values : γ → Fin count → Value} {index : γ → Fin count} {value : γ → Value}
    (hvalues : ComputableInPolyTime values encIn (encFinFn count enc))
    (hindex : ComputableInPolyTime index encIn indexEncoding)
    (hvalue : ComputableInPolyTime value encIn enc) :
    ComputableInPolyTime (fun a => Function.update (values a) (index a) (value a))
      encIn (encFinFn count enc) :=
  hindex.finite_cases (branch := fun i a => Function.update (values a) i (value a)) fun i =>
    finFn fun j => by
      by_cases h : j = i
      · subst h
        exact hvalue.of_enc_eq fun _ => by simp only [Function.update_self]
      · exact ((finFn_apply enc j).comp hvalues).of_enc_eq fun _ => by
          simp only [Function.comp_apply, Function.update_of_ne h]

/-- Replace a computed entry of a canonical-order `Fin count → Value` table indexed via
`encFinEnum (Fin count)`, retaining the original input in each sub-computation. -/
@[fun_prop]
theorem finFn_update {count : ℕ} {Value γ : Type}
    {enc : Value ↪ List Bool} {encIn : γ ↪ List Bool}
    {values : γ → Fin count → Value} {index : γ → Fin count} {value : γ → Value}
    (hvalues : ComputableInPolyTime values encIn (encFinFn count enc))
    (hindex : ComputableInPolyTime index encIn (encFinEnum (Fin count)))
    (hvalue : ComputableInPolyTime value encIn enc) :
    ComputableInPolyTime (fun a => Function.update (values a) (index a) (value a))
      encIn (encFinFn count enc) :=
  finFn_update' hvalues hindex hvalue

section Tables

variable {ι κ δ γ : Type} {source : γ ↪ List Bool} {e : δ ↪ List Bool}

/-- Construct or read a product table as its curried rows. -/
theorem prodFn_iff {rows : (ι → κ → δ) ↪ List Bool} {f : γ → ι × κ → δ} :
    ComputableInPolyTime f source (encProdFn rows) ↔
      ComputableInPolyTime (fun a => Function.curry (f a)) source rows :=
  ⟨fun h => h.of_enc_eq fun _ => rfl, fun h => h.of_enc_eq fun _ => rfl⟩

/-- Construct a sum table from its branches or recover either branch. -/
theorem sumFn_iff {left : (ι → δ) ↪ List Bool} {right : (κ → δ) ↪ List Bool}
    {f : γ → ι ⊕ κ → δ} :
    ComputableInPolyTime f source (encSumFn left right) ↔
      ComputableInPolyTime (fun a i => f a (.inl i)) source left ∧
      ComputableInPolyTime (fun a j => f a (.inr j)) source right := by
  constructor
  · intro h
    have pair : ComputableInPolyTime (fun a => (f a ∘ Sum.inl, f a ∘ Sum.inr))
        source (encProd left right) := h.of_enc_eq fun _ => rfl
    exact ⟨pair.fst', pair.snd'⟩
  · rintro ⟨hl, hr⟩
    exact (hl.prod hr).of_enc_eq fun _ => rfl

/-- Lookup by a computed pair of indices in a rectangular product table. -/
theorem prodFn_apply {m n : ℕ} {f : γ → Fin m × Fin n → δ}
    {idx : γ → Fin m × Fin n} {ei : (Fin m × Fin n) ↪ List Bool}
    (hf : ComputableInPolyTime f source (encProdFn (encFinFn m (encFinFn n e))))
    (hi : ComputableInPolyTime idx source ei) :
    ComputableInPolyTime (fun a => f a (idx a)) source e :=
  hi.finite_cases fun p => (finFn_apply e p.2).comp
    ((finFn_apply _ p.1).comp (prodFn_iff.mp hf))

/-- Lookup by a computed tagged index in a pair of canonical tables. -/
theorem sumFn_apply {m n : ℕ} {f : γ → Fin m ⊕ Fin n → δ}
    {idx : γ → Fin m ⊕ Fin n} {ei : (Fin m ⊕ Fin n) ↪ List Bool}
    (hf : ComputableInPolyTime f source (encSumFn (encFinFn m e) (encFinFn n e)))
    (hi : ComputableInPolyTime idx source ei) :
    ComputableInPolyTime (fun a => f a (idx a)) source e := by
  apply hi.finite_cases (branch := fun i a => f a i)
  rintro (i | j)
  · exact (finFn_apply e i).comp (sumFn_iff.mp hf).1
  · exact (finFn_apply e j).comp (sumFn_iff.mp hf).2

private theorem rows_eq {m n : ℕ} (e : δ ↪ List Bool) (f : Fin m → Fin n → δ) :
    encFinFn m (encFinFn n e) f =
      encList (encList e) (List.ofFn fun i => List.ofFn (f i)) := by
  rw [encFinFn_apply]
  change _ = encList (encList e) (List.ofFn (List.ofFn ∘ f))
  rw [← List.map_ofFn]
  generalize List.ofFn f = rows
  induction rows with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, encList_cons, encFinFn_apply, ih]

/-- Flatten a table whose dimensions may vary with the input. Only the table word is needed. -/
theorem flattenFinFn {m n : γ → ℕ} {f : (a : γ) → Fin (m a) → Fin (n a) → δ}
    (hf : ComputableInPolyTime (fun a => encFinFn (m a) (encFinFn (n a) e) (f a))
      source encBits) :
    ComputableInPolyTime (fun a => (List.ofFn fun i => List.ofFn (f a i)).flatten)
      source (encList e) := by
  refine (flatten e).comp (g := fun a => List.ofFn fun i => List.ofFn (f a i)) ?_
  exact hf.of_enc_eq fun a => (rows_eq e (f a)).symm

/-- Enumerate a product table with the second coordinate varying fastest. -/
theorem prodFn_list {m n : ℕ} {f : γ → Fin m × Fin n → δ}
    (hf : ComputableInPolyTime f source (encProdFn (encFinFn m (encFinFn n e)))) :
    ComputableInPolyTime (fun a => (List.ofFn fun i : Fin m =>
      List.ofFn fun j : Fin n => f a (i, j)).flatten) source (encList e) :=
  flattenFinFn (m := fun _ => m) (n := fun _ => n) (f := fun a => Function.curry (f a))
    (hf.of_enc_eq fun _ => rfl)

/-- Enumerate both summands in order, omitting the frame between them. -/
theorem sumFn_list {m n : ℕ} {f : γ → Fin m ⊕ Fin n → δ}
    (hf : ComputableInPolyTime f source (encSumFn (encFinFn m e) (encFinFn n e))) :
    ComputableInPolyTime (fun a => List.ofFn (f a ∘ Sum.inl) ++ List.ofFn (f a ∘ Sum.inr))
      source (encList e) :=
  (listAppend e).comp ((ofFn_finFn (sumFn_iff.mp hf).1).prod (ofFn_finFn (sumFn_iff.mp hf).2))

/-- Tabulate a padded rectangular table from a flat list and two computed unary dimensions.
The output is the word of the dependent table, as required by `enc_structure`. -/
theorem unflattenFinFn_word {m n : γ → ℕ} {xs : γ → List δ}
    (hm : ComputableInPolyTime m source encUnary)
    (hn : ComputableInPolyTime n source encUnary)
    (hx : ComputableInPolyTime xs source (encList e)) (fallback : δ) :
    ComputableInPolyTime (fun a => encFinFn (m a) (encFinFn (n a) e)
      (unflattenFinFn (m a) (n a) (xs a) fallback)) source encBits := by
  let cell (a : γ) (i j : ℕ) := (xs a).getD (i * n a + j) fallback
  have hrow := fst source encUnary
  have hcol := fst (encProd source encUnary) encUnary
  have hc := listGetDWithInput ((hx.comp hrow).comp hcol)
    (unary_add' ((unary_mul' (snd source encUnary) (hn.comp hrow)).comp hcol)
      (snd _ encUnary)) fallback
  have hr := listTabulate (g := fun p : γ × ℕ => cell p.1 p.2) (hn.comp hrow) hc
  have ht := listTabulate (g := fun a i => (List.range (n a)).map (cell a i)) hm hr
  apply ht.of_enc_eq
  intro a
  simp only [encBits_apply, rows_eq, List.map_range_eq_ofFn]
  rfl

end Tables

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeTM

/-- Reading back a flattened grid recovers every cell, independently of the padding value. -/
theorem unflattenFinFn_flatten {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) (d : α) :
    unflattenFinFn m n (List.ofFn fun i => List.ofFn (f i)).flatten d = f := by
  funext i j
  simpa only [unflattenFinFn, List.ofFn_eq_map, List.flatMap_def] using
    List.getD_flatMap_ofFn f d i j

/-- On a list of the specified size, reconstruction neither pads nor discards cells. -/
theorem flatten_unflattenFinFn {α : Type} {m n : ℕ} {xs : List α} (d : α)
    (h : xs.length = m * n) :
    (List.ofFn fun i => List.ofFn (unflattenFinFn m n xs d i)).flatten = xs := by
  have eq := List.ofFn_getD_eq_of_length d h
  rw [List.ofFn_mul] at eq
  exact eq

end Turing.MultiTapeTM
