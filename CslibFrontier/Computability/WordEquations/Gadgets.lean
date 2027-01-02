/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordEquations.Arithmetic

import CslibFrontier.Foundations.Combinatorics.Words.Power
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Tactic.FinCases

/-!
# Gadgets: regular systems that define relations between lengths

This is Section 6 of [AnthropicCryptoNotes2026WordEquations]. A *gadget* is a system of word
equations whose length constraints may also mention numerical unknowns; it *defines* a relation
`R` between the unknowns when its equations form a strictly regular system and it has a solution
exactly when the unknowns satisfy `R` (`Gadget.Defines`). Gadgets can share unknowns without
sharing word variables, so a conjunction of gadgets is still strictly regular (`Gadget.and`), and
an unknown can be projected away by making it the length of a new variable (`Gadget.project`).
At the end each unknown becomes the length of a variable, and all the equations are concatenated
into one (`Gadget.toEquation`).

Over two distinct letters, regular systems express divisibility (Lemma 6.1, `divides_iff`) and
admissibility (Lemma 6.2, `admissible_iff`: a system over three letters is solved twice over two
letters and the solutions are zipped). So a gadget defines every relation that an arithmetic
system defines (`Arithmetic.definable`), and in particular multiplication
(`definable_product`).

## Main definitions

* `Cslib.WordEquations.Gadget`, `Cslib.WordEquations.Gadget.Defines`: gadgets and the relations
  they define.
* `Cslib.WordEquations.Gadget.and`, `Cslib.WordEquations.Gadget.all`,
  `Cslib.WordEquations.Gadget.on`, `Cslib.WordEquations.Gadget.project`,
  `Cslib.WordEquations.Gadget.linear`: operations on gadgets.
* `Cslib.WordEquations.Gadget.toEquation`: one constrained equation from a gadget, in which the
  unknown `xᵢ` is the length of the variable `X₂ᵢ`.

## Main results

* `Cslib.WordEquations.Gadget.Defines.lengths_toEquation`: the lengths of the variables `X₂ᵢ`
  range over exactly the relation that the gadget defines.
* `Cslib.WordEquations.divides_iff`: Lemma 6.1.
* `Cslib.WordEquations.admissible_iff`: Lemma 6.2.
* `Cslib.WordEquations.definable_product`: over two letters, a gadget defines multiplication.

## References

* [Anthropic, *Word equations with length constraints are undecidable*, note 000192 of
  crypto-notes][AnthropicCryptoNotes2026WordEquations], Section 6
-/

public section

namespace Cslib.WordEquations

open Combinatorics.Words (WordEquation)
open Combinatorics.Words.WordEquation
open Combinatorics.Words (wordPow wordPow_succ wordPow_succ' wordPow_length)

variable {α ι κ : Type}

/-- Word equations, with linear equations in the unknowns (`inl i`) and the lengths of the
variables (`inr n`). -/
structure Gadget (α ι : Type) where
  /-- The word equations. -/
  equations : List (WordEquation (α ⊕ ℕ))
  /-- The linear equations `f = 0` in the unknowns `inl i` and the lengths `inr n = |Xₙ|`. -/
  constraints : List (AffineForm (ι ⊕ ℕ))

namespace Gadget

/-- The substitution `σ` is a solution when the unknowns have the values `ξ`. -/
@[expose] def IsSolution (G : Gadget α ι) (ξ : ι → ℕ) (σ : ℕ → List α) : Prop :=
  (∀ E ∈ G.equations, E.IsSolution (substitute σ)) ∧
    ∀ f ∈ G.constraints, f.eval (Sum.elim ξ fun n => (σ n).length) = 0

/-- The system is strictly regular, and has a solution exactly when the unknowns satisfy `R`. -/
structure Defines (G : Gadget α ι) (R : (ι → ℕ) → Prop) : Prop where
  regular : (concat G.equations).IsStrictlyRegular
  solvable_iff : ∀ ξ, (∃ σ, G.IsSolution ξ σ) ↔ R ξ

/-- Gadgets as pairs of their equations and their constraints. -/
def equivProd (α ι : Type) :
    Gadget α ι ≃ List (WordEquation (α ⊕ ℕ)) × List (AffineForm (ι ⊕ ℕ)) where
  toFun G := (G.equations, G.constraints)
  invFun p := ⟨p.1, p.2⟩

instance [Primcodable α] [Primcodable ι] : Primcodable (Gadget α ι) :=
  Primcodable.ofEquiv _ (equivProd α ι)

section Primrec

variable [Primcodable α] [Primcodable ι]

theorem primrec_equations :
    Primrec (Gadget.equations : Gadget α ι → List (WordEquation (α ⊕ ℕ))) :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivProd α ι))

theorem primrec_constraints :
    Primrec (Gadget.constraints : Gadget α ι → List (AffineForm (ι ⊕ ℕ))) :=
  Primrec.snd.comp (Primrec.of_equiv (e := equivProd α ι))

theorem primrec₂_mk : Primrec₂ (Gadget.mk :
    List (WordEquation (α ⊕ ℕ)) → List (AffineForm (ι ⊕ ℕ)) → Gadget α ι) :=
  (Primrec.of_equiv_symm (e := equivProd α ι)).comp₂ Primrec₂.pair

end Primrec

variable {G G' : Gadget α ι} {R R' : (ι → ℕ) → Prop}

theorem Defines.congr (h : G.Defines R) (iff : ∀ ξ, R ξ ↔ R' ξ) : G.Defines R' :=
  ⟨h.regular, fun ξ => (h.solvable_iff ξ).trans (iff ξ)⟩

/-! ### Copies -/

/-- A copy of `G` in which the variable `n` is called `ρ n`, and the unknown `i` is the unknown
or the length `φ i`. -/
@[expose] def copy (G : Gadget α ι) (φ : ι → κ ⊕ ℕ) (ρ : ℕ → ℕ) : Gadget α κ :=
  ⟨G.equations.map fun E => E.rename ρ,
    G.constraints.map fun f => f.rename (Sum.elim φ fun n => .inr (ρ n))⟩

theorem isSolution_copy {φ : ι → κ ⊕ ℕ} {ρ ξ σ} : (G.copy φ ρ).IsSolution ξ σ ↔
    G.IsSolution (fun i => Sum.elim ξ (fun n => (σ n).length) (φ i)) fun n => σ (ρ n) := by
  have values : (fun s => Sum.elim ξ (fun n => (σ n).length) (Sum.elim φ (fun n => .inr (ρ n)) s))
      = Sum.elim (fun i => Sum.elim ξ (fun n => (σ n).length) (φ i))
        fun n => (σ (ρ n)).length := by
    ext (_ | _) <;> rfl
  simp only [IsSolution, copy, List.forall_mem_map, isSolution_rename, AffineForm.eval_rename,
    values]

theorem Defines.regular_copy (h : G.Defines R) (φ : ι → κ ⊕ ℕ) {ρ : ℕ → ℕ}
    (inj : ∀ m n, ρ m = ρ n → m = n) : (concat (G.copy φ ρ).equations).IsStrictlyRegular := by
  simpa only [copy, concat_map_rename] using h.regular.rename inj

/-- The even and the odd variables can be chosen independently. -/
private theorem exists_interleaving (σ₀ σ₁ : ℕ → List α) :
    ∃ σ : ℕ → List α, (∀ n, σ (2 * n) = σ₀ n) ∧ ∀ n, σ (2 * n + 1) = σ₁ n :=
  ⟨fun n => if n % 2 = 0 then σ₀ (n / 2) else σ₁ (n / 2), by simp,
    fun n => by simp [Nat.mul_add_div]⟩

/-! ### Building gadgets -/

/-- The linear equation `f = 0`. -/
@[expose] def linear (f : AffineForm ι) : Gadget α ι := ⟨[], [f.rename .inl]⟩

theorem defines_linear (f : AffineForm ι) :
    (linear f : Gadget α ι).Defines fun ξ => f.eval ξ = 0 :=
  ⟨⟨.nil, .nil⟩, by simp [IsSolution, linear]⟩

/-- The gadget `G`, applied to the unknowns `φ i`. -/
@[expose] def on (G : Gadget α ι) (φ : ι → κ) : Gadget α κ :=
  G.copy (fun i => .inl (φ i)) fun n => n

theorem Defines.on (h : G.Defines R) (φ : ι → κ) : (G.on φ).Defines fun ξ => R fun i => ξ (φ i) :=
  ⟨h.regular_copy _ fun _ _ => id,
    fun _ => (exists_congr fun _ => isSolution_copy).trans (h.solvable_iff _)⟩

/-- Conjunction. One gadget gets the even variables, and the other the odd ones. -/
@[expose] def and (G G' : Gadget α ι) : Gadget α ι :=
  let even := G.copy .inl fun n => 2 * n
  let odd := G'.copy .inl fun n => 2 * n + 1
  ⟨even.equations ++ odd.equations, even.constraints ++ odd.constraints⟩

theorem isSolution_and {ξ σ} : (G.and G').IsSolution ξ σ ↔
    G.IsSolution ξ (fun n => σ (2 * n)) ∧ G'.IsSolution ξ fun n => σ (2 * n + 1) := by
  refine .trans ?_ ((isSolution_copy (φ := .inl)).and (isSolution_copy (φ := .inl)))
  simp only [IsSolution, Gadget.and, List.forall_mem_append]
  exact and_and_and_comm

theorem Defines.and (h : G.Defines R) (h' : G'.Defines R') :
    (G.and G').Defines fun ξ => R ξ ∧ R' ξ where
  regular := (h.regular_copy .inl (by omega)).append (h'.regular_copy .inl (by omega)) <| by
    simp only [copy, concat_map_rename, vars_rename, List.forall_mem_map]
    omega
  solvable_iff ξ := by
    simp only [isSolution_and, ← h.solvable_iff, ← h'.solvable_iff]
    refine ⟨fun ⟨_, even, odd⟩ => ⟨⟨_, even⟩, _, odd⟩, fun ⟨⟨σ₀, h₀⟩, σ₁, h₁⟩ => ?_⟩
    obtain ⟨σ, even, odd⟩ := exists_interleaving σ₀ σ₁
    exact ⟨σ, by simpa only [even, odd] using ⟨h₀, h₁⟩⟩

/-- The conjunction of a list of gadgets. -/
@[expose] def all (l : List κ) (G : κ → Gadget α ι) : Gadget α ι :=
  l.foldr (fun k rest => (G k).and rest) ⟨[], []⟩

theorem Defines.all {G : κ → Gadget α ι} {R : κ → (ι → ℕ) → Prop} (l : List κ)
    (h : ∀ k, (G k).Defines (R k)) : (all l G).Defines fun ξ => ∀ k ∈ l, R k ξ := by
  induction l with
  | nil => exact ⟨⟨.nil, .nil⟩, by simp [IsSolution, Gadget.all]⟩
  | cons k l ih => exact ((h k).and ih).congr (by simp)

open Encodable (encode)

/-- Existential quantification. The unknown `k` becomes the length of the new variable
`2 * encode k`. -/
@[expose] def project [Encodable κ] (G : Gadget α (ι ⊕ κ)) : Gadget α ι :=
  G.copy (Sum.elim .inl fun k => .inr (2 * encode k)) fun n => 2 * n + 1

theorem Defines.project [Nonempty α] [Encodable κ] {G : Gadget α (ι ⊕ κ)} {R} (h : G.Defines R) :
    G.project.Defines fun ξ => ∃ η, R (Sum.elim ξ η) where
  regular := h.regular_copy _ (by omega)
  solvable_iff ξ := by
    have solution (σ) : G.project.IsSolution ξ σ ↔
        G.IsSolution (Sum.elim ξ fun k => (σ (2 * encode k)).length) fun n => σ (2 * n + 1) :=
      isSolution_copy.trans (iff_of_eq (by congr 1; ext (_ | _) <;> rfl))
    simp only [solution, ← h.solvable_iff]
    refine ⟨fun ⟨_, hσ⟩ => ⟨_, _, hσ⟩, fun ⟨η, τ, hτ⟩ => ?_⟩
    obtain ⟨a⟩ := ‹Nonempty α›
    obtain ⟨σ, even, odd⟩ :=
      exists_interleaving (fun n => .replicate (Function.extend encode η 0 n) a) τ
    exact ⟨σ, by simpa only [even, odd, List.length_replicate,
      Encodable.encode_injective.extend_apply] using hτ⟩

/-! ### One equation -/

/-- One constrained equation from a gadget with unknowns `x₀, x₁, …`. The unknown `xᵢ` becomes
the length of the variable `X₂ᵢ`, and the variable `Xₙ` of the gadget is renamed `X₂ₙ₊₁`. The
equations are concatenated, with length constraints `|Eⱼ| = |Fⱼ|` that keep their parts
aligned. -/
@[expose] def toEquation (G : Gadget α ℕ) : ConstrainedEquation α :=
  let system := G.equations.map fun E => E.rename fun n => 2 * n + 1
  { equation := concat system
    constraints := (system.map fun E => (lengthForm E.lhs).sub (lengthForm E.rhs)) ++
      G.constraints.map fun f => f.rename (Sum.elim (2 * ·) (2 * · + 1)) }

variable {G : Gadget α ℕ} {R : (ℕ → ℕ) → Prop}

theorem Defines.isStrictlyRegular_toEquation (h : G.Defines R) :
    G.toEquation.equation.IsStrictlyRegular := by
  simpa only [toEquation, concat_map_rename] using
    h.regular.rename (by intro m n h; simp only at h; omega)

theorem isSolution_toEquation {σ} : G.toEquation.IsSolution σ ↔
    G.IsSolution (fun i => (σ (2 * i)).length) fun n => σ (2 * n + 1) := by
  have values : (fun s => (σ (Sum.elim (2 * ·) (2 * · + 1) s)).length) =
      Sum.elim (fun i => (σ (2 * i)).length) fun n => (σ (2 * n + 1)).length := by
    ext (_ | _) <;> rfl
  have key := isSolution_concat_iff (σ := σ)
    (system := G.equations.map fun E => E.rename fun n => 2 * n + 1)
  simp only [List.forall_mem_map, isSolution_rename] at key
  simp only [ConstrainedEquation.IsSolution, toEquation, List.forall_mem_append,
    List.forall_mem_map, AffineForm.eval_sub, eval_lengthForm, sub_eq_zero, Int.ofNat_inj,
    AffineForm.eval_rename, values, IsSolution, ← and_assoc, key]

/-- The lengths of the variables `X₂ᵢ` range over exactly the relation that the gadget
defines. -/
theorem Defines.lengths_toEquation [Nonempty α] (h : G.Defines R) (x : ℕ → ℕ) :
    (∃ σ, G.toEquation.IsSolution σ ∧ ∀ i, (σ (2 * i)).length = x i) ↔ R x := by
  simp only [isSolution_toEquation, ← h.solvable_iff]
  refine ⟨fun ⟨σ, hσ, lengths⟩ => ⟨_, funext lengths ▸ hσ⟩, fun ⟨τ, hτ⟩ => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨σ, even, odd⟩ := exists_interleaving (fun i => .replicate (x i) a) τ
  exact ⟨σ, by simpa only [even, odd, List.length_replicate] using hτ, by simp [even]⟩

end Gadget

/-! ### Divisibility -/

section Letters

variable {β : Type} {a b : α}

/-- The word `u z = z v` has period `|u|`, so the first letter of `v` is the letter of `u` in
position `|z| mod |u|`. -/
private theorem letter_of_period {u v z : List α} (h : u ++ z = z ++ v) (pos : 0 < u.length) :
    u[z.length % u.length]? = v[0]? := by
  have period : (u ++ z).HasPeriod u.length := by
    simpa [List.HasPeriod] using ⟨v, h.symm⟩
  rw [← List.getElem?_append_left (Nat.mod_lt _ pos) (l₂ := z),
    period.getElem?_mod _ _ _ (by simpa using pos), h]
  simp [List.getElem?_append_right]

/-- **Lemma 6.1.** A rotation that preserves both `aX` and `bX` fixes the one position where they
differ. -/
theorem divides_iff (ab : a ≠ b) {u v : ℤ} : Divides u v ↔ ∃ X Y Z₁ Z₂ : List α,
    (a :: X ++ Z₁ = Z₁ ++ a :: Y ∧ Z₂ ++ b :: Y = b :: X ++ Z₂) ∧
      X.length = u - 1 ∧ Z₁.length = v ∧ Z₂.length = v := by
  constructor
  · rintro ⟨hu, hv, dvd⟩
    obtain ⟨X, rfl⟩ : ∃ X : List α, u = (X.length + 1 : ℕ) :=
      ⟨.replicate (u - 1).toNat a, by simp; omega⟩
    obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hv
    obtain ⟨q, rfl⟩ := Int.natCast_dvd_natCast.1 dvd
    have comm (u : List α) : u ++ wordPow u q = wordPow u q ++ u :=
      (wordPow_succ' u q).symm.trans (wordPow_succ u q)
    exact ⟨X, X, wordPow (a :: X) q, wordPow (b :: X) q, ⟨comm _, (comm _).symm⟩,
      by simp [wordPow_length, mul_comm]⟩
  · rintro ⟨X, Y, Z₁, Z₂, ⟨h₁, h₂⟩, lX, rfl, l₂⟩
    obtain rfl : u = (X.length + 1 : ℕ) := by omega
    refine ⟨by omega, by omega, Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero ?_)⟩
    have ha : (a :: X)[Z₁.length % (X.length + 1)]? = some a :=
      letter_of_period h₁ (by simp)
    have hb : (b :: X)[Z₂.length % (X.length + 1)]? = some b :=
      letter_of_period h₂.symm (by simp)
    rw [Int.ofNat_inj.1 l₂] at hb
    generalize Z₁.length % (X.length + 1) = t at ha hb ⊢
    cases t with
    | zero => rfl
    | succ t => exact absurd (Option.some.inj (ha.symm.trans hb)) ab

/-! ### Three letters from two -/

variable {c : Fin 3 → α} {c' : Fin 3 → β} {m : ℤ} {P : Triple}

/-- A map of alphabets, applied letter by letter, takes solutions to solutions. -/
private def BorderSystem.map (s : BorderSystem c m P) (f : α → β) :
    BorderSystem (f ∘ c) m P where
  A i := (s.A i).map f
  B i := (s.B i).map f
  L i := (s.L i).map f
  V i := (s.V i).map f
  eq_A i := by simpa using congrArg (List.map f) (s.eq_A i)
  eq_B i := by simpa using congrArg (List.map f) (s.eq_B i)
  length_A := by simpa using s.length_A
  length_B := by simpa using s.length_B
  length_L := by simpa using s.length_L

/-- Two solutions with the same lengths form one solution over pairs of letters. -/
private def BorderSystem.zip (s : BorderSystem c m P) (t : BorderSystem c' m P) :
    BorderSystem (fun i => (c i, c' i)) m P :=
  have hA (i) : (s.A i).length = (t.A i).length :=
    Int.ofNat_inj.1 ((s.length_A i).trans (t.length_A i).symm)
  have hB (i) : (s.B i).length = (t.B i).length :=
    Int.ofNat_inj.1 ((s.length_B i).trans (t.length_B i).symm)
  have hL (i) : (s.L i).length = (t.L i).length :=
    Int.ofNat_inj.1 ((s.length_L i).trans (t.length_L i).symm)
  { A i := (s.A i).zip (t.A i)
    B i := (s.B i).zip (t.B i)
    L i := (s.L i).zip (t.L i)
    V i := (s.V i).zip (t.V i)
    eq_A i := by simpa [List.zip_append, hA, hL] using congrArg₂ List.zip (s.eq_A i) (t.eq_A i)
    eq_B i := by simpa [List.zip_append, hB, hL] using congrArg₂ List.zip (s.eq_B i) (t.eq_B i)
    length_A := by simpa [hA] using t.length_A
    length_B := by simpa [hB] using t.length_B
    length_L := by simpa [hL] using t.length_L }

/-- **Lemma 6.2.** A triple is admissible if and only if the systems `ℰ(a, b, b)` and `ℰ(b, a, b)`
are both solvable. -/
theorem admissible_iff (ab : a ≠ b) : Admissible m P ↔
    1 ≤ m ∧ Nonempty (BorderSystem ![a, b, b] m P) ∧ Nonempty (BorderSystem ![b, a, b] m P) := by
  refine and_congr_right' ⟨fun ⟨_, c, distinct, ⟨s⟩⟩ => ?_,
    fun ⟨⟨s⟩, ⟨t⟩⟩ => ⟨_, _, ?_, ⟨s.zip t⟩⟩⟩
  · have any (letters : Fin 3 → α) : Nonempty (BorderSystem letters m P) :=
      Function.extend_comp distinct letters (fun _ => a) ▸ ⟨s.map _⟩
    exact ⟨any _, any _⟩
  · simp [Function.Injective, Fin.forall_fin_succ, ab, ab.symm]

end Letters

/-! ### The gadgets -/

/-- Some gadget over the alphabet `α` defines the relation `R`. -/
@[expose] def Definable (α : Type) (R : (ι → ℕ) → Prop) : Prop := ∃ G : Gadget α ι, G.Defines R

/-- The system (6.1). -/
private def divisibilitySystem (a b : α) : List (WordEquation (α ⊕ ℕ)) :=
  let X := Sum.inr 0; let Z₁ := Sum.inr 1; let Z₂ := Sum.inr 2; let Y := Sum.inr 3
  [⟨[.inl a, X, Z₁], [Z₁, .inl a, Y]⟩, ⟨[Z₂, .inl b, Y], [.inl b, X, Z₂]⟩]

/-- The system `ℰ(a₀, a₁, a₂)`. -/
private def borderEquations (a : Fin 3 → α) : List (WordEquation (α ⊕ ℕ)) :=
  let A (i : Fin 3) := Sum.inr i.val; let B (i : Fin 3) := Sum.inr (3 + i.val)
  let L (i : Fin 3) := Sum.inr (6 + i.val); let V (i : Fin 3) := Sum.inr (9 + i.val)
  [0, 1, 2].flatMap fun i =>
    [⟨[A i, .inl (a i), V i], [L (i + 1), A (i + 1)]⟩,
      ⟨[L i, B i], [B (i + 1), .inl (a (i + 1)), V (i + 1)]⟩]

private theorem isStrictlyRegular_borderEquations (a : Fin 3 → α) :
    (concat (borderEquations a)).IsStrictlyRegular := by
  change List.Nodup [0, 9, 6, 3, 1, 10, 7, 4, 2, 11, 8, 5] ∧
    List.Perm [0, 9, 6, 3, 1, 10, 7, 4, 2, 11, 8, 5] [7, 1, 4, 10, 8, 2, 5, 11, 6, 0, 3, 9]
  decide

namespace Definable

variable {R R' : (ι → ℕ) → Prop} {m u v : (ι → ℕ) → ℤ} {P : (ι → ℕ) → Triple}

private theorem congr (h : Definable α R) (iff : ∀ ξ, R' ξ ↔ R ξ) : Definable α R' :=
  h.imp fun _ hG => hG.congr fun ξ => (iff ξ).symm

private theorem and : Definable α R → Definable α R' → Definable α fun ξ => R ξ ∧ R' ξ
  | ⟨_, h⟩, ⟨_, h'⟩ => ⟨_, h.and h'⟩

private theorem eq (hu : Affine u) (hv : Affine v) : Definable α fun ξ => u ξ = v ξ :=
  let ⟨f, hf⟩ := hu.sub hv
  ⟨_, (Gadget.defines_linear f).congr fun ξ => by rw [hf, sub_eq_zero]⟩

private theorem project [Nonempty α] {R : (ι → ℕ) → ℕ → Prop}
    (h : Definable α fun ξ : ι ⊕ Unit → ℕ => R (fun i => ξ (.inl i)) (ξ (.inr ()))) :
    Definable α fun ξ => ∃ n, R ξ n :=
  let ⟨_, hG⟩ := h
  ⟨_, hG.project.congr fun _ => ⟨fun ⟨η, h⟩ => ⟨η (), h⟩, fun ⟨n, h⟩ => ⟨fun _ => n, h⟩⟩⟩

/-- A strictly regular system in which the lengths of the first `n` variables are prescribed by
affine forms. -/
private theorem of_system (system : List (WordEquation (α ⊕ ℕ)))
    (regular : (concat system).IsStrictlyRegular) {n : ℕ} (ℓ : (ι → ℕ) → Fin n → ℤ)
    (hℓ : ∀ k, Affine fun ξ => ℓ ξ k) : Definable α fun ξ =>
      ∃ σ, (∀ E ∈ system, E.IsSolution (substitute σ)) ∧ ∀ k : Fin n, (σ k).length = ℓ ξ k := by
  choose f hf using hℓ
  refine ⟨⟨system, (List.finRange n).map fun k : Fin n =>
    .sub (.unknown (.inr k)) ((f k).rename .inl)⟩, regular, ?_⟩
  simp [Gadget.IsSolution, hf, sub_eq_zero]

private theorem divides [Nontrivial α] (hu : Affine u) (hv : Affine v) :
    Definable α fun ξ => Divides (u ξ) (v ξ) := by
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  refine (of_system (divisibilitySystem a b) ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩
    (fun ξ => ![u ξ - 1, v ξ, v ξ]) fun k => ?_).congr fun ξ => (divides_iff ab).trans ?_
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    affine [hu, hv]
  · simp only [List.cons_append, divisibilitySystem, List.mem_cons, List.not_mem_nil, or_false,
      WordEquation.IsSolution, forall_eq_or_imp, substitute_cons_inl, substitute_cons_inr,
      Language.Hom.map_nil, List.append_nil, ↓forallImpEq, forall_const, Nat.succ_eq_add_one,
      Nat.reduceAdd, Fin.forall_fin_succ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Matrix.cons_val_zero, Fin.val_succ, Matrix.cons_val_succ, zero_add, Fin.val_eq_zero,
      Matrix.cons_val_fin_one]
    exact ⟨fun ⟨X, Y, Z₁, Z₂, h⟩ => ⟨([X, Z₁, Z₂].getD · Y), h⟩,
      fun ⟨σ, h⟩ => ⟨_, _, _, _, h⟩⟩

private theorem borderSystem (a : Fin 3 → α) (hm : Affine m) (hP : ∀ i, Affine fun ξ => P ξ i) :
    Definable α fun ξ => Nonempty (BorderSystem a (m ξ) (P ξ)) := by
  let lengths (m : ℤ) (P : Triple) :=
    ![P 0 - m, P 1 - m, P 2 - m, P 0 - m, P 1 - m, P 2 - m, P 1 + P 2, P 2 + P 0, P 0 + P 1]
  refine (of_system (borderEquations a) (isStrictlyRegular_borderEquations a)
    (fun ξ => lengths (m ξ) (P ξ)) fun k => ?_).congr
    fun ξ => ⟨fun ⟨A, B, L, V, eqA, eqB, hA, hB, hL⟩ => ?_, ?_⟩
  · fin_cases k <;>
    simp only [lengths, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    affine [hm, hP _]
  · refine ⟨([A 0, A 1, A 2, B 0, B 1, B 2, L 0, L 1, L 2, V 0, V 1, V 2].getD · []), ?_, ?_⟩
    · simp [borderEquations, WordEquation.IsSolution, eqA, eqB]
    · simp [lengths, Fin.forall_fin_succ, hA, hB, hL]
  · rintro ⟨σ, solves, hσ⟩
    simp only [borderEquations, Fin.isValue, List.flatMap_cons, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, add_zero, zero_add, Nat.one_mod, Nat.reduceAdd, Fin.reduceAdd, Nat.mod_succ,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, WordEquation.IsSolution, forall_eq_or_imp, substitute_cons_inr,
      substitute_cons_inl, Language.Hom.map_nil, ↓forallImpEq, forall_const, Nat.succ_eq_add_one,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Fin.val_succ, Matrix.cons_val_succ,
      Fin.val_eq_zero, Matrix.cons_val_fin_one, lengths] at solves hσ
    refine ⟨fun i => σ i, fun i => σ (3 + i), fun i => σ (6 + i), fun i => σ (9 + i), ?_, ?_, ?_,
      ?_, ?_⟩ <;> simp [Fin.forall_fin_succ, solves, hσ]

private theorem admissible [Nontrivial α] (hm : Affine m) (hP : ∀ i, Affine fun ξ => P ξ i) :
    Definable α fun ξ => Admissible (m ξ) (P ξ) := by
  obtain ⟨a, b, ab⟩ := exists_pair_ne α
  have pos : Definable α fun ξ => 1 ≤ m ξ :=
    (project (R := fun ξ n => 1 + (n : ℤ) = m ξ) (eq (by affine []) (by affine [hm]))).congr
      fun _ => ⟨Int.le.dest, fun ⟨_, _⟩ => by omega⟩
  exact (pos.and ((borderSystem _ hm hP).and (borderSystem _ hm hP))).congr
    fun _ => admissible_iff ab

end Definable

/-- Over at least two letters, a gadget defines whatever an arithmetic system defines. -/
theorem Arithmetic.definable (α : Type) [Nontrivial α] {R : (ι → ℕ) → Prop} (h : Arithmetic R) :
    Definable α R := by
  induction h with
  | eq hf hg => exact .eq hf hg
  | divides hu hv => exact .divides hu hv
  | admissible hm hP => exact .admissible hm hP
  | and _ _ ih ih' => exact ih.and ih'
  | project _ ih => exact .project ih

/-- **A regular system with length constraints can multiply**: over at least two letters, some
gadget defines the relation `ξ₂ = ξ₀ ξ₁`. -/
theorem definable_product (α : Type) [Nontrivial α] :
    Definable α fun ξ : Fin 3 → ℕ => ξ 2 = ξ 0 * ξ 1 :=
  (Arithmetic.product 0 1 2).definable α

end Cslib.WordEquations
