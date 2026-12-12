/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Prediction.Shift
public import Cslib.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

/-!
# A Boolean circuit for the signed register

The predictor is evaluated once and its outputs remain available through every stage.
For each block a row computes the validity bits for capacities zero through `d` and the
`d` payloads. Each new bit uses at most seven binary gates, independent of the capacity.
The final output lists the payloads and a single acceptance bit.
-/

namespace Cslib.Circuits.Frontier.Compiler.Prediction

private abbrev Bin := Circuit (fullSignature 2 Bool)
private abbrev Input (n : ℕ) := Fin n → Bool

variable {n m k : ℕ} {c : Bin n m} {u v : Input n → Bool} {s t : ℕ}

private def Has (c : Bin n m) (u : Input n → Bool) : Prop :=
  ∃ j, ∀ z, c.eval fullInterpretation z j = u z

private def Cost (c : Bin n m) (u : Input n → Bool) (s : ℕ) : Prop :=
  ∃ b : Bin m 1, b.size ≤ s ∧ ∀ z, b.eval fullInterpretation (c.eval fullInterpretation z) 0 = u z

private theorem Has.free (h : Has c u) : Cost c u 0 := by
  obtain ⟨j, hj⟩ := h
  exact ⟨Circuit.wiring _ (fun _ => j), le_rfl, hj⟩

private theorem const_cost (c : Bin n m) (b : Bool) : Cost c (fun _ => b) 1 :=
  ⟨Circuit.oneGate (.con b) Fin.elim0, le_rfl, fun _ => rfl⟩

private theorem Cost.le (h : Cost c u s) (hst : s ≤ t) : Cost c u t := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b, hb.trans hst, he⟩

private theorem Cost.bin (hu : Cost c u s) (hv : Cost c v t) (op : Bool → Bool → Bool) :
    Cost c (fun z => op (u z) (v z)) (s + t + 1) := by
  obtain ⟨a, ha, ea⟩ := hu
  obtain ⟨b, hb, eb⟩ := hv
  let gate : Bin 2 1 := Circuit.oneGate (.fn fun r => op (r 0) (r 1)) id
  refine ⟨gate.comp (a.append b), Nat.add_le_add (Nat.add_le_add ha hb) le_rfl, fun z => ?_⟩
  rw [Circuit.eval_comp, Circuit.eval_append]
  exact congrArg₂ op (ea z) (eb z)

private theorem Cost.mux {w : Input n → Bool} (h : Has c w)
    (hu : Cost c u s) (hv : Cost c v t) :
    Cost c (fun z => if w z then u z else v z) (s + t + 3) := by
  have q := (h.free.bin hu (· && ·)).bin (h.free.bin hv (fun b a => !b && a)) (· || ·)
  have eq : (fun z => if w z then u z else v z) =
      (fun z => (w z && u z) || (!w z && v z)) := by
    funext z
    cases w z <;> simp
  rw [eq]
  exact q.le (by lia)

private theorem layer {A : Type} [Fintype A] (c : Bin n m) (f : A → Input n → Bool)
    (h : ∀ a, Cost c (f a) s) :
    ∃ (r : ℕ) (b : Bin n r), b.size ≤ c.size + Fintype.card A * s ∧
      (∀ w, Has c w → Has b w) ∧ ∀ a, Has b (f a) := by
  classical
  choose g hg eg using h
  let e := Fintype.equivFin A
  let rows := Circuit.pi fun i => g (e.symm i)
  let b := ((Circuit.wiring _ (id : Fin m → Fin m)).append rows).comp c
  refine ⟨_, b, ?_, ?_, ?_⟩
  · simp only [b, rows, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      zero_add, Circuit.size_pi]
    apply Nat.add_le_add_left
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hg (e.symm i))
  · rintro w ⟨j, hj⟩
    refine ⟨Fin.castAdd _ j, fun z => ?_⟩
    rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_left]
    exact hj z
  · intro a
    refine ⟨Fin.natAdd m (e a), fun z => ?_⟩
    rw [Circuit.eval_comp, Circuit.eval_append, Fin.append_right]
    simp only [rows, Circuit.eval_pi, Equiv.symm_apply_apply, eg]

variable {I : Type} [Fintype I] {d : ℕ}

private abbrev Row (d : ℕ) (I : Type) := Fin (d + 1) ⊕ Fin d × I

private def row (d : ℕ) (pad : I → Bool) (x : Fin k → I → Bool) (p : Fin k → Bool)
    (g : Fin k → Bool → Bool) : Row d I → Bool :=
  Sum.elim (fun j => fits p g j) fun ji => slot pad x g ji.1 ji.2

omit [Fintype I] in
private theorem row_cost (pad : I → Bool) (x : Input n → Fin (k + 1) → I → Bool)
    (p : Input n → Fin (k + 1) → Bool) (g : Input n → Fin (k + 1) → Bool → Bool)
    (hx : ∀ i, Has c fun z => x z 0 i) (hp : Has c fun z => p z 0)
    (hg : ∀ b, Has c fun z => g z 0 b)
    (hr : ∀ a, Has c fun z => row d pad (Fin.tail (x z)) (Fin.tail (p z)) (Fin.tail (g z)) a)
    (a : Row d I) : Cost c (fun z => row d pad (x z) (p z) (g z) a) 7 := by
  have skip := (hg true).free.bin hp.free (fun b r => !b && r)
  have take := (hg true).free.bin hp.free (fun b r => !b || r)
  rcases a with j | ⟨j, i⟩
  · cases j using Fin.cases with
    | zero =>
      exact (Cost.mux (hg false) (const_cost c false)
        (skip.bin (hr (.inl 0)).free (· && ·))).le (by decide)
    | succ j =>
      exact Cost.mux (hg false) (take.bin (hr (.inl j.castSucc)).free (· && ·))
        (skip.bin (hr (.inl j.succ)).free (· && ·))
  · have old := (hr (.inr (j, i))).free
    obtain ⟨v, hv⟩ := j
    cases v with
    | zero =>
      have pick := (hg true).free.bin (hx i).free (fun b r => if b then pad i else r)
      simp only [row, Sum.elim_inr, slot, ite_apply]
      exact (Cost.mux (hg false) pick old).le (by decide)
    | succ v =>
      simp only [row, Sum.elim_inr, slot, ite_apply]
      exact (Cost.mux (hg false) (hr (.inr (⟨v, by lia⟩, i))).free old).le (by decide)

private theorem rows (c : Bin n m) (d : ℕ) (pad : I → Bool)
    (x : Input n → Fin k → I → Bool) (p : Input n → Fin k → Bool)
    (g : Input n → Fin k → Bool → Bool)
    (hx : ∀ j i, Has c fun z => x z j i) (hp : ∀ j, Has c fun z => p z j)
    (hg : ∀ j b, Has c fun z => g z j b) :
    ∃ (r : ℕ) (b : Bin n r), b.size ≤ c.size + Fintype.card (Row d I) * (1 + k * 7) ∧
      (∀ w, Has c w → Has b w) ∧ ∀ a, Has b (fun z => row d pad (x z) (p z) (g z) a) := by
  induction k with
  | zero =>
    apply layer
    rintro (j | ⟨j, i⟩)
    · exact const_cost c true
    · exact const_cost c (pad i)
  | succ k ih =>
    obtain ⟨r, b, hb, keep, hr⟩ := ih (fun z => Fin.tail (x z)) (fun z => Fin.tail (p z))
      (fun z => Fin.tail (g z)) (fun j => hx j.succ) (fun j => hp j.succ) (fun j => hg j.succ)
    obtain ⟨_, e, he, save, ho⟩ := layer b _ (row_cost pad x p g
      (fun i => keep _ (hx 0 i)) (keep _ (hp 0)) (fun i => keep _ (hg 0 i)) hr)
    refine ⟨_, e, ?_, fun w h => save _ (keep w h), ho⟩
    rw [Nat.succ_mul, ← add_assoc 1, Nat.mul_add _ _ 7]
    lia

/-- Realize the signed register using one copy of a full binary predictor. The input
and output equivalences cost no gates. The input indices of the blocks may overlap.
Each guess has two bits, selection and sign, indexed by false and true respectively. -/
public theorem exists_shift_circuit {a b : ℕ} (c : Circuit (fullSignature 2 Bool) n k)
    (d : ℕ) (pad : I → Bool) (index : Fin k → I → Fin n)
    (input : Fin n ⊕ Fin k × Bool ≃ Fin a) (output : Fin d × I ⊕ Unit ≃ Fin b) :
    ∃ v : Circuit (fullSignature 2 Bool) a b,
      v.size ≤ c.size + (d + 1 + d * Fintype.card I) * (1 + k * 7) ∧
      ∀ (z : Fin a → Bool),
        let x := fun i => z (input (.inl i))
        let g := fun j r => z (input (.inr (j, r)))
        v.eval fullInterpretation z ∘ output =
          Sum.elim (fun ji => slot pad (fun j i => x (index j i)) g ji.1 ji.2)
            (fun _ => fits (c.eval fullInterpretation x) g d) := by
  let x := fun (z : Input a) i => z (input (.inl i))
  let g := fun (z : Input a) j r => z (input (.inr (j, r)))
  let start := (c.mapInputs (fun i => input (.inl i))).append
    (Circuit.wiring _ (id : Fin a → Fin a))
  have raw (i : Fin a) : Has start (fun z => z i) := by
    refine ⟨Fin.natAdd k i, fun z => ?_⟩
    rw [Circuit.eval_append, Fin.append_right]
    rfl
  have pred (j : Fin k) : Has start (fun z => c.eval fullInterpretation (x z) j) := by
    refine ⟨Fin.castAdd a j, fun z => ?_⟩
    rw [Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs]
    rfl
  obtain ⟨_, v, hv, _, hr⟩ := rows start d pad (fun z j i => x z (index j i))
    (fun z => c.eval fullInterpretation (x z)) g (fun j i => raw (input (.inl (index j i))))
    pred (fun j r => raw (input (.inr (j, r))))
  unfold Has at hr
  choose read hread using hr
  let out := Sum.elim (fun ji : Fin d × I => read (.inr ji)) (fun _ : Unit => read (.inl (.last d)))
  refine ⟨v.comapOutputs (out ∘ output.symm), ?_, fun z => ?_⟩
  · simpa [Row, start, Circuit.mapInputs, Circuit.comapOutputs] using hv
  · funext o
    simp only [Circuit.eval_comapOutputs, Function.comp_apply, Equiv.symm_apply_apply]
    cases o with
    | inl ji => exact hread (.inr ji) z
    | inr => exact hread (.inl (.last d)) z

end Cslib.Circuits.Frontier.Compiler.Prediction
