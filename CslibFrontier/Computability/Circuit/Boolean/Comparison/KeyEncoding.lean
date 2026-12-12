/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Equality
public import CslibFrontier.Computability.Circuit.Boolean.CompareSwap
public import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Native generation of selected-key comparisons

The equality test and strict lexicographic comparison each extend a suffix formula by six gates
per coordinate. A reverse scan builds their actual circuit codes at polynomial cost.

## References

* [Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Code := List (Op × List ℕ) × List ℕ
private abbrev Pair := ℕ × ℕ
private abbrev pairEnc := encProd encNat encNat

private def node (n : ℕ) (op : Op) (xs : List Code) : Code :=
  Circuit.compCode n (Circuit.oneGate (σ := signature) op id).code (Circuit.appendCodes n xs)

private def raw (eq : Bool) (n : ℕ) (p : Pair) (t : Code) : Code :=
  let a : Code := ([],[p.1])
  let b : Code := ([],[p.2])
  let nt := fun x => node n .not [x]
  let and := fun x y => node n .and [x,y]
  let or := fun x y => node n .or [x,y]
  if eq then and (or (and a b) (and (nt a) (nt b))) t
  else or (and (nt a) b) (and (or (nt a) b) t)

private def extend {n : ℕ} (eq : Bool) (p : Fin n × Fin n) (t : Formula signature n) :=
  let a : Formula signature n := .input p.1
  let b : Formula signature n := .input p.2
  if eq then ((a.and b).or (a.not.and b.not)).and t
  else (a.not.and b).or ((a.not.or b).and t)

private def pairVal {n : ℕ} (p : Fin n × Fin n) : Pair := (p.1.val,p.2.val)

private theorem size_extend {n : ℕ} (e : Bool) (p : Fin n × Fin n) (s : Formula signature n) :
    (extend e p s).size = s.size + 6 := by
  cases e <;> simp only [extend, Bool.false_eq_true, ite_false, ite_true, Formula.size_or,
    Formula.size_and, Formula.size_not, Formula.size_input] <;> omega

private theorem raw_extend {n : ℕ} (e : Bool) (p : Fin n × Fin n) (t : Formula signature n) :
    raw e n (pairVal p) t.toCircuit.code = (extend e p t).toCircuit.code := by
  have neg (f : Formula signature n) : (f.not.toCircuit).code = node n .not [f.toCircuit.code] := by
    simp only [Formula.not, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi, node,
      List.ofFn_succ, Matrix.cons_val_zero, List.ofFn_zero]
  have and (f g : Formula signature n) :
      ((f.and g).toCircuit).code = node n .and [f.toCircuit.code,g.toCircuit.code] := by
    simp only [Formula.and, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi, node,
      List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  have or (f g : Formula signature n) :
      ((f.or g).toCircuit).code = node n .or [f.toCircuit.code,g.toCircuit.code] := by
    simp only [Formula.or, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi, node,
      List.ofFn_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, List.ofFn_zero]
  cases e <;> simp only [raw, extend, Bool.false_eq_true, ite_false, ite_true, and, or, neg] <;> rfl

private def keys {n : ℕ} (e : Bool) (xs : List (Fin n × Fin n)) : Formula signature n :=
  xs.foldr (extend e) (Formula.const e)

private theorem keys_eq {n k : ℕ} (l r : Fin k → Fin n) :
    keys true (List.ofFn (fun i => (l i,r i))) = Formula.equalBits l r ∧
    keys false (List.ofFn (fun i => (l i,r i))) = Formula.lexLt l r := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨he,hl⟩ := ih (l ∘ Fin.succ) (r ∘ Fin.succ)
    rw [List.ofFn_succ]
    change extend true _ (keys true _) = _ ∧ extend false _ (keys false _) = _
    rw [show (fun i : Fin k => (l i.succ,r i.succ)) =
      (fun i => ((l ∘ Fin.succ) i,(r ∘ Fin.succ) i)) from rfl, he,hl]
    exact ⟨rfl,rfl⟩

private theorem raw_fold {n : ℕ} (e : Bool) (xs : List (Fin n × Fin n)) (s : Formula signature n) :
    (xs.map pairVal).foldl (fun acc p => raw e n p acc) s.toCircuit.code =
      (xs.foldl (fun acc p => extend e p acc) s).toCircuit.code := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih => simpa only [List.map_cons, List.foldl_cons, raw_extend] using ih (extend e p s)

private theorem fold_size {n : ℕ} (e : Bool) (xs : List (Fin n × Fin n)) (s : Formula signature n) :
    (xs.foldl (fun acc p => extend e p acc) s).size = s.size + 6 * xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons p xs ih =>
    simp [ih, size_extend, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem raw_uniform {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {s : α → Code}
    {p : α → Pair} (e : Bool) (hn : ComputableInPolyTime n enc encNat)
    (hs : ComputableInPolyTime s enc encCode) (hp : ComputableInPolyTime p enc pairEnc) :
    ComputableInPolyTime (fun x => raw e (n x) (p x) (s x)) enc encCode := by
  have nd (op : Op) (xs : α → List Code) (h : ComputableInPolyTime xs enc (encList encCode)) :
      ComputableInPolyTime (fun x => node (n x) op (xs x)) enc encCode :=
    Circuit.computableInPolyTime_compCode hn (const _)
      (Circuit.computableInPolyTime_appendCodes hn h)
  have a := (const (encOut := encList encGate) []).prod
    (((fst encNat encNat).comp hp).cons' (const []))
  have b := (const (encOut := encList encGate) []).prod
    (((snd encNat encNat).comp hp).cons' (const []))
  have nt {f : α → Code} (hf : ComputableInPolyTime f enc encCode) :=
    nd .not _ (hf.cons' (const []))
  have an {f g : α → Code} (hf : ComputableInPolyTime f enc encCode)
      (hg : ComputableInPolyTime g enc encCode) := nd .and _ (hf.cons' (hg.cons' (const [])))
  have or {f g : α → Code} (hf : ComputableInPolyTime f enc encCode)
      (hg : ComputableInPolyTime g enc encCode) := nd .or _ (hf.cons' (hg.cons' (const [])))
  cases e
  · exact or (an (nt a) b) (an (or (nt a) b) hs)
  · exact an (or (an a b) (an (nt a) (nt b))) hs

private theorem keys_uniform {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}
    {l r : (a : α) → Fin (k a) → Fin (n a)} (e : Bool)
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (l q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat)
    (hr : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (r q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun a => (keys e (List.ofFn fun i => (l a i,r a i))).toCircuit.code)
      enc encCode := by
  let ps := fun a => List.ofFn fun i => (l a i, r a i)
  let ls := fun a => (ps a).reverse.map pairVal
  have hlist : ComputableInPolyTime ls enc (encList pairEnc) := by
    have hp := Circuit.computableInPolyTime_ofFn_unary
      (f := fun a i => ((l a i).val,(r a i).val)) (encB := pairEnc) hk (hl.prod hr)
    have hrev := (listReverse pairEnc).comp hp
    simpa only [ls, ps, List.map_reverse, List.map_ofFn, pairVal, Function.comp_def] using hrev
  let init := fun a => (Formula.const (n := n a) e).toCircuit.code
  have hi : ComputableInPolyTime init enc encCode :=
    computableInPolyTime_code_const_toCircuit e (unary_to_binary.comp hn)
  have step := raw_uniform e
    ((unary_to_binary.comp hn).comp ((fst enc encCode).comp (fst (encProd enc encCode) pairEnc)))
    ((snd enc encCode).comp (fst (encProd enc encCode) pairEnc)) (snd (encProd enc encCode) pairEnc)
  let g := fun a => 1 + 6*k a
  let bound := fun a => 2*g a*(23+8*(n a+g a))+1+(2*(n a+g a)+1)
  have hb : ComputableInPolyTime bound enc encUnary := by dsimp [bound,g]; fun_prop
  have hbound : PolyBounded (fun a => (enc a).length) bound := by
    simpa only [encUnary_apply, List.length_replicate] using hb.polyBounded_length
  have hfold := foldlWith (step := fun a acc val => raw e (n a) val acc)
    (id' (encIn := enc)) hlist hi step hbound (by
      intro a i _
      let pairs := (ps a).reverse.take i
      change (encCode ((((ps a).reverse.map pairVal).take i).foldl _
        (Formula.const (n := n a) e).toCircuit.code)).length ≤ _
      rw [← List.map_take, raw_fold]
      have h := length_encCode_le
        ((pairs.foldl (fun a p => extend e p a) (Formula.const e)).toCircuit)
      have hg : (pairs.foldl (fun a p => extend e p a) (Formula.const e)).size ≤ g a := by
        simp only [fold_size, Formula.size_const, g, pairs, List.length_take, List.length_reverse,
          ps, List.length_ofFn]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 (min_le_right _ _)) 1
      simp only [Formula.size_toCircuit] at h
      apply h.trans
      dsimp only [bound]
      gcongr; omega)
  simpa only [ls, init, raw_fold, List.foldl_reverse, ps, keys] using hfold

/-- Generate the native equality test on two uniformly selected lists of physical input bits. -/
theorem equalBits_uniform {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}
    {l r : (a : α) → Fin (k a) → Fin (n a)}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (l q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat)
    (hr : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (r q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun a => (Formula.equalBits (l a) (r a)).toCircuit.code) enc encCode := by
  simpa only [(keys_eq _ _).1] using keys_uniform true hn hk hl hr

/-- Generate the native lexicographic comparator with a strict inequality and arbitrary wire
selections, including repeated wires and empty keys. -/
theorem lexLt_uniform {α : Type} {enc : α ↪ List Bool} {n k : α → ℕ}
    {l r : (a : α) → Fin (k a) → Fin (n a)}
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (l q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat)
    (hr : ComputableInPolyTime (fun q : Σ a, Fin (k a) => (r q.1 q.2).val)
      (Circuit.encWithFinUnary enc k) encNat) :
    ComputableInPolyTime (fun a => (Formula.lexLt (l a) (r a)).toCircuit.code) enc encCode := by
  simpa only [(keys_eq _ _).2] using keys_uniform false hn hk hl hr

end Cslib.Circuits.Boolean
