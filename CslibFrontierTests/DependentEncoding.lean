/-
Copyright (c) 2027 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (dependent encoding command and policy tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Policy.Structural
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Two typed map representations share a row-major flat format. The height is a parameter,
while the width is part of the input. Malformed flat lists are padded with false or truncated. -/

public section

namespace CslibFrontierTests.DependentEncoding

open Turing.MultiTapeTM ComputableInPolyTime

structure Width where
  n : ℕ

/--
error: derive_encoding: no encoding rule for ℕ; supply a local embedding, activate a scoped
encoding_rule, or use enc_inductive
-/
#guard_msgs (whitespace := lax) in
derive_encoding inactive : Width

section
open scoped EncodingPolicy.BinaryNat
derive_encoding binaryWidth : Width
example (w : Width) : binaryWidth w = encNat w.n := rfl

open scoped EncodingPolicy.UnaryNat
/--
error: derive_encoding: ambiguous registered encodings for ℕ:
[Cslib.Encoding.encNat, Turing.MultiTapeTM.encUnary]; activate one policy or use enc_inductive
-/
#guard_msgs (whitespace := lax) in
derive_encoding ambiguous : Width
end

open scoped EncodingPolicy.Structural EncodingPolicy.UnaryNat

namespace F
abbrev encX := encBool
end F

structure Qualified where
  F : ℕ
  x : Bool

enc_structure encQualified : Qualified where
  F : encUnary, x : F.encX

example (q : Qualified) : encQualified q = encProd encUnary encBool (q.F, q.x) := rfl

structure Shadow where
  n : ℕ
  rows : Σ n : ℕ, Fin n → Bool

enc_structure encShadow : Shadow where
  n : encUnary, rows : (encSigma encUnary (fun n => encFinFn n encBool))

example (x : Shadow) : encShadow x =
    encProd encUnary (encSigma encUnary (fun n => encFinFn n encBool)) (x.n, x.rows) := rfl

structure Tagged (α : Type) where
  e : ℕ
  val : α

section
variable {α : Type} {e : α ↪ List Bool}

enc_structure encTagged : Tagged α where
  e : encNat, val : e

example (x : Tagged α) : encTagged (e := e) x = encProd encNat e (x.e, x.val) := rfl
end

structure Marker where

derive_encoding encMarker : Marker

structure Sized (n : ℕ) where
  data : Fin n → Bool

abbrev SizedAlias (n : ℕ) := Sized n

derive_encoding encSized (n : ℕ) : SizedAlias n
example (n : ℕ) (x : Sized n) : encSized n x = encFinFn n encBool x.data := rfl

/-- error: enc_inductive: apply `Sized` to all 1 uniform parameters explicitly -/
#guard_msgs (whitespace := lax) in
derive_encoding missing : Sized

structure Certified : Type where
  valid : True

/-- error: derive_encoding: proof field `valid` is not supported -/
#guard_msgs in
derive_encoding proofField : Certified

class ClassTarget where
  flag : Bool

/-- error: derive_encoding: classes are not supported -/
#guard_msgs in
derive_encoding classTarget : ClassTarget

structure ImplicitField where
  {flag : Bool}

/-- error: derive_encoding: implicit or instance field `flag` is not supported -/
#guard_msgs in
derive_encoding implicitField : ImplicitField

structure Statement : Prop where
  valid : True

/-- error: enc_inductive: proposition-valued inductive types are not supported -/
#guard_msgs in
derive_encoding proposition : Statement


structure Containers where
  values : List (Option (Bool × (ℕ ⊕ Bool)))
  rows : Σ n : ℕ, Fin n → Bool
  rectangle : Fin 2 × Fin 3 → Bool
  joined : Fin 2 ⊕ Fin 3 → Bool

derive_encoding encContainers : Containers

example : ComputableInPolyTime (fun c : Containers =>
    (List.ofFn fun i => List.ofFn fun j => c.rectangle (i, j)).flatten)
    encContainers (encList encBool) :=
  prodFn_list (encContainers_rectangle_polyTime id')

example : ComputableInPolyTime (fun c : Containers => c.joined (.inr 1)) encContainers encBool :=
  sumFn_apply (encContainers_joined_polyTime id')
    (const (encOut := encSum (encFinEnum (Fin 2)) (encFinEnum (Fin 3))) (.inr 1))


example : ComputableInPolyTime (fun c : Containers =>
    c.rectangle (0, 1)) encContainers encBool :=
  prodFn_apply (encContainers_rectangle_polyTime id')
    (const (encOut := encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 3))) (0, 1))

example : ComputableInPolyTime (fun c : Containers =>
    List.ofFn (c.joined ∘ Sum.inl) ++ List.ofFn (c.joined ∘ Sum.inr))
    encContainers (encList encBool) :=
  sumFn_list (encContainers_joined_polyTime id')

example (c : Containers) : encContainers c =
    encProd (encList (encSilentOption (encProd encBool (encSum encUnary encBool))))
      (encProd (encSigma encUnary (fun n => encFinFn n encBool))
        (encProd (encProdFn (encFinFn 2 (encFinFn 3 encBool)))
          (encSumFn (encFinFn 2 encBool) (encFinFn 3 encBool))))
      (c.values, c.rows, c.rectangle, c.joined) := rfl

structure Map (m : ℕ) where
  n : ℕ
  horizontal : Fin (m - 1) → Fin n → Bool
  vertical : Fin m → Fin (n - 1) → Bool

derive_encoding encMap (m : ℕ) : Map m

enc_structure explicitMap (m : ℕ) : Map m where
  n : encUnary,
  horizontal : (encFinFn (m - 1) (encFinFn n encBool)),
  vertical : (encFinFn m (encFinFn (n - 1) encBool)) using
    (encFinFn m (encFinFn (n - 1) encBool)).injective

example (m : ℕ) (x : Map m) : encMap m x = explicitMap m x := rfl

structure Bundle (m : ℕ) where
  maps : List (Map m)

derive_encoding encBundle (m : ℕ) : Bundle m

inductive Boundary (n : ℕ) where
  | start
  | middle (i : Fin n)
  | finish

derive_table_encoding encBoundary (n : ℕ) : Boundary n → Bool

example (f : Boundary 0 → Bool) : encBoundary 0 f =
    encProd encBool (encProd (encFinFn 0 encBool) encBool)
      (f .start, fun i => f (.middle i), f .finish) := rfl

inductive Crease (m n : ℕ) where
  | horizontal (i : Fin (m - 1)) (j : Fin n)
  | vertical (i : Fin m) (j : Fin (n - 1))

derive_table_encoding encCreaseFn (m : ℕ) (n : ℕ) (α : Type) (e : α ↪ List Bool) : Crease m n → α

structure Assignment (m : ℕ) where
  n : ℕ
  isMountain : Crease m n → Bool

derive_encoding encAssignment (m : ℕ) : Assignment m

variable {m : ℕ}

def split (x : Assignment m) : Map m :=
  ⟨x.n, fun i j => x.isMountain (.horizontal i j), fun i j => x.isMountain (.vertical i j)⟩

def join (x : Map m) : Assignment m :=
  ⟨x.n, fun
    | .horizontal i j => x.horizontal i j
    | .vertical i j => x.vertical i j⟩

/-- Unary width followed by a framed list of horizontal then vertical labels. -/
abbrev flatEncoding := encProd encUnary (encList encBool)

def pack (x : Map m) : ℕ × List Bool :=
  (x.n, (List.ofFn fun i => List.ofFn (x.horizontal i)).flatten ++
    (List.ofFn fun i => List.ofFn (x.vertical i)).flatten)

def unpack (m : ℕ) (p : ℕ × List Bool) : Map m :=
  let k := (m - 1) * p.1
  ⟨p.1, unflattenFinFn (m - 1) p.1 (p.2.take k) false,
    unflattenFinFn m (p.1 - 1) (p.2.drop k) false⟩

theorem unpack_pack (x : Map m) : unpack m (pack x) = x := by
  have len : (List.ofFn fun i => List.ofFn (x.horizontal i)).flatten.length = (m - 1) * x.n := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def]
  simp only [unpack, pack, ← len, List.take_left, List.drop_left, unflattenFinFn_flatten]

theorem pack_polyTime (m : ℕ) : ComputableInPolyTime pack (encMap m) flatEncoding := by
  have hh := flattenFinFn (m := fun _ : Map m => m - 1) (n := Map.n)
    (f := Map.horizontal) (e := encBool) (encMap_horizontal_polyTime m id')
  have hv := flattenFinFn (m := fun _ : Map m => m) (n := fun x => x.n - 1)
    (f := Map.vertical) (e := encBool) (encMap_vertical_polyTime m id')
  exact (encMap_n_polyTime m id').prod ((listAppend encBool).comp (hh.prod hv))

theorem unpack_polyTime (m : ℕ) : ComputableInPolyTime (unpack m) flatEncoding (encMap m) := by
  have hn := fst encUnary (encList encBool)
  have hx := snd encUnary (encList encBool)
  have hk := unary_mul' (const (m - 1)) hn
  exact encMap_mk_polyTime m (x0 := Prod.fst)
    (x1 := fun p => (unpack m p).horizontal) (x2 := fun p => (unpack m p).vertical)
    hn (unflattenFinFn_word (const (m - 1)) hn (listTakeWithInput hx hk) false)
      (unflattenFinFn_word (const m) (unary_sub' hn (const 1)) (listDropWithInput hx hk) false)

theorem pack_unpack (m : ℕ) (p : ℕ × List Bool)
    (h : p.2.length = (m - 1) * p.1 + m * (p.1 - 1)) :
    pack (unpack m p) = p := by
  have ht : (p.2.take ((m - 1) * p.1)).length = (m - 1) * p.1 := by
    rw [List.length_take, h, Nat.min_eq_left (Nat.le_add_right _ _)]
  have hd : (p.2.drop ((m - 1) * p.1)).length = m * (p.1 - 1) := by
    rw [List.length_drop, h, Nat.add_sub_cancel_left]
  simp only [pack, unpack, flatten_unflattenFinFn false ht, flatten_unflattenFinFn false hd,
    List.take_append_drop]

example (m : ℕ) : ComputableInPolyTime (pack ∘ split) (encAssignment m) flatEncoding :=
  (pack_polyTime m).comp (of_eq fun _ => rfl)

example (m : ℕ) : ComputableInPolyTime (join ∘ unpack m) flatEncoding (encAssignment m) :=
  (unpack_polyTime m).of_enc_eq fun _ => rfl

example (x : Assignment m) : join (unpack m (pack (split x))) = x := by
  rw [unpack_pack]
  cases x
  unfold join split
  congr 1
  funext c
  cases c <;> rfl

/-- One mountain in the first block and two off-diagonal mountains in the second. -/
def sample : Assignment 2 :=
  ⟨3, fun
    | .horizontal _ j => j.val == 1
    | .vertical i j => i.val != j.val⟩

example : pack (split sample) = (3, [false, true, false, false, true, true, false]) := by decide

example : encAssignment 2 sample = encMap 2 (split sample) := by decide

example : pack (unpack 3 (0, [true])) = (0, []) := by decide
example : pack (unpack 2 (2, [true])) = (2, [true, false, false, false]) := by decide

end CslibFrontierTests.DependentEncoding
