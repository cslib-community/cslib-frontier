/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.Accumulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Computing a GKR wiring extension from Boolean wiring

In Claim 4.6, [Goldwasser, Kalai and Rothblum][GoldwasserKalaiRothblum2015] compute a wiring
extension in bounded space before delegating its value. Here the grid is the Boolean cube and
the scalar ring is `ZMod p`, as in the existing layered verifier. A binary counter visits the
triples of labels in order. Only matching triples contribute, and the machine reduces the
sum after every term.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.CountingSimulation
open Turing.MultiTapeTM

private def basisMod (p : ℕ) (a : List Bool) (z : List ℕ) : ℕ :=
  ((List.range a.length).map fun j => litFactorNat p (a.getD j false) (z.getD j 0)).prod % p

private theorem natCast_basisMod {p k : ℕ} [NeZero p] (a : Fin k → Bool) (z : List ℕ) :
    ((basisMod p (List.ofFn a) z : ℕ) : ZMod p) =
      eval (vecOfList p k z) (indicatorPoly a) := by
  rw [basisMod, ZMod.natCast_mod, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    Nat.cast_prod, List.length_ofFn, Finset.prod_range, eval_indicatorPoly_apply]
  simp [natCast_litFactorNat, WireLit.litFactor, vecOfList, List.getD_eq_getElem?_getD]

private def wiringTerm {I : Type} (wiring : WiringQuery I → Bool)
    (kOut kIn : ℕ) (q : WiringMLEQuery I) (j : ℕ) : ℕ :=
  let n := 2 ^ kIn
  let a := binaryWord kOut (j / n / n)
  let b := binaryWord kIn (j / n % n)
  let c := binaryWord kIn (j % n)
  if wiring ⟨q.index, q.gate, q.layer, a, b, c⟩ then
    (basisMod q.modulus a q.z * basisMod q.modulus b q.y * basisMod q.modulus c q.w) %
      max q.modulus 1
  else 0

/-- Number of Boolean triples in a wiring query. The circuit uses bit-widths as layer sizes. -/
def LayeredCircuit.wiringTripleCount (C : LayeredCircuit) (i : ℕ) : ℕ :=
  2 ^ C.width (i + 1) * 2 ^ C.width i * 2 ^ C.width i

/-- Stream the wiring predicate over triples of Boolean labels, reducing the interpolation sum
modulo the query modulus after every triple. The modulus-zero convention returns zero. -/
def evalWiringByEnumeration {I : Type} (C : I → LayeredCircuit) (wiring : WiringQuery I → Bool)
    (q : WiringMLEQuery I) : ℕ :=
  modSum (fun (u : WiringMLEQuery I × ℕ) =>
    wiringTerm wiring ((C u.1.index).width (u.1.layer + 1)) ((C u.1.index).width u.1.layer) u.1 u.2)
    (fun u => max u.modulus 1) (fun u => (C u.index).wiringTripleCount u.layer) q

private theorem sum_range_pair {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (a * b), f (j / b) (j % b)) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f x y := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  exact (e.sum_comp (fun t => f t.1.val t.2.val)).trans (Fintype.sum_prod_type _)

private theorem sum_range_word {M : Type*} [AddCommMonoid M] (k : ℕ) (f : List Bool → M) :
    (∑ i ∈ Finset.range (2 ^ k), f (binaryWord k i)) = ∑ a : Fin k → Bool, f (List.ofFn a) := by
  symm
  refine Finset.sum_bij (fun a _ => binaryValue (List.ofFn a)) (fun a _ => ?_)
    (fun a _ b _ hab => List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) hab))
    (fun i hi => ?_) (fun a _ => ?_)
  · simpa using binaryValue_lt_two_pow (List.ofFn a)
  · obtain ⟨a, ha⟩ := exists_binaryValue_eq (Finset.mem_range.mp hi)
    exact ⟨a, Finset.mem_univ _, ha⟩
  · congr 1
    apply binaryValue_injective_of_length_eq
    · have h := binaryValue_lt_two_pow (List.ofFn a)
      simp only [List.length_ofFn] at h
      simp [length_binaryWord h]
    · simp

/-- On a valid layer the streamed evaluator agrees with the wiring MLE, for every Boolean
wiring program that recognizes the circuit's edges on these labels. -/
theorem natCast_evalWiringByEnumeration {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) [NeZero q.modulus]
    (hw : ∀ (a : Fin ((C q.index).width (q.layer + 1)) → Bool)
      (b c : Fin ((C q.index).width q.layer) → Bool),
      wiring ⟨q.index, q.gate, q.layer, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
        (C q.index).isWiring q.gate q.layer a b c) :
    ((evalWiringByEnumeration C wiring q : ℕ) : ZMod q.modulus) =
      eval (Sum.elim (vecOfList q.modulus ((C q.index).width (q.layer + 1)) q.z)
        (Sum.elim (vecOfList q.modulus ((C q.index).width q.layer) q.y)
          (vecOfList q.modulus ((C q.index).width q.layer) q.w)))
        (multilinearExtension ((C q.index).wiringPred (R := ZMod q.modulus) q.gate q.layer)) := by
  classical
  let L := C q.index
  let n := 2 ^ L.width q.layer
  let m := 2 ^ L.width (q.layer + 1)
  let term (a b c : List Bool) : ℕ :=
    if wiring ⟨q.index, q.gate, q.layer, a, b, c⟩ then
      (basisMod q.modulus a q.z * basisMod q.modulus b q.y * basisMod q.modulus c q.w) %
        max q.modulus 1 else 0
  have hm : max q.modulus 1 = q.modulus := max_eq_left (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [evalWiringByEnumeration, modSum_eq_sum_mod, hm, ZMod.natCast_mod, Nat.cast_sum]
  change (∑ j ∈ Finset.range (m * n * n), (term (binaryWord (L.width (q.layer + 1)) (j / n / n))
    (binaryWord (L.width q.layer) (j / n % n)) (binaryWord (L.width q.layer) (j % n)) :
      ZMod q.modulus)) = _
  rw [sum_range_pair (m * n) n (fun j c => (term (binaryWord (L.width (q.layer + 1)) (j / n))
    (binaryWord (L.width q.layer) (j % n)) (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [sum_range_pair m n (fun a b => ∑ c ∈ Finset.range n,
    (term (binaryWord (L.width (q.layer + 1)) a) (binaryWord (L.width q.layer) b)
      (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [sum_range_word _ (fun a => ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n,
    (term a (binaryWord (L.width q.layer) b)
      (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  rw [L.eval_multilinearExtension_wiringPred]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_range_word _ (fun b => ∑ c ∈ Finset.range n,
    (term (List.ofFn a) b (binaryWord (L.width q.layer) c) : ZMod q.modulus))]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_range_word _ (fun c => (term (List.ofFn a) (List.ofFn b) c : ZMod q.modulus))]
  simp only [term, hw, LayeredCircuit.isWiring, decide_eq_true_eq, hm, apply_ite
    (Nat.cast : ℕ → ZMod q.modulus), Nat.cast_zero, ZMod.natCast_mod, Nat.cast_mul,
    natCast_basisMod]
  by_cases hg : L.gate q.layer a = q.gate
  · simp [L, hg, ite_and, Finset.sum_ite_irrel]
  · simp [L, hg]

/-- Each nonzero modulus yields the canonical residue, including for nonprime moduli. -/
theorem evalWiringByEnumeration_lt {I : Type} (C : I → LayeredCircuit)
    (wiring : WiringQuery I → Bool) (q : WiringMLEQuery I) (hp : 0 < q.modulus) :
    evalWiringByEnumeration C wiring q < q.modulus := by
  rw [evalWiringByEnumeration, modSum_eq_sum_mod, max_eq_left hp]
  exact Nat.mod_lt _ hp

section Runtime

open Cslib.GenericRAM ComputableInPolyTime

private theorem basisMod_pt {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {a : α → List Bool} {z : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat) (ha : ComputableInPolyTime a enc encBits)
    (hz : ComputableInPolyTime z enc encNatList) :
    ComputableInPolyTime (fun x => basisMod (p x) (a x) (z x)) enc encNat := by
  have hlit := computableInPolyTime_litFactorNat (hp.comp (fst enc encUnary))
    (bitsGetDWithInput (ha.comp (fst enc encUnary)) (snd enc encUnary) false)
    (listGetDWithInput (hz.comp (fst enc encUnary)) (snd enc encUnary) 0)
  exact binary_mod' (binary_prod.comp (mapWith hlit id' (range.comp (length_bits.comp ha)))) hp

variable {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
variable {wiring : WiringQuery I → Bool}

private theorem wiringTerm_pt
    (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    (hw : ComputableInPolyTime wiring (encWiringQuery I encI) encBool) :
    ComputableInPolyTime (fun u : WiringMLEQuery I × ℕ =>
      wiringTerm wiring ((C u.1.index).width (u.1.layer + 1)) ((C u.1.index).width u.1.layer)
        u.1 u.2) (encProd (encWiringMLEQuery I encI) encNat) encNat := by
  let encQ := encWiringMLEQuery I encI
  have hq := fst encQ encNat
  have hj := snd encQ encNat
  have hi := encWiringMLEQuery_layer_polyTime I encI hq
  have hidx := encWiringMLEQuery_index_polyTime I encI hq
  have hp := encWiringMLEQuery_modulus_polyTime I encI hq
  have hIn := hu.width_polyTime.comp (hidx.prod hi)
  have hOut := hu.width_polyTime.comp (hidx.prod (unary_add' hi (const 1)))
  have hn := binary_two_pow.comp hIn
  have ha := binaryWord_polyTime hOut (binary_div' (binary_div' hj hn) hn)
  have hb := binaryWord_polyTime hIn (binary_mod' (binary_div' hj hn) hn)
  have hc := binaryWord_polyTime hIn (binary_mod' hj hn)
  have hwire := hw.comp (encWiringQuery_mk_polyTime I encI hidx
    (encWiringMLEQuery_gate_polyTime I encI hq) hi ha hb hc)
  exact ite' hwire (binary_mod' (binary_mul'
    (binary_mul' (basisMod_pt hp ha (encWiringMLEQuery_z_polyTime I encI hq))
      (basisMod_pt hp hb (encWiringMLEQuery_y_polyTime I encI hq)))
    (basisMod_pt hp hc (encWiringMLEQuery_w_polyTime I encI hq))) (binary_max' hp (const 1)))
    (const 0)

private theorem wiringTripleCount_pt (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun q : WiringMLEQuery I => (C q.index).wiringTripleCount q.layer)
      (encWiringMLEQuery I encI) encNat := by
  have hi := encWiringMLEQuery_layer_polyTime I encI id'
  have hidx := encWiringMLEQuery_index_polyTime I encI id'
  have hn := binary_two_pow.comp (hu.width_polyTime.comp (hidx.prod hi))
  have hm := binary_two_pow.comp (hu.width_polyTime.comp (hidx.prod (unary_add' hi (const 1))))
  exact binary_mul' (binary_mul' hm hn) hn

/-- The native machine runs in time polynomial in the query length times the number of wiring
triples, and in space polynomial in the query length. The triple count may be exponential in
that length. The boolean wiring program is the one supplied by log-space uniformity. -/
theorem computableInO_evalWiringByEnumeration (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    (hw : ComputableInLogSpace wiring (encWiringQuery I encI) encBool) :
    ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ComputableInO (evalWiringByEnumeration C wiring) (encWiringMLEQuery I encI) encNat
        (fun q => ((C q.index).wiringTripleCount q.layer + 1) *
          P ((encWiringMLEQuery I encI q).length))
        (fun q => P ((encWiringMLEQuery I encI q).length)) := by
  let encQ := encWiringMLEQuery I encI
  let count (q : WiringMLEQuery I) := (C q.index).wiringTripleCount q.layer
  have hcount := wiringTripleCount_pt hu
  have hmod := binary_max' (encWiringMLEQuery_modulus_polyTime I encI id') (const 1)
  have ht := wiringTerm_pt hu hw.computableInPolyTime
  obtain ⟨p, hp, hmono, hstep⟩ := exists_mono_poly_cert ht
  let bound (q : WiringMLEQuery I) := p (2 * (encQ q).length + 1 + (encNat (count q)).length)
  have hlen (q : WiringMLEQuery I) (i : ℕ) (hi : i < count q) :
      (encProd encQ encNat (q, i)).length ≤
        2 * (encQ q).length + 1 + (encNat (count q)).length := by
    simp only [length_encProd]
    have := length_encNat_mono hi.le
    omega
  obtain ⟨a, d, heval⟩ := exists_computableInO_modSum hmod hcount (NativeCertificate.ofPolyTime ht)
    (fun q => by omega)
    (fun q i _ => by
      dsimp only [wiringTerm]
      split <;> first | exact Nat.mod_lt _ (by omega) | omega)
    bound bound (fun q i hi => (hstep (q, i)).1.trans (hmono (hlen q i hi)))
    (fun q i hi => (hstep (q, i)).2.trans (hmono (hlen q i hi)))
  have hcountLen := hcount.polyBounded_length
  have hsize : PolyBounded (fun q => (encQ q).length) (fun q =>
      2 * (encQ q).length + 1 + (encNat (count q)).length) :=
    ((((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add hcountLen)
  have hb := (PolyBounded.of_polynomiallyBounded id hp).comp hsize
  obtain ⟨b, e, hbe⟩ := hb.exists_le
  refine ⟨fun n => a * (n + 1) ^ d + b * (n + 1) ^ e, by fun_prop,
    heval.mono_le (fun q => Nat.mul_le_mul_left _ (Nat.add_le_add_left (hbe q) _))
      (fun q => Nat.add_le_add_left (hbe q) _)⟩

end Runtime

end Cslib.Interactive.GKR
