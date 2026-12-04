/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Burmester–Desmedt Two-Round Group Key Agreement: Word-Level Operations and Transcripts

Bridges the algebraic core in `CslibFrontier/Crypto/Protocols/BurmesterDesmedt.lean` to
`PrimeOrderGroupFamily` and `DecodablePrimeOrderGroupFamily`: defines word-level arithmetic
(`bdWordZero`, `bdWordNeg`, `bdWordSub`), cyclic list rotations (`bdRotateLeft1`,
`bdRotateRight1`), word-level round-1 shares (`bdWordRound1`), round-2 broadcasts (`bdWordRound2`),
group key computation (`bdWordGroupKey`), per-party key derivation (`bdWordDeriveKey`), canonical
transcript validation (`bdIsValidWordList`), PPT execution samplers (`bdWordRealRun`,
`bdWordIdealRun`), and both typed (`BDPassiveInput`, `BDPassiveDistinguisher`) and word-level
(`BDWordInput`, `BDWordDistinguisher`) distinguisher interfaces.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey`: word-level Burmester–Desmedt
  protocol operations.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdIsValidWordList`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdDecodeShareMap`: canonical element validation and
  decoding on `DecodablePrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordRealRun`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordIdealRun`: uniform strict-PPT real and ideal
  transcript-key generators using `sampleExp`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveDistinguisher`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordInput`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordDistinguisher`: typed and word-level passive
  distinguisher interfaces.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound1`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordRound2`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordGroupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdWordDeriveKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.computableInPolyTime_bdIsValidWordList`:
  polynomial-time certificates for the word-level algorithms.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordDeriveKey_honest_eq_bdWordGroupKey`:
  completeness of `bdWordDeriveKey` bridged directly to `deriveKey_honest_eq_groupKey`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.isPPTOn_bdWordRealRun`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.isPPTOn_bdWordIdealRun`: uniform strict-PPT certificates
  for the real and ideal transcript-key samplers.

## References

* M. Burmester and Y. Desmedt, *A Secure and Efficient Conference Key Distribution System*,
  EUROCRYPT 1994.
* J. Katz and M. Yung, *Scalable Protocols for Authenticated Group Key Exchange*, CRYPTO 2003.
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Word-level group arithmetic and cyclic rotations -/

section Arithmetic

/-- Encoded identity element of `F.Carrier d`, computed as `0 • g`. -/
@[expose] def bdWordZero (F : PrimeOrderGroupFamily) (d : F.Desc) : List Bool :=
  F.smul (d, 0, F.encode d (F.generator d))

/-- `bdWordZero` encodes the additive identity `0 : F.Carrier d`. -/
@[simp] theorem bdWordZero_encode (F : PrimeOrderGroupFamily) (d : F.Desc) :
    bdWordZero F d = F.encode d 0 := by
  simp [bdWordZero, F.smul_encode]

/-- Encoded negation `-x` computed on words as `(F.order d - 1) • x`. -/
@[expose] def bdWordNeg (F : PrimeOrderGroupFamily) (d : F.Desc) (xW : List Bool) : List Bool :=
  F.smul (d, F.order d - 1, xW)

/-- `bdWordNeg` encodes `-x` for any `x : F.Carrier d`. -/
@[simp] theorem bdWordNeg_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (x : F.Carrier d) :
    bdWordNeg F d (F.encode d x) = F.encode d (-x) := by
  have hpos : 1 ≤ F.order d := (F.prime_order d).pos
  have hcast : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_self, zero_sub]
  simp [bdWordNeg, F.smul_encode, hcast]

/-- Encoded difference `x - y` computed on words. -/
@[expose] def bdWordSub (F : PrimeOrderGroupFamily) (d : F.Desc) (xW yW : List Bool) : List Bool :=
  F.add (d, xW, bdWordNeg F d yW)

/-- `bdWordSub` encodes `x - y` for any `x y : F.Carrier d`. -/
@[simp] theorem bdWordSub_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (x y : F.Carrier d) :
    bdWordSub F d (F.encode d x) (F.encode d y) = F.encode d (x - y) := by
  simp [bdWordSub, F.add_encode, sub_eq_add_neg]

/-- `bdWordZero` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordZero (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc}
    (hd : ComputableInPolyTime d enc F.encDesc) :
    ComputableInPolyTime (fun a => bdWordZero F (d a)) enc encBits := by
  unfold bdWordZero
  fun_prop

/-- Compositional polynomial-time certificate for `bdWordNeg`. -/
@[fun_prop] theorem computableInPolyTime_bdWordNeg (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {xW : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime xW enc encBits) :
    ComputableInPolyTime (fun a => bdWordNeg F (d a) (xW a)) enc encBits := by
  unfold bdWordNeg
  exact F.computableInPolyTime_smul.comp
    (hd.prod (((F.computableInPolyTime_order.comp hd).binary_sub' (.const 1)).prod hx))

/-- Compositional polynomial-time certificate for `bdWordSub`. -/
@[fun_prop] theorem computableInPolyTime_bdWordSub (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {xW yW : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime xW enc encBits)
    (hy : ComputableInPolyTime yW enc encBits) :
    ComputableInPolyTime (fun a => bdWordSub F (d a) (xW a) (yW a)) enc encBits := by
  unfold bdWordSub
  fun_prop

end Arithmetic

/-- Cyclic left rotation by one position on lists. -/
@[expose] def bdRotateLeft1 {α : Type} (xs : List α) : List α :=
  match xs with
  | [] => []
  | hd :: tl => tl ++ [hd]

/-- Cyclic right rotation by one position on lists, using `fallback` only in vacuous branches. -/
@[expose] def bdRotateRight1 {α : Type} (fallback : α) (xs : List α) : List α :=
  match xs with
  | [] => []
  | _ :: _ => [xs.getD (xs.length - 1) fallback] ++ xs.take (xs.length - 1)

@[simp] theorem bdRotateLeft1_length {α : Type} (xs : List α) :
    (bdRotateLeft1 xs).length = xs.length := by
  cases xs <;> simp [bdRotateLeft1]

@[simp] theorem bdRotateRight1_length {α : Type} (fallback : α) (xs : List α) :
    (bdRotateRight1 fallback xs).length = xs.length := by
  cases xs <;> simp [bdRotateRight1, List.length_take]

theorem bdRotateLeft1_getElem {α : Type} {xs : List α} (i : ℕ) (hi : i < xs.length) :
    (bdRotateLeft1 xs)[i]'(by simpa [bdRotateLeft1_length] using hi) =
      xs[(i + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  cases xs with
  | nil => simp at hi
  | cons hd tl =>
    simp only [bdRotateLeft1, List.length_cons] at hi ⊢
    by_cases hlt : i < tl.length
    · have hmod : (i + 1) % (tl.length + 1) = i + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hlt)
      simp [List.getElem_append_left hlt, hmod]
    · have hieq : i = tl.length := by omega
      subst hieq
      simp [List.getElem_append_right (le_refl _)]

theorem bdRotateRight1_getElem {α : Type} (fallback : α) {xs : List α}
    (i : ℕ) (hi : i < xs.length) :
    (bdRotateRight1 fallback xs)[i]'(by simpa [bdRotateRight1_length] using hi) =
      xs[(i + xs.length - 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  cases xs with
  | nil => simp at hi
  | cons hd tl =>
    simp only [bdRotateRight1, List.length_cons, Nat.add_sub_cancel, List.singleton_append] at hi ⊢
    cases i with
    | zero =>
      simp [List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt (by omega : tl.length < tl.length + 1)]
    | succ k =>
      have hk : k < tl.length := by omega
      have hmod : (k + 1 + (tl.length + 1) - 1) % (tl.length + 1) = k := by
        rw [show k + 1 + (tl.length + 1) - 1 = k + 1 * (tl.length + 1) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_cons_succ, List.getElem_take]
      congr 1
      exact hmod.symm

theorem bdRotateLeft1_eq_ite {α : Type} (fallback : α) (xs : List α) :
    bdRotateLeft1 xs = if xs.isEmpty then [] else xs.tail ++ [xs.headD fallback] := by
  cases xs <;> simp [bdRotateLeft1]

theorem bdRotateRight1_eq_ite {α : Type} (fallback : α) (xs : List α) :
    bdRotateRight1 fallback xs =
      if xs.isEmpty then [] else [xs.getD (xs.length - 1) fallback] ++ xs.take (xs.length - 1) := by
  cases xs <;> simp [bdRotateRight1]

/-- `bdRotateLeft1` is computable in polynomial time for any element encoding. -/
@[fun_prop] theorem computableInPolyTime_bdRotateLeft1 {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {xs : γ → List α} (fallback : α)
    (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun x => bdRotateLeft1 (xs x)) encIn (encList encA) := by
  simp_rw [bdRotateLeft1_eq_ite fallback]
  refine ComputableInPolyTime.ite' ((ComputableInPolyTime.listIsEmpty' encA).comp hxs)
    (ComputableInPolyTime.const []) ?_
  have htail := (ComputableInPolyTime.listTail encA).comp hxs
  have hhd := ComputableInPolyTime.listHeadDWithInput hxs (ComputableInPolyTime.const fallback)
  have hsin := (ComputableInPolyTime.cons encA).comp (hhd.prod (ComputableInPolyTime.const []))
  exact (ComputableInPolyTime.listAppend encA).comp (htail.prod hsin)

/-- `bdRotateRight1` is computable in polynomial time for any element encoding. -/
@[fun_prop] theorem computableInPolyTime_bdRotateRight1 {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {xs : γ → List α} (fallback : α)
    (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun x => bdRotateRight1 fallback (xs x)) encIn (encList encA) := by
  simp_rw [bdRotateRight1_eq_ite fallback]
  refine ComputableInPolyTime.ite' ((ComputableInPolyTime.listIsEmpty' encA).comp hxs)
    (ComputableInPolyTime.const []) ?_
  have hlen : ComputableInPolyTime (fun x => (xs x).length - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_list' hxs)
      (ComputableInPolyTime.const 1)
  have hlast := ComputableInPolyTime.listGetDWithInput hxs hlen fallback
  have htake := ComputableInPolyTime.listTakeWithInput hxs hlen
  exact (ComputableInPolyTime.cons encA).comp (hlast.prod htake)

/-! ### Word-level round 1, round 2, and group key -/

section ProtocolWords

/-- Encoded round-1 public share `r • g` for scalar `r : ℕ`. -/
@[expose] def bdWordRound1Share (F : PrimeOrderGroupFamily) (d : F.Desc) (rVal : ℕ) :
    List Bool :=
  F.smul (d, rVal, F.encode d (F.generator d))

/-- Encoded list of round-1 shares from party exponent list `rs`. -/
@[expose] def bdWordRound1 (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ) :
    List (List Bool) :=
  rs.map (bdWordRound1Share F d)

/-- Encoded round-2 broadcast `r • (zNext - zPrev)`. -/
@[expose] def bdWordRound2Share (F : PrimeOrderGroupFamily) (d : F.Desc) (rVal : ℕ)
    (zPrevW zNextW : List Bool) : List Bool :=
  F.smul (d, rVal, bdWordSub F d zNextW zPrevW)

/-- Encoded list of round-2 broadcasts from party exponent list `rs` and round-1 shares `zs`. -/
@[expose] def bdWordRound2 (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ)
    (zs : List (List Bool)) : List (List Bool) :=
  (rs.zip ((bdRotateRight1 [] zs).zip (bdRotateLeft1 zs))).map fun p =>
    let (rVal, (zPrevW, zNextW)) := p
    bdWordRound2Share F d rVal zPrevW zNextW

/-- Encoded target group key `(∑ k, r_k * r_{k+1}) • g` computed from exponent list `rs`. -/
@[expose] def bdWordGroupKey (F : PrimeOrderGroupFamily) (d : F.Desc) (rs : List ℕ) : List Bool :=
  let q := F.order d
  let s := (rs.zip (bdRotateLeft1 rs)).foldl (fun acc p => (acc + p.1 * p.2) % q) 0
  F.smul (d, s, F.encode d (F.generator d))

/-- `bdWordRound1Share` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound1Share (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rVal : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rVal enc encNat) :
    ComputableInPolyTime (fun a => bdWordRound1Share F (d a) (rVal a)) enc encBits := by
  unfold bdWordRound1Share
  fun_prop

/-- `bdWordRound1` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound1 (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) :
    ComputableInPolyTime (fun a => bdWordRound1 F (d a) (rs a)) enc (encList encBits) := by
  unfold bdWordRound1
  refine ComputableInPolyTime.mapWith (f := fun p : F.Desc × ℕ => bdWordRound1Share F p.1 p.2)
    ?_ hd hrs
  exact computableInPolyTime_bdWordRound1Share F (by fun_prop) (by fun_prop)

/-- `bdWordRound2Share` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound2Share (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rVal : α → ℕ}
    {zPrevW zNextW : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rVal enc encNat)
    (hp : ComputableInPolyTime zPrevW enc encBits)
    (hn : ComputableInPolyTime zNextW enc encBits) :
    ComputableInPolyTime (fun a => bdWordRound2Share F (d a) (rVal a) (zPrevW a) (zNextW a))
      enc encBits := by
  unfold bdWordRound2Share
  fun_prop

/-- `bdWordRound2` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordRound2 (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    {zs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hzs : ComputableInPolyTime zs enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordRound2 F (d a) (rs a) (zs a)) enc (encList encBits) := by
  unfold bdWordRound2
  have hpairs : ComputableInPolyTime
      (fun a => (rs a).zip ((bdRotateRight1 [] (zs a)).zip (bdRotateLeft1 (zs a))))
      enc (encList (encProd encNat (encProd encBits encBits))) :=
    (ComputableInPolyTime.zip encNat (encProd encBits encBits)).comp
      (hrs.prod ((ComputableInPolyTime.zip encBits encBits).comp
        ((computableInPolyTime_bdRotateRight1 ([] : List Bool) hzs).prod
          (computableInPolyTime_bdRotateLeft1 ([] : List Bool) hzs))))
  refine ComputableInPolyTime.mapWith
    (f := fun p : F.Desc × (ℕ × List Bool × List Bool) =>
      bdWordRound2Share F p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ hd hpairs
  exact computableInPolyTime_bdWordRound2Share F (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

private theorem computableInPolyTime_bdWordGroupKeyScalar (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.Desc × List ℕ =>
        (x.2.zip (bdRotateLeft1 x.2)).foldl (fun acc p => (acc + p.1 * p.2) % F.order x.1) 0)
      (encProd F.encDesc (encList encNat)) encNat := by
  let E := encProd F.encDesc (encList encNat)
  let step : ℕ → ℕ → ℕ × ℕ → ℕ := fun q acc p => (acc + p.1 * p.2) % q
  have hpar : ComputableInPolyTime (fun x : F.Desc × List ℕ => F.order x.1) E encNat :=
    F.computableInPolyTime_order.comp (by fun_prop)
  have hlist : ComputableInPolyTime (fun x : F.Desc × List ℕ => x.2.zip (bdRotateLeft1 x.2)) E
      (encList (encProd encNat encNat)) :=
    (ComputableInPolyTime.zip encNat encNat).comp
      ((by fun_prop : ComputableInPolyTime (fun x : F.Desc × List ℕ => x.2) E (encList encNat)).prod
        (computableInPolyTime_bdRotateLeft1 (0 : ℕ) (by fun_prop)))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => step p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' (by fun_prop)
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop)))
      (by fun_prop)
  obtain ⟨c, k, hord⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  have hsize : PolyBounded (fun x : F.Desc × List ℕ => (E x).length)
      (fun x : F.Desc × List ℕ => c * ((F.encDesc x.1).length + 1) ^ k) :=
    PolyBounded.of_forall_le c k fun x => by
      have hsub : (F.encDesc x.1).length ≤ (E x).length := by
        dsimp only [E]; enc_len
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  refine ComputableInPolyTime.foldlWith_inv hpar hlist (ComputableInPolyTime.const 0) hstep
    (fun x acc => acc < F.order x.1) (fun x => (F.prime_order x.1).pos)
    (fun x acc a _ _ => Nat.mod_lt _ (F.prime_order x.1).pos) hsize ?_
  intro x acc hlt
  have hsub : (F.encDesc x.1).length ≤ (E x).length := by
    dsimp only [E]; enc_len
  exact ((length_encNat_mono (Nat.le_of_lt hlt)).trans (hord x.1)).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))

/-- `bdWordGroupKey` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordGroupKey (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {rs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hrs : ComputableInPolyTime rs enc (encList encNat)) :
    ComputableInPolyTime (fun a => bdWordGroupKey F (d a) (rs a)) enc encBits := by
  unfold bdWordGroupKey
  exact F.computableInPolyTime_smul.comp
    (hd.prod (((computableInPolyTime_bdWordGroupKeyScalar F).comp (hd.prod hrs)).prod
      (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)))

end ProtocolWords

/-! ### Bridging word-level round 1, round 2, and group key to `BurmesterDesmedt.lean` -/

section WordBridge

theorem bdWordRound1_encode (F : PrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    bdWordRound1 F d (List.ofFn fun i : Fin m => (r (i : ZMod m)).val) =
      List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m)) := by
  apply List.ext_getElem (by simp [bdWordRound1])
  intro i hi hi'
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, ZMod.natCast_zmod_val, round1Pub]

private theorem zmod_cast_succ_mod {m : ℕ} (i : ℕ) :
    (((i + 1) % m : ℕ) : ZMod m) = (i : ZMod m) + 1 := by
  rw [ZMod.natCast_mod]
  push_cast
  rfl

private theorem zmod_cast_pred_mod {m : ℕ} [NeZero m] {i : ℕ} (hi : i < m) :
    (((i + m - 1) % m : ℕ) : ZMod m) = (i : ZMod m) - 1 := by
  rw [ZMod.natCast_mod, show i + m - 1 = i + (m - 1) by omega, Nat.cast_add,
    Nat.cast_sub (NeZero.pos m), ZMod.natCast_self]
  simp [sub_eq_add_neg]

theorem bdWordRound2_encode (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    let zs := bdWordRound1 F d rs
    bdWordRound2 F d rs zs =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  intro rs zs
  have hlen : (bdWordRound2 F d rs zs).length = m := by simp [bdWordRound2, rs, zs, bdWordRound1]
  apply List.ext_getElem (by simp [hlen])
  intro i hi hi'
  have him : i < m := by simpa [hlen] using hi
  have hl := bdRotateLeft1_getElem (xs := zs) i (by simp [zs, bdWordRound1, rs, him])
  have hr := bdRotateRight1_getElem ([] : List Bool) (xs := zs) i
    (by simp [zs, bdWordRound1, rs, him])
  simp only [bdWordRound2, List.getElem_map, List.getElem_zip, List.getElem_ofFn, rs, zs] at hl hr ⊢
  rw [hr, hl]
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, ZMod.natCast_zmod_val, bdWordRound2Share, bdWordSub_encode, round1Pub,
    round2OfPub, List.length_map, List.length_ofFn]
  rw [zmod_cast_succ_mod, zmod_cast_pred_mod him]

private theorem foldl_bdWordGroupKeyScalar {m q : ℕ} [NeZero m] [NeZero q]
    (r : ZMod m → ZMod q) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    (((rs.zip (bdRotateLeft1 rs)).foldl (fun acc p => (acc + p.1 * p.2) % q) 0 : ℕ) : ZMod q) =
      ∑ k : ZMod m, r k * r (k + 1) := by
  intro rs
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      ((l.foldl (fun acc p => (acc + p.1 * p.2) % q) init : ℕ) : ZMod q) =
        (init : ZMod q) + (l.map fun p => ((p.1 : ZMod q) * (p.2 : ZMod q))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, add_assoc]
  rw [hfold, Nat.cast_zero, zero_add]
  have hlist : (rs.zip (bdRotateLeft1 rs)).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin m => r (i : ZMod m) * r ((i : ZMod m) + 1) := by
    apply List.ext_getElem (by simp [rs])
    intro i hi hi'
    have him : i < m := by simpa [rs] using hi
    have hl := bdRotateLeft1_getElem (xs := rs) i (by simp [rs, him])
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [hl]
    simp only [rs, List.getElem_ofFn, ZMod.natCast_zmod_val, List.length_ofFn]
    congr 1
    simp
  rw [hlist, List.sum_ofFn]
  cases m with
  | zero => cases NeZero.ne 0 rfl
  | succ k =>
    refine Finset.sum_congr rfl fun (x : ZMod (k + 1)) _ => ?_
    change r ((x.val : ℕ) : ZMod (k + 1)) * r (((x.val : ℕ) : ZMod (k + 1)) + 1) = r x * r (x + 1)
    rw [ZMod.natCast_zmod_val x]

theorem bdWordGroupKey_encode (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun i : Fin m => (r (i : ZMod m)).val
    bdWordGroupKey F d rs = F.encode d (groupKey (F.generator d) r) := by
  intro rs
  dsimp only [bdWordGroupKey]
  rw [F.smul_encode, foldl_bdWordGroupKeyScalar]
  rfl

end WordBridge

/-! ### Decodable validation and per-party key derivation -/

section DecodableBridge

/-- Gated addition over a `DecodablePrimeOrderGroupFamily`: returns `F.add (d, acc, w)` when both
`acc` and `w` are canonical element encodings, otherwise leaves `acc` unchanged. -/
@[expose] def bdWordGatedAdd (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (acc w : List Bool) : List Bool :=
  if F.isElem (d, acc) && F.isElem (d, w) then F.add (d, acc, w) else acc

theorem bdWordGatedAdd_isElem (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    {acc w : List Bool} (hacc : F.isElem (d, acc) = true) :
    F.isElem (d, bdWordGatedAdd F d acc w) = true := by
  by_cases hw : F.isElem (d, w) = true
  · obtain ⟨x, _, hx⟩ := F.exists_decode_eq_some_of_isElem hacc
    obtain ⟨y, _, hy⟩ := F.exists_decode_eq_some_of_isElem hw
    simp [bdWordGatedAdd, ← hx, ← hy, F.add_encode]
  · simp [bdWordGatedAdd, hacc, hw]

theorem bdWordGatedAdd_encode (F : DecodablePrimeOrderGroupFamily) {d : F.Desc}
    (x y : F.Carrier d) :
    bdWordGatedAdd F d (F.encode d x) (F.encode d y) = F.encode d (x + y) := by
  simp [bdWordGatedAdd, F.isElem_encode, F.add_encode]

/-- `bdWordGatedAdd` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdWordGatedAdd (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {acc w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hacc : ComputableInPolyTime acc enc encBits)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bdWordGatedAdd F (d a) (acc a) (w a)) enc encBits := by
  unfold bdWordGatedAdd
  refine ComputableInPolyTime.ite'
    (ComputableInPolyTime.bool_and'
      (F.computableInPolyTime_isElem.comp (hd.prod hacc))
      (F.computableInPolyTime_isElem.comp (hd.prod hw)))
    (F.computableInPolyTime_add.comp (hd.prod (hacc.prod hw)))
    hacc

/-- Gated word-level sum of a list of encoded group elements. -/
@[expose] def bdWordGatedSum (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ws : List (List Bool)) : List Bool :=
  ws.foldl (bdWordGatedAdd F d) (bdWordZero F.toPrimeOrderGroupFamily d)

theorem bdWordGatedSum_encode_ofFn (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (f : Fin m → F.Carrier d) :
    bdWordGatedSum F d (List.ofFn fun i => F.encode d (f i)) = F.encode d (∑ i : Fin m, f i) := by
  unfold bdWordGatedSum
  have hfold : ∀ (l : List (F.Carrier d)) (init : F.Carrier d),
      (l.map (F.encode d)).foldl (bdWordGatedAdd F d) (F.encode d init) =
        F.encode d (init + l.sum) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, bdWordGatedAdd_encode, List.sum_cons, ih,
        add_assoc]
  have hmap : List.map (fun i => F.encode d (f i)) (List.finRange m) =
      (List.finRange m |>.map f).map (F.encode d) := by
    simp [List.map_map, Function.comp_def]
  rw [List.ofFn_eq_map, hmap, bdWordZero_encode, hfold, zero_add]
  congr 1

/-- `bdWordGatedSum` is computable in polynomial time for any group description and word list. -/
@[fun_prop] theorem computableInPolyTime_bdWordGatedSum (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {ws : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hws : ComputableInPolyTime ws enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordGatedSum F (d a) (ws a)) enc encBits := by
  have hcore : ComputableInPolyTime (fun p : F.Desc × List (List Bool) => bdWordGatedSum F p.1 p.2)
      (encProd F.encDesc (encList encBits)) encBits := by
    unfold bdWordGatedSum
    let E := encProd F.encDesc (encList encBits)
    obtain ⟨c, k, hbound⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
    have hstep : ComputableInPolyTime
        (fun q : (F.Desc × List Bool) × List Bool => bdWordGatedAdd F q.1.1 q.1.2 q.2)
        (encProd (encProd F.encDesc encBits) encBits) encBits :=
      computableInPolyTime_bdWordGatedAdd F (by fun_prop) (by fun_prop) (by fun_prop)
    have hsize : PolyBounded (fun x : F.Desc × List (List Bool) => (E x).length)
        (fun x : F.Desc × List (List Bool) => c * ((F.encDesc x.1).length + 1) ^ k) :=
      PolyBounded.of_forall_le c k fun x => by
        have hsub : (F.encDesc x.1).length ≤ (E x).length := by
          dsimp only [E]; enc_len
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    refine ComputableInPolyTime.foldlWith_inv (by fun_prop) (by fun_prop)
      (computableInPolyTime_bdWordZero F.toPrimeOrderGroupFamily (by fun_prop)) hstep
      (fun x acc => F.isElem (x.1, acc) = true)
      (fun x => by simp [bdWordZero_encode, F.isElem_encode])
      (fun x acc _ _ hacc => bdWordGatedAdd_isElem F hacc) hsize ?_
    intro x acc hacc
    obtain ⟨g, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hacc
    have hsub : (F.encDesc x.1).length ≤ (E x).length := by
      dsimp only [E]; enc_len
    exact (hbound x.1 g).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
  exact hcore.comp (hd.prod hws)

/-- Word-level per-party key derivation for party `i` from local secret scalar `rVal` and word
lists `zs`, `xs`, computed in polynomial time and bridged directly to `deriveKey`. -/
@[expose] def bdWordDeriveKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (rVal i : ℕ)
    (zs xs : List (List Bool)) : List Bool :=
  let m := zs.length
  let zNext := zs.getD ((i + 1) % m) []
  let head := F.smul (d, m, F.smul (d, rVal, zNext))
  let xsTail := (xs.drop (i + 1) ++ xs.take i).reverse.zipIdx.map fun p =>
    F.smul (d, p.2 + 1, p.1)
  bdWordGatedAdd F d head (bdWordGatedSum F d xsTail)

/-- `bdWordDeriveKey` is computable in polynomial time (`i` in unary, `rVal` in binary). -/
@[fun_prop] theorem computableInPolyTime_bdWordDeriveKey (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {rVal i : α → ℕ} {zs xs : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime rVal enc encNat)
    (hi : ComputableInPolyTime i enc encUnary)
    (hzs : ComputableInPolyTime zs enc (encList encBits))
    (hxs : ComputableInPolyTime xs enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdWordDeriveKey F (d a) (rVal a) (i a) (zs a) (xs a))
      enc encBits := by
  unfold bdWordDeriveKey
  have hmU : ComputableInPolyTime (fun a => (zs a).length) enc encUnary :=
    ComputableInPolyTime.length_list' hzs
  have hidx : ComputableInPolyTime (fun a => (i a + 1) % (zs a).length) enc encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_add' hi (.const 1)) hmU
  have hzNext := ComputableInPolyTime.listGetDWithInput hzs hidx ([] : List Bool)
  have hhead : ComputableInPolyTime
      (fun a => F.smul (d a, (zs a).length, F.smul (d a, rVal a,
        (zs a).getD ((i a + 1) % (zs a).length) []))) enc encBits :=
    F.computableInPolyTime_smul.comp (hd.prod ((ComputableInPolyTime.unary_to_binary.comp hmU).prod
      (F.computableInPolyTime_smul.comp (hd.prod (hr.prod hzNext)))))
  have hdrop := ComputableInPolyTime.listDropWithInput hxs
    (ComputableInPolyTime.unary_add' hi (.const 1))
  have htake := ComputableInPolyTime.listTakeWithInput hxs hi
  have hrev := (ComputableInPolyTime.listReverse encBits).comp
    ((ComputableInPolyTime.listAppend encBits).comp (hdrop.prod htake))
  have hzip : ComputableInPolyTime
      (fun a => ((xs a).drop (i a + 1) ++ (xs a).take (i a)).reverse.zipIdx)
      enc (encList (encProd encBits encUnary)) :=
    (ComputableInPolyTime.zipIdx encBits).comp hrev
  have htail : ComputableInPolyTime
      (fun a => (((xs a).drop (i a + 1) ++ (xs a).take (i a)).reverse.zipIdx).map fun p =>
        F.smul (d a, p.2 + 1, p.1)) enc (encList encBits) := by
    refine ComputableInPolyTime.mapWith
      (f := fun q : F.Desc × (List Bool × ℕ) => F.smul (q.1, q.2.2 + 1, q.2.1)) ?_ hd hzip
    exact F.computableInPolyTime_smul.comp
      ((ComputableInPolyTime.fst F.encDesc (encProd encBits encUnary)).prod
        ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (by fun_prop) (.const 1))).prod (by fun_prop)))
  exact computableInPolyTime_bdWordGatedAdd F hd hhead
    (computableInPolyTime_bdWordGatedSum F hd htail)

private theorem bdWordDeriveKey_tail_eq (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) (i : Fin m) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    let zs := bdWordRound1 F d rs
    let xs := bdWordRound2 F d rs zs
    (xs.drop (i.val + 1) ++ xs.take i.val).reverse.zipIdx.map (fun p => F.smul (d, p.2 + 1, p.1)) =
      List.ofFn fun k : Fin (m - 1) =>
        F.encode d (((k.val + 1 : ℕ) : ZMod (F.order d)) •
          round2OfPub r (round1Pub (F.generator d) r)
            ((i : ZMod m) + ((m - 1 - k.val : ℕ) : ZMod m))) := by
  intro rs zs xs
  have hxs : xs = List.ofFn fun j : Fin m =>
      F.encode d (round2OfPub r (round1Pub (F.generator d) r) (j : ZMod m)) :=
    bdWordRound2_encode F d r
  have hlenX : xs.length = m := by simp [xs, hxs]
  have him : i.val < m := i.isLt
  have hlen_sub : (xs.drop (i.val + 1) ++ xs.take i.val).length = m - 1 := by
    simp only [List.length_append, List.length_drop, List.length_take, hlenX,
      Nat.min_eq_left him.le]
    omega
  let l := (xs.drop (i.val + 1) ++ xs.take i.val).reverse
  have hlen_l : l.length = m - 1 := by simp only [l, List.length_reverse, hlen_sub]
  apply List.ext_getElem
  · rw [List.length_map, List.length_zipIdx, hlen_l, List.length_ofFn]
  intro k hk hk'
  have hkm : k < m - 1 := by
    rw [List.length_map, List.length_zipIdx, hlen_l] at hk
    exact hk
  have hidx : l[k]'(by simp [hlen_l, hkm]) =
      (xs.drop (i.val + 1) ++ xs.take i.val)[m - 2 - k]'(by omega) := by
    simp only [l, List.getElem_reverse, hlen_sub]
    congr 1
  have hxs_at : (xs.drop (i.val + 1) ++ xs.take i.val)[m - 2 - k]'(by omega) =
      F.encode d (round2OfPub r (round1Pub (F.generator d) r)
        ((i : ZMod m) + ((m - 1 - k : ℕ) : ZMod m))) := by
    by_cases hright : m - 2 - k < m - (i.val + 1)
    · have hpos : m - 2 - k < (xs.drop (i.val + 1)).length := by simp [hlenX]; omega
      rw [List.getElem_append_left hpos, List.getElem_drop]
      simp only [hxs, List.getElem_ofFn]
      congr 2
      have hsum : (i.val + 1 + (m - 2 - k) : ℕ) = i.val + (m - 1 - k) := by omega
      push_cast [hsum]; rfl
    · have hpos : (xs.drop (i.val + 1)).length ≤ m - 2 - k := by simp [hlenX]; omega
      rw [List.getElem_append_right hpos, List.getElem_take]
      simp only [hxs, List.getElem_ofFn, List.length_drop, List.length_ofFn]
      congr 2
      have hsum : m - 2 - k - (m - (i.val + 1)) + m = i.val + (m - 1 - k) := by omega
      have hmod_nat : (m - 2 - k - (m - (i.val + 1))) % m = (i.val + (m - 1 - k)) % m := by
        rw [← Nat.add_mod_right _ m, hsum]
      rw [← ZMod.natCast_mod, hmod_nat, ZMod.natCast_mod]
      push_cast; rfl
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]
  rw [hidx, hxs_at, F.smul_encode]

/-- Completeness bridge: for any `m ≥ 1`, any `r : ZMod m → ZMod (F.order d)`, honest word lists
`zs = bdWordRound1` and `xs = bdWordRound2`, and every party `i : Fin m`, `bdWordDeriveKey` outputs
the exact encoding of `groupKey (F.generator d) r` (matching `bdWordGroupKey`). -/
theorem bdWordDeriveKey_honest_eq_bdWordGroupKey (F : DecodablePrimeOrderGroupFamily)
    {m : ℕ} [NeZero m] (d : F.Desc) (r : ZMod m → ZMod (F.order d)) (i : Fin m) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    let zs := bdWordRound1 F.toPrimeOrderGroupFamily d rs
    let xs := bdWordRound2 F.toPrimeOrderGroupFamily d rs zs
    bdWordDeriveKey F d (r (i : ZMod m)).val i.val zs xs =
      bdWordGroupKey F.toPrimeOrderGroupFamily d rs := by
  intro rs zs xs
  rw [bdWordGroupKey_encode]
  have hzs : zs = List.ofFn fun j : Fin m =>
      F.encode d (round1Pub (F.generator d) r (j : ZMod m)) :=
    bdWordRound1_encode F.toPrimeOrderGroupFamily d r
  have hlenZ : zs.length = m := by simp [zs, bdWordRound1, rs]
  have hzNext : zs.getD ((i.val + 1) % m) [] =
      F.encode d (round1Pub (F.generator d) r ((i : ZMod m) + 1)) := by
    have hlt : (i.val + 1) % m < zs.length := by simp [hlenZ, Nat.mod_lt _ i.pos]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [hzs, Option.getD_some, List.getElem_ofFn, zmod_cast_succ_mod]
  have hdrop := bdWordDeriveKey_tail_eq F.toPrimeOrderGroupFamily d r i
  dsimp only [bdWordDeriveKey]
  rw [hlenZ, hzNext, hdrop, F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val,
    bdWordGatedSum_encode_ofFn, bdWordGatedAdd_encode]
  congr 1
  have hrev := Finset.sum_range_reflect
    (fun j => ((m - 1 - j : ℕ) : ZMod (F.order d)) •
      round2OfPub r (round1Pub (F.generator d) r) ((i : ZMod m) + ((j + 1 : ℕ) : ZMod m)))
    (m - 1)
  have hsum_eq : ∑ j ∈ Finset.range (m - 1), ((j + 1 : ℕ) : ZMod (F.order d)) •
      round2OfPub r (round1Pub (F.generator d) r) ((i : ZMod m) + ((m - 1 - j : ℕ) : ZMod m)) =
      ∑ j ∈ Finset.range (m - 1), ((m - 1 - j : ℕ) : ZMod (F.order d)) •
        round2OfPub r (round1Pub (F.generator d) r) ((i : ZMod m) + ((j + 1 : ℕ) : ZMod m)) := by
    rw [← hrev]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m - 1 := Finset.mem_range.mp hj
    have h1 : m - 1 - (m - 1 - 1 - j) = j + 1 := by omega
    have h2 : m - 1 - 1 - j + 1 = m - 1 - j := by omega
    rw [h1, h2]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ((k + 1 : ℕ) : ZMod (F.order d)) •
        round2OfPub r (round1Pub (F.generator d) r)
          ((i : ZMod m) + ((m - 1 - k : ℕ) : ZMod m))) (m - 1), hsum_eq]
  exact deriveKey_honest_eq_groupKey (F.generator d) r (i : ZMod m)

/-- Validation predicate on word lists of length `m`: every entry passes `F.isElem`. -/
@[expose] def bdIsValidWordList (F : DecodablePrimeOrderGroupFamily) (m : ℕ) (d : F.Desc)
    (ws : List (List Bool)) : Bool :=
  (ws.length == m) && ws.all fun w => F.isElem (d, w)

/-- Decode a word list of party elements into `ZMod m → F.Carrier d` with fallback `0`. -/
@[expose] noncomputable def bdDecodeShareMap (F : DecodablePrimeOrderGroupFamily) (m : ℕ)
    (d : F.Desc) (ws : List (List Bool)) : ZMod m → F.Carrier d :=
  fun i => (F.decode d (ws.getD i.val [])).getD 0

theorem bdDecodeShareMap_round1 (F : DecodablePrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    bdDecodeShareMap F m d (bdWordRound1 F.toPrimeOrderGroupFamily d rs) =
      round1Pub (F.generator d) r := by
  intro rs
  funext i
  have hlt : i.val < (bdWordRound1 F.toPrimeOrderGroupFamily d rs).length := by
    simp [bdWordRound1, rs, i.val_lt]
  rw [bdDecodeShareMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hzs : bdWordRound1 F.toPrimeOrderGroupFamily d rs =
      List.ofFn fun j : Fin m => F.encode d (round1Pub (F.generator d) r (j : ZMod m)) :=
    bdWordRound1_encode F.toPrimeOrderGroupFamily d r
  simp only [hzs, Option.getD_some, List.getElem_ofFn, F.decode_encode, ZMod.natCast_zmod_val]

theorem bdIsValidWordList_round1 (F : DecodablePrimeOrderGroupFamily) {m : ℕ}
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) :
    let rs := List.ofFn fun j : Fin m => (r (j : ZMod m)).val
    bdIsValidWordList F m d (bdWordRound1 F.toPrimeOrderGroupFamily d rs) = true := by
  intro rs
  simp [bdIsValidWordList, bdWordRound1, rs, bdWordRound1Share, F.smul_encode,
    List.all_eq_true, F.isElem_encode]

/-- `bdIsValidWordList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bdIsValidWordList (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {d : α → F.Desc} {ws : α → List (List Bool)}
    (hm : ComputableInPolyTime m enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hws : ComputableInPolyTime ws enc (encList encBits)) :
    ComputableInPolyTime (fun a => bdIsValidWordList F (m a) (d a) (ws a)) enc encBool := by
  unfold bdIsValidWordList
  refine ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_list' hws) hm) ?_
  have hall := ComputableInPolyTime.allWith (test := fun p : F.Desc × List Bool => F.isElem p)
    F.computableInPolyTime_isElem hd hws
  simpa using hall

end DecodableBridge

/-! ### Uniform strict-PPT word-level transcript generators and distinguishers -/

section SamplersAndInputs

/-- Sample `m` approximate random exponents via `F.sampleExp n d`. -/
@[expose] noncomputable def bdWordSampleExps (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List ℕ) :=
  OracleComp.replicate m (F.sampleExp n d)

/-- Word-level real transcript-and-key sampler `(round1Words, round2Words, groupKeyWord)`. -/
@[expose] noncomputable def bdWordRealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2 F d rs zs
  let kW := bdWordGroupKey F d rs
  return (zs, xs, kW)

/-- Word-level ideal transcript-and-key sampler replacing the group key by an independent
approximately uniform element `kExp • g`. -/
@[expose] noncomputable def bdWordIdealRun (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List (List Bool) × List (List Bool) × List Bool) := do
  let rs ← bdWordSampleExps F m n d
  let kExp ← F.sampleExp n d
  let zs := bdWordRound1 F d rs
  let xs := bdWordRound2 F d rs zs
  let kW := bdWordRound1Share F d kExp
  return (zs, xs, kW)

/-- Named encoding of `(round1Words, round2Words, candidateKeyWord)`. -/
abbrev encBDWordTuple : (List (List Bool) × List (List Bool) × List Bool) ↪ List Bool :=
  encProd (encList encBits) (encProd (encList encBits) encBits)

/-- `bdWordSampleExps` is uniform strict PPT when `m` is unary polynomial-time computable. -/
theorem isPPTOn_bdWordSampleExps (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {d : α → F.Desc}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc (encList encNat) fun a => bdWordSampleExps F (m a) (n a) (d a) := by
  unfold bdWordSampleExps
  exact IsPPTOn.replicate (F.isPPTOn_sampleExp hn hd) hm

/-- `bdWordRealRun` is uniform strict PPT when `m` is unary polynomial-time computable. -/
theorem isPPTOn_bdWordRealRun (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {d : α → F.Desc}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encBDWordTuple fun a => bdWordRealRun F (m a) (n a) (d a) := by
  have hmap : IsPPTOn enc encBDWordTuple fun a =>
      (fun rs =>
        let zs := bdWordRound1 F (d a) rs
        let xs := bdWordRound2 F (d a) rs zs
        (zs, xs, bdWordGroupKey F (d a) rs)) <$> bdWordSampleExps F (m a) (n a) (d a) := by
    refine IsPPTOn.map_with (isPPTOn_bdWordSampleExps F hm hn hd) ?_
    have hd' : ComputableInPolyTime (fun p : α × List ℕ => d p.1) (encProd enc (encList encNat))
        F.encDesc := hd.comp (by fun_prop)
    have hrs : ComputableInPolyTime (fun p : α × List ℕ => p.2) (encProd enc (encList encNat))
        (encList encNat) := by fun_prop
    have hzs := computableInPolyTime_bdWordRound1 F hd' hrs
    have hxs := computableInPolyTime_bdWordRound2 F hd' hrs hzs
    have hk := computableInPolyTime_bdWordGroupKey F hd' hrs
    exact hzs.prod (hxs.prod hk)
  exact hmap.congr fun _ => by simp only [bdWordRealRun, map_eq_pure_bind]

/-- `bdWordIdealRun` is uniform strict PPT when `m` is unary polynomial-time computable. -/
theorem isPPTOn_bdWordIdealRun (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {m n : α → ℕ} {d : α → F.Desc}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encBDWordTuple fun a => bdWordIdealRun F (m a) (n a) (d a) := by
  refine IsPPTOn.bind_with (isPPTOn_bdWordSampleExps F hm hn hd) ?_
  have hmap : IsPPTOn (encProd enc (encList encNat)) encBDWordTuple fun p =>
      (fun kExp =>
        let zs := bdWordRound1 F (d p.1) p.2
        let xs := bdWordRound2 F (d p.1) p.2 zs
        (zs, xs, bdWordRound1Share F (d p.1) kExp)) <$> F.sampleExp (n p.1) (d p.1) := by
    refine IsPPTOn.map_with
      (F.isPPTOn_sampleExp (hn.comp (by fun_prop)) (hd.comp (by fun_prop))) ?_
    let E := encProd (encProd enc (encList encNat)) encNat
    have hd' : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ => d q.1.1) E F.encDesc :=
      hd.comp (by fun_prop)
    have hrs : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ => q.1.2) E (encList encNat) := by
      fun_prop
    have hkExp : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ => q.2) E encNat := by fun_prop
    have hzs := computableInPolyTime_bdWordRound1 F hd' hrs
    have hxs := computableInPolyTime_bdWordRound2 F hd' hrs hzs
    have hk := computableInPolyTime_bdWordRound1Share F hd' hkExp
    exact hzs.prod (hxs.prod hk)
  exact hmap.congr fun _ => by simp only [map_eq_pure_bind]

/-- Word-level passive challenge input `(secParam, groupParameters, round1Words, round2Words,
candidateKeyWord)`. -/
structure BDWordInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Round-1 public shares as encoded element words. -/
  round1Words : List (List Bool)
  /-- Round-2 broadcasts as encoded element words. -/
  round2Words : List (List Bool)
  /-- Candidate group key (either real or uniform) as an encoded element word. -/
  candidateKeyWord : List Bool

/-- Word-level encoding of `BDWordInput`. -/
enc_structure encBDWordInput (F : PrimeOrderGroupFamily) : BDWordInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  round1Words : (encList encBits),
  round2Words : (encList encBits),
  candidateKeyWord : encBits

/-- A word-level passive Burmester–Desmedt distinguisher. -/
abbrev BDWordDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc → List (List Bool) → List (List Bool) → List Bool → ProbComp Bool

/-- Uniform strict-PPT efficiency for word-level passive Burmester–Desmedt distinguishers. -/
def BDWordDistinguisher.IsPPT {F : PrimeOrderGroupFamily} (A : BDWordDistinguisher F) : Prop :=
  IsPPTOn (encBDWordInput F) encBool fun x =>
    A x.secParam x.groupParameters x.round1Words x.round2Words x.candidateKeyWord

/-- A word-level passive distinguisher is PPT when its input-record wrapper is `IsPPTOn`. -/
theorem BDWordDistinguisher.IsPPT.of_isPPTOn {F : PrimeOrderGroupFamily}
    {A : BDWordDistinguisher F}
    (hA : IsPPTOn (encBDWordInput F) encBool fun x =>
      A x.secParam x.groupParameters x.round1Words x.round2Words x.candidateKeyWord) :
    A.IsPPT :=
  hA

/-- Composing a PPT word-level distinguisher with computed arguments stays uniform strict PPT. -/
theorem BDWordDistinguisher.IsPPT.comp {F : PrimeOrderGroupFamily} {A : BDWordDistinguisher F}
    (hA : A.IsPPT) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {zs xs : α → List (List Bool)} {kW : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hzs : ComputableInPolyTime zs enc (encList encBits))
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hk : ComputableInPolyTime kW enc encBits) :
    IsPPTOn enc encBool fun a => A (n a) (d a) (zs a) (xs a) (kW a) :=
  IsPPTOn.preprocess hA (encBDWordInput_mk_polyTime F hn hd hzs hxs hk)

/-- Typed passive challenge input containing decoded `F.Carrier d` group elements. -/
structure BDPassiveInput (F : PrimeOrderGroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters `d`. -/
  groupParameters : F.Desc
  /-- Round-1 public shares. -/
  round1Shares : List (F.Carrier groupParameters)
  /-- Round-2 broadcasts. -/
  round2Shares : List (F.Carrier groupParameters)
  /-- Candidate group key. -/
  candidateKey : F.Carrier groupParameters

/-- Encoding of `BDPassiveInput` via `F.encode`. -/
enc_structure encBDPassiveInput (F : PrimeOrderGroupFamily) : BDPassiveInput F where
  secParam : encUnary,
  groupParameters : F.encDesc,
  round1Shares : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective),
  round2Shares : (encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩) using
    ((encList ⟨F.encode groupParameters, F.encode_injective groupParameters⟩).injective),
  candidateKey : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- A typed passive Burmester–Desmedt distinguisher over `F.Carrier d`. -/
abbrev BDPassiveDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → (d : F.Desc) → List (F.Carrier d) → List (F.Carrier d) → F.Carrier d → ProbComp Bool

/-- Uniform strict-PPT efficiency for typed passive Burmester–Desmedt distinguishers. -/
def BDPassiveDistinguisher.IsPPT {F : PrimeOrderGroupFamily} (A : BDPassiveDistinguisher F) :
    Prop :=
  IsPPTOn (encBDPassiveInput F) encBool fun x =>
    A x.secParam x.groupParameters x.round1Shares x.round2Shares x.candidateKey

/-- Preprocessing a PPT typed distinguisher with polynomial-time inputs stays uniform strict PPT. -/
theorem BDPassiveDistinguisher.IsPPT.preprocess {F : PrimeOrderGroupFamily}
    {A : BDPassiveDistinguisher F} (hA : A.IsPPT) {α : Type} {enc : α ↪ List Bool}
    {f : α → BDPassiveInput F} (hf : ComputableInPolyTime f enc (encBDPassiveInput F)) :
    IsPPTOn enc encBool fun a =>
      A (f a).secParam (f a).groupParameters (f a).round1Shares (f a).round2Shares
        (f a).candidateKey :=
  IsPPTOn.preprocess hA hf

end SamplersAndInputs

end Cslib.Crypto.Protocols.BurmesterDesmedt
