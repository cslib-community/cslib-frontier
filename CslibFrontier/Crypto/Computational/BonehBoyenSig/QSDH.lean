/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PolyTime.Init

/-!
# The `q`-Strong Diffie–Hellman assumption and modulo-`q` polynomial arithmetic

Word-level polynomial arithmetic modulo `q` (linear-factor multiplication, monic linear products,
synthetic division by `X + m`, and evaluation in the base group `G₀` from a power table) together
with the degree-bounded `q`-Strong Diffie–Hellman (`q`-SDH) game and assumption `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.polyEvalZMod`: little-endian polynomial evaluation in `ZMod q`.
* `Cslib.Crypto.BonehBoyenSig.polyMulLinear`, `polyProd`, `polyDivLinear`, `polyEvalG₀`:
  computable modulo-`q` polynomial operations and group evaluation.
* `Cslib.Crypto.BonehBoyenSig.QSDHInput`, `encQSDHInput`, `QSDHAdversary`: word-level `q`-SDH
  instance bundle and strict-PPT adversary interface.
* `Cslib.Crypto.BonehBoyenSig.qsdhExperiment`, `qsdhGame`, `QSDHHard`: the `q`-SDH experiment
  and asymptotic hardness predicate.

## Main results

* `Cslib.Crypto.BonehBoyenSig.polyEvalZMod_polyMulLinear`, `polyEvalZMod_polyProd`,
  `polyEvalZMod_polyDivLinear`, `polyEvalG₀_powers`: algebraic correctness of the polynomial
  algorithms.
* `Cslib.Crypto.BonehBoyenSig.computableInPolyTime_polyMulLinear`, `computableInPolyTime_polyProd`,
  `computableInPolyTime_polyDivLinear`, `computableInPolyTime_polyEvalG₀`: uniform plain
  polynomial-time certificates.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Polynomial arithmetic modulo `q` -/

/-- Evaluate a little-endian coefficient list `cs` at `x : ZMod q`. -/
@[expose] def polyEvalZMod (q : ℕ) (cs : List ℕ) (x : ZMod q) : ZMod q :=
  match cs with
  | [] => 0
  | c :: cs => (c : ZMod q) + x * polyEvalZMod q cs x

@[simp] theorem polyEvalZMod_nil (q : ℕ) (x : ZMod q) : polyEvalZMod q [] x = 0 := rfl

@[simp] theorem polyEvalZMod_cons (q : ℕ) (c : ℕ) (cs : List ℕ) (x : ZMod q) :
    polyEvalZMod q (c :: cs) x = (c : ZMod q) + x * polyEvalZMod q cs x := rfl

theorem polyEvalZMod_append (q : ℕ) (cs ds : List ℕ) (x : ZMod q) :
    polyEvalZMod q (cs ++ ds) x = polyEvalZMod q cs x + x ^ cs.length * polyEvalZMod q ds x := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, polyEvalZMod_cons, List.length_cons, ih, pow_succ']
    ring

/-- Single fold step multiplying a little-endian polynomial by `(X + a) mod q`. -/
@[expose] def polyMulLinearStep (qa : ℕ × ℕ) (st : ℕ × List ℕ) (c : ℕ) : ℕ × List ℕ :=
  if qa.1 = 0 then (0, [])
  else (c % qa.1, (st.1 + qa.2 * c) % qa.1 :: st.2)

/-- Multiply a little-endian coefficient list by `(X + a)` modulo `q`. -/
@[expose] def polyMulLinear (q a : ℕ) (cs : List ℕ) : List ℕ :=
  if q = 0 ∨ cs.isEmpty then []
  else
    let res := cs.foldl (polyMulLinearStep (q, a)) (0, [])
    (res.1 :: res.2).reverse

/-- Build the little-endian coefficients of `β * ∏ m ∈ msgs, (X + m)` modulo `q`. -/
@[expose] def polyProd (q β : ℕ) (msgs : List ℕ) : List ℕ :=
  msgs.foldl (fun acc m => polyMulLinear q m acc) (if q = 0 then [] else [β % q])

/-- Single synthetic-division step dividing by `(X + m) mod q` from highest degree down. -/
@[expose] def polyDivLinearStep (qm : ℕ × ℕ) (st : List ℕ × ℕ) (c : ℕ) : List ℕ × ℕ :=
  if qm.1 = 0 then ([], 0)
  else (st.2 :: st.1, (c % qm.1 + (qm.1 - (qm.2 * st.2) % qm.1)) % qm.1)

/-- Divide `cs` by `(X + m)` modulo `q`, returning `(quotient, remainder)`. -/
@[expose] def polyDivLinear (q m : ℕ) (cs : List ℕ) : List ℕ × ℕ :=
  cs.reverse.foldl (polyDivLinearStep (q, m)) ([], 0)

/-! ### Algebraic invariants and bounds -/

private theorem polyMulLinear_foldl_inv {q a : ℕ} (hq : 0 < q) (pre : List ℕ) :
    ∀ p0 acc0, p0 < q → (∀ x ∈ acc0, x < q) →
      let res := pre.foldl (polyMulLinearStep (q, a)) (p0, acc0)
      res.1 < q ∧ (∀ x ∈ res.2, x < q) ∧ res.2.length = acc0.length + pre.length := by
  induction pre with
  | nil =>
    intro p0 acc0 hp0 hacc0
    exact ⟨hp0, hacc0, rfl⟩
  | cons c pre ih =>
    intro p0 acc0 hp0 hacc0
    have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    simp only [List.foldl_cons, polyMulLinearStep, hq0, ↓reduceIte]
    have hstep := ih (c % q) ((p0 + a * c) % q :: acc0) (Nat.mod_lt _ hq) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.mod_lt _ hq
      · exact hacc0 x hx)
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep.2.2

private theorem polyMulLinear_foldl_eval {q a : ℕ} (hq : 0 < q) (x : ZMod q) (cs : List ℕ) :
    ∀ p0 acc0,
      polyEvalZMod q
        (let r := cs.foldl (polyMulLinearStep (q, a)) (p0, acc0); (r.1 :: r.2).reverse) x =
      polyEvalZMod q acc0.reverse x +
        x ^ acc0.length * ((p0 : ZMod q) + (x + (a : ZMod q)) * polyEvalZMod q cs x) := by
  induction cs with
  | nil =>
    intro p0 acc0
    simp [polyEvalZMod_append]
  | cons c cs ih =>
    intro p0 acc0
    have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    simp only [List.foldl_cons, polyMulLinearStep, hq0, ↓reduceIte]
    rw [ih (c % q) ((p0 + a * c) % q :: acc0)]
    simp only [List.reverse_cons, List.length_cons, List.length_reverse, polyEvalZMod_append,
      polyEvalZMod_cons, polyEvalZMod_nil, mul_zero, add_zero, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, pow_succ']
    ring

theorem polyEvalZMod_polyMulLinear {q a : ℕ} (hq : 0 < q) (cs : List ℕ) (x : ZMod q) :
    polyEvalZMod q (polyMulLinear q a cs) x = (x + (a : ZMod q)) * polyEvalZMod q cs x := by
  unfold polyMulLinear
  split_ifs with h
  · rcases h with rfl | hempty
    · exact absurd hq (Nat.lt_irrefl 0)
    · rw [List.isEmpty_iff] at hempty
      simp [hempty]
  · rw [polyMulLinear_foldl_eval hq x cs 0 []]
    simp

theorem polyMulLinear_inv {q a : ℕ} (hq : 0 < q) (cs : List ℕ) :
    (∀ x ∈ polyMulLinear q a cs, x < q) ∧ (polyMulLinear q a cs).length ≤ cs.length + 1 := by
  unfold polyMulLinear
  split_ifs with h
  · exact ⟨fun _ hx => by simp at hx, by simp⟩
  · have hinv := polyMulLinear_foldl_inv (q := q) (a := a) hq cs 0 [] hq (fun _ hx => by simp at hx)
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.mem_reverse] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hinv.1
      · exact hinv.2.1 x hx
    · simp only [List.length_reverse, List.length_cons, hinv.2.2, List.length_nil, Nat.zero_add]
      exact le_rfl

theorem polyEvalZMod_polyProd_aux {q : ℕ} (hq : 0 < q) (msgs init : List ℕ) (x : ZMod q) :
    polyEvalZMod q (msgs.foldl (fun acc m => polyMulLinear q m acc) init) x =
      (List.map (fun m : ℕ => x + (m : ZMod q)) msgs).prod * polyEvalZMod q init x := by
  induction msgs generalizing init with
  | nil => simp
  | cons m msgs ih =>
    rw [List.foldl_cons, ih (polyMulLinear q m init), polyEvalZMod_polyMulLinear hq init x,
      List.map_cons, List.prod_cons]
    ring

theorem polyEvalZMod_polyProd {q β : ℕ} (hq : 0 < q) (msgs : List ℕ) (x : ZMod q) :
    polyEvalZMod q (polyProd q β msgs) x =
      (β : ZMod q) * (List.map (fun m : ℕ => x + (m : ZMod q)) msgs).prod := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  unfold polyProd
  simp only [hq0, ↓reduceIte, polyEvalZMod_polyProd_aux hq]
  simp only [polyEvalZMod_cons, polyEvalZMod_nil, mul_zero, add_zero, ZMod.natCast_mod]
  ring

theorem polyProd_foldl_inv {q : ℕ} (hq : 0 < q) (pre init : List ℕ)
    (hinit : ∀ x ∈ init, x < q) :
    let res := pre.foldl (fun acc m => polyMulLinear q m acc) init
    (∀ x ∈ res, x < q) ∧ res.length ≤ init.length + pre.length := by
  induction pre generalizing init with
  | nil => exact ⟨hinit, le_rfl⟩
  | cons m pre ih =>
    have hstep := polyMulLinear_inv (a := m) hq init
    have hnext := ih (polyMulLinear q m init) hstep.1
    exact ⟨hnext.1, hnext.2.trans (by simp only [List.length_cons]; omega)⟩

theorem polyProd_length_le {q β : ℕ} (hq : 0 < q) (msgs : List ℕ) :
    (polyProd q β msgs).length ≤ msgs.length + 1 := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  unfold polyProd
  simp only [hq0, ↓reduceIte]
  have h := (polyProd_foldl_inv hq msgs [β % q] (fun x hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact Nat.mod_lt _ hq)).2
  simpa only [List.length_singleton, Nat.add_comm 1 msgs.length] using h

private theorem polyDivLinear_foldl_inv {q m : ℕ} (hq : 0 < q) (pre : List ℕ) :
    ∀ acc0 r0, (∀ x ∈ acc0, x < q) → r0 < q →
      let res := pre.foldl (polyDivLinearStep (q, m)) (acc0, r0)
      (∀ x ∈ res.1, x < q) ∧ res.2 < q ∧ res.1.length = acc0.length + pre.length := by
  induction pre with
  | nil =>
    intro acc0 r0 hacc0 hr0
    exact ⟨hacc0, hr0, rfl⟩
  | cons c pre ih =>
    intro acc0 r0 hacc0 hr0
    have hq0 : q ≠ 0 := Nat.ne_of_gt hq
    simp only [List.foldl_cons, polyDivLinearStep, hq0, ↓reduceIte]
    have hstep := ih (r0 :: acc0) ((c % q + (q - m * r0 % q)) % q)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr0
        · exact hacc0 x hx)
      (Nat.mod_lt _ hq)
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep.2.2

private def hornerZMod (q : ℕ) (x : ZMod q) (rs : List ℕ) (init : ZMod q) : ZMod q :=
  List.foldl (fun (acc : ZMod q) (c : ℕ) => x * acc + (c : ZMod q)) init rs

private theorem hornerZMod_reverse (q : ℕ) (x : ZMod q) (cs : List ℕ) :
    hornerZMod q x cs.reverse 0 = polyEvalZMod q cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons]
    unfold hornerZMod
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change x * hornerZMod q x cs.reverse 0 + (c : ZMod q) = (c : ZMod q) + x * polyEvalZMod q cs x
    rw [ih, add_comm]

private theorem polyDivLinear_step_eval {q m : ℕ} (hq : 0 < q) (x : ZMod q)
    (quot : List ℕ) (r c : ℕ) :
    let st := polyDivLinearStep (q, m) (quot, r) c
    (x + (m : ZMod q)) * polyEvalZMod q st.1 x + (st.2 : ZMod q) =
      x * ((x + (m : ZMod q)) * polyEvalZMod q quot x + (r : ZMod q)) + (c : ZMod q) := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  simp only [polyDivLinearStep, hq0, ↓reduceIte, polyEvalZMod_cons, ZMod.natCast_mod]
  have hle : m * r % q ≤ q := (Nat.mod_lt _ hq).le
  rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
    ZMod.natCast_mod, Nat.cast_mul]
  ring

private theorem polyDivLinear_foldl_eval {q m : ℕ} (hq : 0 < q) (x : ZMod q) (rs : List ℕ) :
    ∀ quot r,
      let st := rs.foldl (polyDivLinearStep (q, m)) (quot, r)
      (x + (m : ZMod q)) * polyEvalZMod q st.1 x + (st.2 : ZMod q) =
        hornerZMod q x rs ((x + (m : ZMod q)) * polyEvalZMod q quot x + (r : ZMod q)) := by
  induction rs with
  | nil =>
    intro quot r
    rfl
  | cons c rs ih =>
    intro quot r
    simp only [List.foldl_cons, hornerZMod]
    rw [ih]
    simpa [hornerZMod] using
      congrArg (hornerZMod q x rs) (polyDivLinear_step_eval hq x quot r c)

theorem polyEvalZMod_polyDivLinear {q m : ℕ} (hq : 0 < q) (cs : List ℕ) (x : ZMod q) :
    polyEvalZMod q cs x =
      (x + (m : ZMod q)) * polyEvalZMod q (polyDivLinear q m cs).1 x +
        ((polyDivLinear q m cs).2 : ZMod q) := by
  unfold polyDivLinear
  rw [polyDivLinear_foldl_eval hq x cs.reverse [] 0]
  simp [hornerZMod_reverse]

theorem polyDivLinear_rem_lt {q m : ℕ} (hq : 0 < q) (cs : List ℕ) :
    (polyDivLinear q m cs).2 < q :=
  (polyDivLinear_foldl_inv (m := m) hq cs.reverse [] 0 (fun _ hx => by simp at hx) hq).2.1

theorem polyDivLinear_quot_length_le {q m : ℕ} (hq : 0 < q) (cs : List ℕ) :
    (polyDivLinear q m cs).1.length ≤ cs.length := by
  unfold polyDivLinear
  have hi := (polyDivLinear_foldl_inv (m := m) hq cs.reverse [] 0
    (fun _ hx => by simp at hx) hq).2.2
  simp only [List.length_nil, Nat.zero_add, List.length_reverse] at hi
  exact hi.le

theorem list_map_prod_ne_zero {q : ℕ} [Fact q.Prime] (l : List ℕ) (f : ℕ → ZMod q)
    (hl : ∀ m ∈ l, f m ≠ 0) : (l.map f).prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (hl a (by simp)) (ih fun b hb => hl b (by simp [hb]))

theorem polyDivLinear_polyProd_rem_ne_zero {q β m : ℕ} (hq : q.Prime) (msgs : List ℕ)
    (hβ : (β : ZMod q) ≠ 0) (hm : ∀ m' ∈ msgs, (m' : ZMod q) ≠ (m : ZMod q)) :
    let rem := (polyDivLinear q m (polyProd q β msgs)).2
    0 < rem ∧ rem < q ∧ Nat.Coprime rem q := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < q := hq.pos
  have heval := polyEvalZMod_polyDivLinear (m := m) hpos (polyProd q β msgs) (-(m : ZMod q))
  rw [polyEvalZMod_polyProd hpos] at heval
  simp only [neg_add_cancel, zero_mul, zero_add] at heval
  have hprod : (msgs.map fun m' : ℕ => -(m : ZMod q) + (m' : ZMod q)).prod ≠ 0 :=
    list_map_prod_ne_zero msgs _ fun m' hm' hzm =>
      hm m' hm' (neg_add_eq_zero.mp hzm).symm
  have hrem0 : ((polyDivLinear q m (polyProd q β msgs)).2 : ZMod q) ≠ 0 := by
    rw [← heval]
    exact mul_ne_zero hβ hprod
  have hlt : (polyDivLinear q m (polyProd q β msgs)).2 < q := polyDivLinear_rem_lt hpos _
  have hrem_pos : 0 < (polyDivLinear q m (polyProd q β msgs)).2 := by
    by_contra h0
    have heq0 : (polyDivLinear q m (polyProd q β msgs)).2 = 0 := by omega
    apply hrem0
    rw [heq0, Nat.cast_zero]
  have hcop : Nat.Coprime (polyDivLinear q m (polyProd q β msgs)).2 q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrem_pos hlt)).symm
  exact ⟨hrem_pos, hlt, hcop⟩

/-! ### Polynomial-time certificates for polynomial arithmetic -/

private theorem length_encNat_le_of_lt {x q : ℕ} (hx : x < q) :
    (encNat x).length ≤ (encNat q).length := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hx.le

private theorem polyMulLinear_state_bound (p : (ℕ × ℕ) × List ℕ) (i : ℕ)
    (_hi : i ≤ p.2.length) :
    (encProd encNat (encList encNat)
      (((p.2).take i).foldl (polyMulLinearStep p.1) (0, []))).length ≤
      2 * (encNat p.1.1).length + 1 + p.2.length * (2 * (encNat p.1.1).length + 1) := by
  by_cases hq0 : p.1.1 = 0
  · cases i with
    | zero => simp [hq0]
    | succ i =>
      have htake : (p.2.take (i + 1)) ≠ [] := by
        cases h : p.2 <;> simp_all
      cases hpre : p.2.take (i + 1) with
      | nil => exact absurd hpre htake
      | cons c pre =>
        have hstep : ∀ (cs : List ℕ) (st : ℕ × List ℕ),
            (cs.foldl (polyMulLinearStep (0, p.1.2)) st) =
              if cs.isEmpty then st else (0, []) := by
          intro cs
          induction cs with
          | nil => intro st; simp
          | cons d ds ih =>
            intro st
            simp only [List.foldl_cons, polyMulLinearStep, ↓reduceIte, ih, List.isEmpty_cons,
              Bool.false_eq_true]
            split_ifs <;> rfl
        have hzero : ((c :: pre).foldl (polyMulLinearStep p.1) (0, [])) = (0, []) := by
          rcases p with ⟨⟨q, a⟩, cs⟩
          dsimp at hq0
          subst hq0
          simpa using hstep (c :: pre) (0, [])
        rw [hzero]
        simp [hq0]
  · have hq : 0 < p.1.1 := Nat.pos_of_ne_zero hq0
    have hinv := polyMulLinear_foldl_inv (q := p.1.1) (a := p.1.2) hq (p.2.take i) 0 [] hq
      (fun _ hx => by simp at hx)
    have hlen1 := length_encNat_le_of_lt hinv.1
    have hlen2 := length_encList_le encNat
      ((p.2.take i).foldl (polyMulLinearStep p.1) (0, [])).2
      (fun x hx => length_encNat_le_of_lt (hinv.2.1 x hx))
    have hlen_list : ((p.2.take i).foldl (polyMulLinearStep p.1) (0, [])).2.length ≤
        p.2.length := by
      rw [hinv.2.2, List.length_nil, Nat.zero_add, List.length_take]
      exact Nat.min_le_right _ _
    simp only [length_encProd]
    nlinarith

private theorem computableInPolyTime_polyMulLinearStep :
    ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ =>
      polyMulLinearStep x.1.1 x.1.2 x.2)
      (encProd (encProd (encProd encNat encNat) (encProd encNat (encList encNat))) encNat)
      (encProd encNat (encList encNat)) := by
  let encIn :=
    encProd (encProd (encProd encNat encNat) (encProd encNat (encList encNat))) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hq : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.1.1)
      encIn encNat := hid.fst'.fst'.fst'
  have ha : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.1.2)
      encIn encNat := hid.fst'.fst'.snd'
  have hp0 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.2.1)
      encIn encNat := hid.fst'.snd'.fst'
  have hacc : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.1.2.2)
      encIn (encList encNat) := hid.fst'.snd'.snd'
  have hc : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => x.2)
      encIn encNat := hid.snd'
  have hcmod := ComputableInPolyTime.binary_mod' hc hq
  have hlin : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ =>
      x.1.2.1 + x.1.1.2 * x.2) encIn encNat := by fun_prop
  have hmod2 := ComputableInPolyTime.binary_mod' hlin hq
  have hpair := hcmod.prod (hmod2.cons' hacc)
  have hzero : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × List ℕ)) × ℕ => decide (x.1.1.1 = 0))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  exact hzero.ite_decide ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const [])) hpair

/-- Input encoding for modulo-`q` polynomial operations `((q, a), cs)` as binary naturals and
coefficient list. -/
abbrev encModPolyArg : ((ℕ × ℕ) × List ℕ) ↪ List Bool :=
  encProd (encProd encNat encNat) (encList encNat)

private theorem polyBounded_polyArgs_q :
    PolyBounded (fun p : (ℕ × ℕ) × List ℕ =>
        (encProd (encProd encNat encNat) (encList encNat) p).length)
      (fun p => (encNat p.1.1).length) :=
  (ComputableInPolyTime.fst encNat encNat |>.comp
    (ComputableInPolyTime.fst (encProd encNat encNat) (encList encNat))).polyBounded_length

private theorem polyBounded_polyArgs_cs :
    PolyBounded (fun p : (ℕ × ℕ) × List ℕ =>
        (encProd (encProd encNat encNat) (encList encNat) p).length)
      (fun p => p.2.length) :=
  (ComputableInPolyTime.snd (encProd encNat encNat) (encList encNat)).polyBounded_length.mono
    (fun p => length_le_length_encList encNat p.2)

@[fun_prop]
theorem computableInPolyTime_polyMulLinear :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => polyMulLinear p.1.1 p.1.2 p.2)
      encModPolyArg (encList encNat) := by
  let encIn := encProd (encProd encNat encNat) (encList encNat)
  have hB : PolyBounded (fun p : (ℕ × ℕ) × List ℕ => (encIn p).length)
      (fun p => 2 * (encNat p.1.1).length + 1 +
        p.2.length * (2 * (encNat p.1.1).length + 1)) :=
    ((PolyBounded.const 2).mul polyBounded_polyArgs_q |>.add (.const 1)).add
      (polyBounded_polyArgs_cs.mul
        ((PolyBounded.const 2).mul polyBounded_polyArgs_q |>.add (.const 1)))
  have hfold := ComputableInPolyTime.foldlWith (encIn := encIn)
    (encA := encNat) (encB := encProd encNat (encList encNat)) (encL := encList encNat)
    (encP := encProd encNat encNat)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const ([] : List ℕ)))
    computableInPolyTime_polyMulLinearStep hB polyMulLinear_state_bound
  have hrev : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      let res := p.2.foldl (polyMulLinearStep p.1) (0, [])
      (res.1 :: res.2).reverse) encIn (encList encNat) :=
    (ComputableInPolyTime.listReverse encNat).comp ((ComputableInPolyTime.cons encNat).comp hfold)
  unfold polyMulLinear
  fun_prop

private theorem polyProd_state_bound (p : (ℕ × ℕ) × List ℕ) (i : ℕ) (_hi : i ≤ p.2.length) :
    (encList encNat (((p.2).take i).foldl (fun acc m => polyMulLinear p.1.1 m acc)
      (if p.1.1 = 0 then [] else [p.1.2 % p.1.1]))).length ≤
      (p.2.length + 1) * (2 * (encNat p.1.1).length + 1) := by
  by_cases hq0 : p.1.1 = 0
  · have hzero : ∀ (pre : List ℕ),
        (pre.foldl (fun acc m => polyMulLinear 0 m acc) []) = [] := by
      intro pre
      induction pre with
      | nil => rfl
      | cons m pre ih =>
        rw [List.foldl_cons]
        have heq : polyMulLinear 0 m [] = [] := by unfold polyMulLinear; simp
        rw [heq]
        exact ih
    rcases p with ⟨⟨q, β⟩, msgs⟩
    dsimp at hq0
    subst hq0
    simp [hzero]
  · have hq : 0 < p.1.1 := Nat.pos_of_ne_zero hq0
    simp only [hq0, ↓reduceIte]
    have hinv := polyProd_foldl_inv hq (p.2.take i) [p.1.2 % p.1.1] (fun x hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact Nat.mod_lt _ hq)
    have hlen := length_encList_le encNat _ (fun x hx => length_encNat_le_of_lt (hinv.1 x hx))
    have hlen_list : ((p.2.take i).foldl (fun acc m => polyMulLinear p.1.1 m acc)
        [p.1.2 % p.1.1]).length ≤ p.2.length + 1 := by
      have hmin : (p.2.take i).length ≤ p.2.length := by
        simp only [List.length_take]
        exact Nat.min_le_right _ _
      have h2 := hinv.2
      simp only [List.length_singleton] at h2
      omega
    exact hlen.trans (Nat.mul_le_mul_right _ hlen_list)

@[fun_prop]
theorem computableInPolyTime_polyProd :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => polyProd p.1.1 p.1.2 p.2)
      encModPolyArg (encList encNat) := by
  let encIn := encProd (encProd encNat encNat) (encList encNat)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hB : PolyBounded (fun p : (ℕ × ℕ) × List ℕ => (encIn p).length)
      (fun p => (p.2.length + 1) * (2 * (encNat p.1.1).length + 1)) :=
    (polyBounded_polyArgs_cs.add (.const 1)).mul
      ((PolyBounded.const 2).mul polyBounded_polyArgs_q |>.add (.const 1))
  have hstep : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ =>
      polyMulLinear p.1.1 p.2 p.1.2)
      (encProd (encProd encNat (encList encNat)) encNat) (encList encNat) := by
    have hst := ComputableInPolyTime.id' (encIn := encProd (encProd encNat (encList encNat)) encNat)
    exact computableInPolyTime_polyMulLinear.comp
      ((hst.fst'.fst'.prod hst.snd').prod hst.fst'.snd')
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ =>
      if p.1.1 = 0 then ([] : List ℕ) else [p.1.2 % p.1.1]) encIn (encList encNat) := by
    have hmod := ComputableInPolyTime.binary_mod' hid.fst'.snd' hid.fst'.fst'
    have hzero : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => decide (p.1.1 = 0))
        encIn encBool :=
      ComputableInPolyTime.decide_eq' hid.fst'.fst' (ComputableInPolyTime.const 0)
    exact hzero.ite_decide (ComputableInPolyTime.const [])
      (hmod.cons' (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.foldlWith (encIn := encIn)
    (encA := encNat) (encB := encList encNat) (encL := encList encNat) (encP := encNat)
    (step := fun q acc m => polyMulLinear q m acc)
    ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) hinit hstep hB polyProd_state_bound

private theorem polyDivLinear_state_bound (p : (ℕ × ℕ) × List ℕ) (i : ℕ)
    (_hi : i ≤ p.2.reverse.length) :
    (encProd (encList encNat) encNat
      ((p.2.reverse.take i).foldl (polyDivLinearStep p.1) ([], 0))).length ≤
      2 * (p.2.length * (2 * (encNat p.1.1).length + 1)) + 1 + (encNat p.1.1).length := by
  by_cases hq0 : p.1.1 = 0
  · cases i with
    | zero => simp [hq0]
    | succ i =>
      have hzero : ∀ (rs : List ℕ) (st : List ℕ × ℕ),
          (rs.foldl (polyDivLinearStep (0, p.1.2)) st) =
            if rs.isEmpty then st else ([], 0) := by
        intro rs
        induction rs with
        | nil => intro st; simp
        | cons r rs ih =>
          intro st
          simp only [List.foldl_cons, polyDivLinearStep, ↓reduceIte, ih, List.isEmpty_cons,
            Bool.false_eq_true]
          split_ifs <;> rfl
      cases hrs : p.2.reverse.take (i + 1) with
      | nil => simp [hq0]
      | cons r rs =>
        have hres : ((r :: rs).foldl (polyDivLinearStep p.1) ([], 0)) = ([], 0) := by
          rcases p with ⟨⟨q, m⟩, cs⟩
          dsimp at hq0
          subst hq0
          simpa using hzero (r :: rs) ([], 0)
        rw [hres]
        simp [hq0]
  · have hq : 0 < p.1.1 := Nat.pos_of_ne_zero hq0
    have hinv := polyDivLinear_foldl_inv (m := p.1.2) hq (p.2.reverse.take i) [] 0
      (fun _ hx => by simp at hx) hq
    have hlen1 := length_encList_le encNat
      ((p.2.reverse.take i).foldl (polyDivLinearStep p.1) ([], 0)).1
      (fun x hx => length_encNat_le_of_lt (hinv.1 x hx))
    have hlen2 := length_encNat_le_of_lt hinv.2.1
    have hlen_list : ((p.2.reverse.take i).foldl (polyDivLinearStep p.1) ([], 0)).1.length ≤
        p.2.length := by
      rw [hinv.2.2, List.length_nil, Nat.zero_add, List.length_take, List.length_reverse]
      exact Nat.min_le_right _ _
    simp only [length_encProd]
    nlinarith

private theorem computableInPolyTime_polyDivLinearStep :
    ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
      polyDivLinearStep x.1.1 x.1.2 x.2)
      (encProd (encProd (encProd encNat encNat) (encProd (encList encNat) encNat)) encNat)
      (encProd (encList encNat) encNat) := by
  let encIn :=
    encProd (encProd (encProd encNat encNat) (encProd (encList encNat) encNat)) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hq : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.1.1.1)
      encIn encNat := hid.fst'.fst'.fst'
  have hm : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.1.1.2)
      encIn encNat := hid.fst'.fst'.snd'
  have hquot : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.1.2.1)
      encIn (encList encNat) := hid.fst'.snd'.fst'
  have hr : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.1.2.2)
      encIn encNat := hid.fst'.snd'.snd'
  have hc : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.2)
      encIn encNat := hid.snd'
  have hcmod := ComputableInPolyTime.binary_mod' hc hq
  have hmrmod := ComputableInPolyTime.binary_mod' (by fun_prop : ComputableInPolyTime
    (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => x.1.1.2 * x.1.2.2) encIn encNat) hq
  have hsum : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
      x.2 % x.1.1.1 + (x.1.1.1 - x.1.1.2 * x.1.2.2 % x.1.1.1)) encIn encNat :=
    ComputableInPolyTime.binary_add' hcmod (ComputableInPolyTime.binary_sub' hq hmrmod)
  have hrem := ComputableInPolyTime.binary_mod' hsum hq
  have hzero : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List ℕ × ℕ)) × ℕ => decide (x.1.1.1 = 0))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  exact hzero.ite_decide ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const 0))
    ((hr.cons' hquot).prod hrem)

@[fun_prop]
theorem computableInPolyTime_polyDivLinear :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => polyDivLinear p.1.1 p.1.2 p.2)
      encModPolyArg (encProd (encList encNat) encNat) := by
  let encIn := encProd (encProd encNat encNat) (encList encNat)
  have hB : PolyBounded (fun p : (ℕ × ℕ) × List ℕ => (encIn p).length)
      (fun p => 2 * (p.2.length * (2 * (encNat p.1.1).length + 1)) + 1 +
        (encNat p.1.1).length) :=
    ((PolyBounded.const 2).mul
      (polyBounded_polyArgs_cs.mul
        ((PolyBounded.const 2).mul polyBounded_polyArgs_q |>.add (.const 1))) |>.add
      (.const 1)).add polyBounded_polyArgs_q
  exact ComputableInPolyTime.foldlWith (encIn := encIn)
    (encA := encNat) (encB := encProd (encList encNat) encNat) (encL := encList encNat)
    (encP := encProd encNat encNat)
    (ComputableInPolyTime.fst _ _)
    ((ComputableInPolyTime.listReverse encNat).comp (ComputableInPolyTime.snd _ _))
    ((ComputableInPolyTime.const ([] : List ℕ)).prod (ComputableInPolyTime.const 0))
    computableInPolyTime_polyDivLinearStep hB polyDivLinear_state_bound

/-! ### Polynomial evaluation in `G₀` from encoded power tables -/

/-- Uniform encoding-length cap on `F.Carrier d`, witnessed by `F.exists_length_encode_le`. -/
noncomputable def g₀EncodeBound (F : PrimeOrderGroupFamily) (d : F.Desc) : ℕ :=
  let h := F.exists_length_encode_le
  h.choose * ((F.encDesc d).length + 1) ^ h.choose_spec.choose

theorem length_encode_le_g₀EncodeBound (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : F.Carrier d) :
    (F.encode d x).length ≤ g₀EncodeBound F d :=
  F.exists_length_encode_le.choose_spec.choose_spec d x

theorem computableInPolyTime_g₀EncodeBound (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (g₀EncodeBound F) F.encDesc encUnary := by
  unfold g₀EncodeBound
  have h1 : ComputableInPolyTime (fun d : F.Desc => (F.encDesc d).length)
      F.encDesc encUnary :=
    (ComputableInPolyTime.length encBool (encL := encBits)).comp
      (ComputableInPolyTime.of_eq (f := F.encDesc) (encOut := encBits) fun _ => rfl)
  have hlen : ComputableInPolyTime (fun d : F.Desc => (F.encDesc d).length + 1)
      F.encDesc encUnary :=
    ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)
  have hpow := (ComputableInPolyTime.unary_pow
    F.exists_length_encode_le.choose_spec.choose).comp hlen
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.const F.exists_length_encode_le.choose) hpow

/-- Evaluate a little-endian polynomial `cs` in `F.Carrier d` from a table `powers` of encoded
generator powers `[g₀, x•g₀, x²•g₀, …]`, truncating malformed intermediate lengths above `cap`. -/
@[expose] def polyEvalG₀ (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (powers : List (List Bool)) (cs : List ℕ) : List Bool :=
  (cs.zipIdx).foldl
    (fun acc ci =>
      let next := F.add (d, acc, F.smul (d, ci.1, powers.getD ci.2 []))
      if next.length ≤ cap then next else [])
    (F.encode d 0)

private theorem polyEvalG₀_zipIdx_aux (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (powers : List (List Bool)) (x : ZMod (F.order d)) (g : F.Carrier d)
    (l : List ℕ) :
    ∀ k (y : F.Carrier d),
      (∀ i < l.length, powers.getD (k + i) [] = F.encode d (x ^ (k + i) • g)) →
      (l.zipIdx k).foldl
        (fun acc ci =>
          let next := F.add (d, acc, F.smul (d, ci.1, powers.getD ci.2 []))
          if next.length ≤ cap then next else [])
        (F.encode d y) =
      F.encode d (y + (x ^ k * polyEvalZMod (F.order d) l x) • g) := by
  induction l with
  | nil =>
    intro k y _
    simp [polyEvalZMod_nil]
  | cons c cs ih =>
    intro k y hpow
    have hc := hpow 0 (by simp)
    simp only [Nat.add_zero] at hc
    simp only [List.zipIdx_cons, List.foldl_cons, hc, F.smul_encode, F.add_encode]
    have hlen : (F.encode d (y + (c : ZMod (F.order d)) • (x ^ k • g))).length ≤ cap := hcap _
    simp only [hlen, ↓reduceIte]
    rw [ih (k + 1) (y + (c : ZMod (F.order d)) • (x ^ k • g)) (fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using
        hpow (i + 1) (by simp only [List.length_cons]; omega))]
    congr 1
    simp only [polyEvalZMod_cons, smul_smul, pow_succ']
    module

theorem polyEvalG₀_powers (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (powers : List (List Bool)) (x : ZMod (F.order d)) (g : F.Carrier d) (cs : List ℕ)
    (hpow : ∀ i < cs.length, powers.getD i [] = F.encode d (x ^ i • g)) :
    polyEvalG₀ F cap d powers cs = F.encode d ((polyEvalZMod (F.order d) cs x) • g) := by
  unfold polyEvalG₀
  simpa [pow_zero, one_mul, zero_add] using
    polyEvalG₀_zipIdx_aux F cap d hcap powers x g cs 0 0
      (fun i hi => by simpa [Nat.zero_add] using hpow i hi)

private def polyEvalG₀Step (F : PrimeOrderGroupFamily) (par : F.Desc × (ℕ × List (List Bool)))
    (acc : List Bool) (ci : ℕ × ℕ) : List Bool :=
  let next := F.add (par.1, acc, F.smul (par.1, ci.1, par.2.2.getD ci.2 []))
  if next.length ≤ par.2.1 then next else []

private theorem computableInPolyTime_polyEvalG₀Step (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun q : ((F.Desc × (ℕ × List (List Bool))) × List Bool) × (ℕ × ℕ) =>
        polyEvalG₀Step F q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd F.encDesc (encProd encUnary (encList encBits))) encBits)
        (encProd encNat encUnary))
      encBits := by
  dsimp [polyEvalG₀Step]
  have hle : ComputableInPolyTime
      (fun w : List Bool × ℕ => decide (w.1.length ≤ w.2))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp
        (ComputableInPolyTime.fst encBits encUnary) |>.prod
        (ComputableInPolyTime.snd encBits encUnary))
  fun_prop

private theorem polyEvalG₀_foldl_length_le (F : PrimeOrderGroupFamily)
    (p : F.Desc × (ℕ × (List (List Bool) × List ℕ))) (i : ℕ) :
    ((p.2.2.2.zipIdx.take i).foldl (polyEvalG₀Step F (p.1, p.2.1, p.2.2.1))
        (F.encode p.1 0)).length ≤
      max (F.encode p.1 0).length p.2.1 := by
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    cases hpre : (p.2.2.2.zipIdx).take (i + 1) with
    | nil => exact le_max_left _ _
    | cons hd tl =>
      cases hrev : (hd :: tl).reverse with
      | nil =>
        exfalso
        have hlen := congrArg List.length hrev
        simp at hlen
      | cons last initRev =>
        have hsnoc : hd :: tl = initRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp [polyEvalG₀Step]
        split_ifs with hle
        · exact hle.trans (le_max_right _ _)
        · simp

theorem computableInPolyTime_polyEvalG₀ (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × (ℕ × (List (List Bool) × List ℕ)) =>
        polyEvalG₀ F p.2.1 p.1 p.2.2.1 p.2.2.2)
      (encProd F.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat))))
      encBits := by
  let encIn := encProd F.encDesc (encProd encUnary (encProd (encList encBits) (encList encNat)))
  have hzero : ComputableInPolyTime (fun d : F.Desc => F.encode d 0) F.encDesc encBits := by
    have heq : (fun d : F.Desc => F.encode d 0) =
        fun d => F.smul (d, F.order d, F.encode d (F.generator d)) := by
      funext d
      rw [F.smul_encode, ZMod.natCast_self, zero_smul]
    rw [heq]
    fun_prop
  have hB : PolyBounded
      (fun p : F.Desc × (ℕ × (List (List Bool) × List ℕ)) => (encIn p).length)
      (fun p => max (F.encode p.1 0).length p.2.1) := by
    have h0 : PolyBounded
        (fun p : F.Desc × (ℕ × (List (List Bool) × List ℕ)) => (encIn p).length)
        (fun p => (F.encode p.1 0).length) :=
      (hzero.comp (ComputableInPolyTime.fst F.encDesc
        (encProd encUnary (encProd (encList encBits) (encList encNat))))).polyBounded_length
    have hcap : PolyBounded
        (fun p : F.Desc × (ℕ × (List (List Bool) × List ℕ)) => (encIn p).length)
        (fun p => p.2.1) :=
      ((ComputableInPolyTime.fst encUnary (encProd (encList encBits) (encList encNat))).comp
        (ComputableInPolyTime.snd F.encDesc
          (encProd encUnary (encProd (encList encBits) (encList encNat))))).polyBounded_length.mono
        (fun p => by simp only [encUnary_apply, List.length_replicate]; exact le_rfl)
    exact (h0.add hcap).mono (fun p => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
  exact ComputableInPolyTime.foldlWith (encIn := encIn)
    (par := fun p => (p.1, (p.2.1, p.2.2.1)))
    (list := fun p => p.2.2.2.zipIdx)
    (init := fun p => F.encode p.1 0)
    (step := polyEvalG₀Step F)
    (by fun_prop) (by fun_prop)
    (hzero.comp (ComputableInPolyTime.fst F.encDesc
      (encProd encUnary (encProd (encList encBits) (encList encNat)))))
    (computableInPolyTime_polyEvalG₀Step F) hB
    (fun p i _ => polyEvalG₀_foldl_length_le F p i)

/-! ### The `q`-Strong Diffie–Hellman assumption -/

/-- A word-level `q`-SDH challenge instance `(d, [g₀, x•g₀, …, x^deg•g₀], x•g₁)`. -/
structure QSDHInput (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded power table `[g₀, x • g₀, …, x ^ deg • g₀]`. -/
  powers : List (List Bool)
  /-- Encoded companion public element `x • g₁`. -/
  uWord : List Bool

/-- Bit-string encoding of a `q`-SDH challenge instance. -/
@[expose] def encQSDHInput (P : PairingGroupFamily) : QSDHInput P ↪ List Bool where
  toFun x := encProd P.G₀.encDesc (encProd (encList encBits) encBits)
    (x.desc, (x.powers, x.uWord))
  inj' a b h := by
    have hp := (encProd P.G₀.encDesc (encProd (encList encBits) encBits)).injective h
    rcases a with ⟨d₁, p₁, u₁⟩
    rcases b with ⟨d₂, p₂, u₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    rfl

theorem length_desc_le_encQSDHInput (P : PairingGroupFamily) (x : QSDHInput P) :
    (P.G₀.encDesc x.desc).length ≤ (encQSDHInput P x).length := by
  change (P.G₀.encDesc x.desc).length ≤
    (encProd P.G₀.encDesc (encProd (encList encBits) encBits) (x.desc, (x.powers, x.uWord))).length
  exact length_le_encProd_left P.G₀.encDesc (encProd (encList encBits) encBits)
    (x.desc, (x.powers, x.uWord))

/-- A `q`-SDH adversary outputs a candidate `(c, σWord)` representing `(c, (x + c)⁻¹ • g₀)`. -/
abbrev QSDHAdversary (P : PairingGroupFamily) := ℕ → QSDHInput P → ProbComp (ℕ × List Bool)

/-- Uniform strict-PPT predicate on `q`-SDH adversaries. -/
@[expose] def QSDHAdversary.IsPPT {P : PairingGroupFamily} (A : QSDHAdversary P) : Prop :=
  IsPPTOn (encProd encUnary (encQSDHInput P)) (encProd encNat encBits)
    (fun input => A input.1 input.2)

/-- The `deg`-power table `[g₀, x•g₀, …, x^deg•g₀]` encoded as `G₀` bit strings. -/
@[expose] noncomputable def qsdhPowers (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) : List (List Bool) :=
  (List.range (deg + 1)).map fun i => P.G₀.encode d (x ^ i • P.G₀.generator d)

@[simp] theorem length_qsdhPowers (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) : (qsdhPowers P d deg x).length = deg + 1 := by
  simp [qsdhPowers]

theorem getD_qsdhPowers (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) {i : ℕ} (hi : i ≤ deg) :
    (qsdhPowers P d deg x).getD i [] = P.G₀.encode d (x ^ i • P.G₀.generator d) := by
  have hlt : i < (qsdhPowers P d deg x).length := by simp [qsdhPowers]; omega
  rw [List.getD_eq_getElem?_getD]
  simp [qsdhPowers, Nat.lt_succ_of_le hi]

/-- The `q`-SDH experiment at degree bound `deg n`: draw `d ← setup n` and uniform `x : ZMod q`,
hand the adversary `(d, [g₀, …, x^(deg n)•g₀], x•g₁)`, and accept `(c, σWord)` when `x + c ≠ 0`
and `σWord = encode d ((x + c)⁻¹ • g₀)`. -/
@[expose] noncomputable def qsdhExperiment (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : QSDHAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let inp : QSDHInput P :=
    ⟨d, qsdhPowers P d (deg n) x, P.G₁.encode d (x • P.G₁.generator d)⟩
  let (c, σWord) ← ProbComp.eval (adversary n inp)
  return decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
    σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d))

/-- Alias for `qsdhExperiment`. -/
noncomputable abbrev qsdhGame (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (adversary : QSDHAdversary P) (n : ℕ) : Game :=
  qsdhExperiment P deg setup adversary n

/-- The `q`-Strong Diffie–Hellman assumption for a pairing family `P` and setup law `setup`:
for every polynomially bounded degree `deg`, every uniform strict-PPT adversary succeeds in
`qsdhGame P deg setup` with negligible probability. This is novel to this library and is a
hypothesis, not a theorem.

Compared to the Boneh–Boyen formulation, the assumption uses a uniform strict-PPT Turing-machine
adversary clocked in the unary security parameter and the full encoded instance length, models the
group setup as an arbitrary distribution `setup : ℕ → PMF P.G₀.Desc`, and takes the candidate scalar
`c` as a binary natural number read in `ZMod q`. -/
@[expose] def QSDHHard (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ deg : ℕ → ℕ, PolynomiallyBounded deg →
    ∀ adversary : QSDHAdversary P,
      adversary.IsPPT →
      Negligible fun n => Game.succProbability (qsdhGame P deg setup adversary n)

end Cslib.Crypto.BonehBoyenSig
