/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt.Scheme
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
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Burmester–Desmedt Two-Round Group Key Agreement: Passive Security under DDH

Proves passive key-indistinguishability security of the Burmester–Desmedt (EUROCRYPT 1994)
two-round `m`-party group key agreement protocol in the standard model under
`PrimeOrderGroupFamily.DDH`, with zero random-oracle or non-DDH assumptions.

The proof constructs a `2 * m n`-hybrid reduction (`bdWordEmbedDDH`) from a single DDH challenge
for any polynomial-time unary party count `m : ℕ → ℕ` satisfying `3 ≤ m n` and
`m n < F.order d` on the setup support:

* On forward hops `0 ≤ j < m n`, edge `j` in the ring exponent cycle `(r_i * r_{i+1}) • g` is
  replaced by an independent uniform group element `s_j • g`.
* At the midpoint `j = m n`, shifting every `s_i` by a constant offset cancels in all adjacent
  differences `(s_i - s_{i-1}) • g` while shifting the group key `(∑ i, s_i) • g` by
  `(m n : ZMod q) • δ • g`, which is uniform and independent of the transcript since
  `0 < m n < F.order d` and `F.order d` is prime.
* On reverse hops `m n ≤ j < 2 * m n`, edges are un-randomized back down to `(r_i * r_{i+1}) • g`
  with an independent uniform group key and negated adversary bit so every hop telescopes with `+1`
  sign.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedRealDist`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedIdealDist`: exact typed transcript-and-key
  distributions over `ZMod m → ZMod (F.order d)`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordPassiveRealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordPassiveIdealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordPassiveSecure`: word-level passive key
  indistinguishability.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedPassiveRealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedPassiveIdealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveSecure`: decoded typed passive key
  indistinguishability.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.advantage_bdWordPassive_le_ddh`: explicit concrete
  advantage bound reducing word-level passive security to `2 * m n` times the DDH advantage plus
  negligible `sampleExp` and `sampleModNat` statistical errors.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.PrimeOrderGroupFamily.DDH.bdWordPassiveSecure`:
  `F.DDH setup` implies `BDWordPassiveSecure F setup m`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.PrimeOrderGroupFamily.DDH.bdTypedPassiveSecure`: for any
  `DecodablePrimeOrderGroupFamily`, `F.DDH setup` implies `BDPassiveSecure F setup m`.
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

section AlgebraicAndPMFHelpers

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

private theorem zmod_cast_succ_val {m : ℕ} (i : ℕ) :
    ((i : ZMod m) + 1).val = (i + 1) % m := by
  rw [← zmod_cast_succ_mod, ZMod.val_natCast, Nat.mod_mod]

private theorem zmod_cast_pred_val {m : ℕ} [NeZero m] {i : ℕ} (hi : i < m) :
    ((i : ZMod m) - 1).val = (i + m - 1) % m := by
  rw [← zmod_cast_pred_mod hi, ZMod.val_natCast, Nat.mod_mod]

private theorem zmod_succ_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congrArg (fun z => z - x) h
    simpa [add_sub_cancel_left, sub_self] using this
  have hdiv : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h1)
  have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdiv
  omega

private theorem zmod_pred_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x - 1 ≠ x := by
  intro h
  exact zmod_succ_ne_self hm (x - 1) (by simpa [sub_add_cancel] using h.symm)

private theorem zmod_succ_ne_pred {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) : x + 1 ≠ x - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    have := congrArg (fun z => z - (x - 1)) h
    rw [Nat.cast_ofNat]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, ← one_add_one_eq_two] using this
  have hdiv : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  omega

private def finToZModFunEquiv (m : ℕ) [NeZero m] (α : Type*) :
    (Fin m → α) ≃ (ZMod m → α) where
  toFun f i := f ⟨i.val, ZMod.val_lt i⟩
  invFun g i := g (i : ZMod m)
  left_inv f := by
    funext i
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv g := by
    funext i
    dsimp
    congr 1
    exact ZMod.natCast_zmod_val i

private theorem pmf_map_finToZModFunEquiv_iid {α : Type*} [Fintype α] [Nonempty α]
    (m : ℕ) [NeZero m] :
    PMF.map (finToZModFunEquiv m α) (PMF.iid (PMF.uniformOfFintype α) m) =
      PMF.uniformOfFintype (ZMod m → α) := by
  ext f
  rw [PMF.map_apply, tsum_eq_single ((finToZModFunEquiv m α).symm f)]
  · simp [PMF.iid_apply, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_pow, ENNReal.inv_pow]
  · intro g hg
    simp only [ite_eq_right_iff]
    intro h
    exact absurd ((finToZModFunEquiv m α).eq_symm_apply.mpr h.symm) hg

private theorem bdWordRound1_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordRound1 F d (List.ofFn a) =
      List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m)) := by
  intro r
  apply List.ext_getElem (by simp [bdWordRound1])
  intro i hi hi'
  have him : i < m := by simpa [bdWordRound1] using hi
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, round1Pub]
  congr 3
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt him]

private theorem bdWordRound2_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let rs := List.ofFn a
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordRound2 F d rs (bdWordRound1 F d rs) =
      List.ofFn fun i : Fin m =>
        F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)) := by
  intro rs r
  have hlenZ : (bdWordRound1 F d rs).length = m := by simp [bdWordRound1, rs]
  apply List.ext_getElem (by simp [bdWordRound2, rs, hlenZ])
  intro i hi hi'
  have him : i < m := by simpa [bdWordRound2, rs, hlenZ] using hi
  have hl := bdRotateLeft1_getElem (xs := bdWordRound1 F d rs) i (by simp [hlenZ, him])
  have hr := bdRotateRight1_getElem ([] : List Bool) (xs := bdWordRound1 F d rs) i
    (by simp [hlenZ, him])
  simp only [bdWordRound2, List.getElem_map, List.getElem_zip, List.getElem_ofFn, rs] at hl hr ⊢
  rw [hr, hl]
  simp only [bdWordRound1, List.getElem_map, List.getElem_ofFn, bdWordRound1Share,
    F.smul_encode, bdWordRound2Share, bdWordSub_encode, round1Pub, round2OfPub, List.length_map,
    List.length_ofFn]
  simp only [r, zmod_cast_succ_val i, zmod_cast_pred_val him, ZMod.val_natCast,
    Nat.mod_eq_of_lt him]

private theorem bdWordGroupKey_ofFn (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (a : Fin m → ℕ) :
    let r : ZMod m → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordGroupKey F d (List.ofFn a) = F.encode d (groupKey (F.generator d) r) := by
  intro r
  dsimp only [bdWordGroupKey]
  rw [F.smul_encode]
  congr 1
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      ((l.foldl (fun acc p => (acc + p.1 * p.2) % F.order d) init : ℕ) : ZMod (F.order d)) =
        (init : ZMod (F.order d)) + (l.map fun p => (p.1 : ZMod (F.order d)) * p.2).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p l ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ZMod.natCast_mod]
      push_cast; ring
  have hlist : ((List.ofFn a).zip (bdRotateLeft1 (List.ofFn a))).map
      (fun p => (p.1 : ZMod (F.order d)) * p.2) =
      List.ofFn fun i : Fin m => r (i : ZMod m) * r ((i : ZMod m) + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have him : i < m := by simpa using hi
    have hl := bdRotateLeft1_getElem (xs := List.ofFn a) i (by simp [him])
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [hl]
    simp only [List.getElem_ofFn, List.length_ofFn]
    simp only [r, zmod_cast_succ_val i, ZMod.val_natCast, Nat.mod_eq_of_lt him]
  rw [hfold, Nat.cast_zero, zero_add, hlist, List.sum_ofFn, groupKey]
  congr 1
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    refine Finset.sum_congr rfl fun (x : ZMod (k + 1)) _ => ?_
    change r ((x.val : ℕ) : ZMod (k + 1)) * r (((x.val : ℕ) : ZMod (k + 1)) + 1) =
      r x * r (x + 1)
    rw [ZMod.natCast_zmod_val x]

end AlgebraicAndPMFHelpers

/-! ### Exact typed and word-level passive security definitions -/

section PassiveGames

/-- Exact typed Burmester–Desmedt real transcript-and-key distribution over `ZMod m → ZMod q`. -/
@[expose] noncomputable def bdTypedRealDist (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => round1Pub (F.generator d) r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)
  return (zs, xs, groupKey (F.generator d) r)

/-- Exact typed Burmester–Desmedt ideal transcript-and-key distribution with uniform key. -/
@[expose] noncomputable def bdTypedIdealDist (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => round1Pub (F.generator d) r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)
  return (zs, xs, kExp • F.generator d)

/-- Word-level passive Burmester–Desmedt real game. -/
@[expose] noncomputable def bdWordPassiveRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdWordRealRun F (m n) n d).eval.bind fun t =>
      let (zs, xs, kW) := t
      (A n d zs xs kW).eval

/-- Word-level passive Burmester–Desmedt ideal game. -/
@[expose] noncomputable def bdWordPassiveIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdWordIdealRun F (m n) n d).eval.bind fun t =>
      let (zs, xs, kW) := t
      (A n d zs xs kW).eval

/-- Passive key indistinguishability for word-level distinguishers against Burmester–Desmedt. -/
@[expose] def BDWordPassiveSecure (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) : Prop :=
  ∀ A : BDWordDistinguisher F, A.IsPPT →
    Negligible fun n =>
      (bdWordPassiveRealGame F setup m A n).advantage
        (bdWordPassiveIdealGame F setup m A n)

/-- Typed passive Burmester–Desmedt real game over `F.Carrier d`. -/
@[expose] noncomputable def bdTypedPassiveRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (A : BDPassiveDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdTypedRealDist F (m n) d).bind fun t =>
      let (zs, xs, k) := t
      (A n d zs xs k).eval

/-- Typed passive Burmester–Desmedt ideal game over `F.Carrier d`. -/
@[expose] noncomputable def bdTypedPassiveIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (A : BDPassiveDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdTypedIdealDist F (m n) d).bind fun t =>
      let (zs, xs, k) := t
      (A n d zs xs k).eval

/-- Passive key indistinguishability for typed distinguishers over `F.Carrier d`. -/
@[expose] def BDPassiveSecure (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) [∀ n, NeZero (m n)] : Prop :=
  ∀ A : BDPassiveDistinguisher F, A.IsPPT →
    Negligible fun n =>
      (bdTypedPassiveRealGame F setup m A n).advantage
        (bdTypedPassiveIdealGame F setup m A n)

private noncomputable def encodeTranscript (F : PrimeOrderGroupFamily) (d : F.Desc)
    (t : List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :
    List (List Bool) × List (List Bool) × List Bool :=
  let (zs, xs, k) := t
  (zs.map (F.encode d), xs.map (F.encode d), F.encode d k)

private theorem advantage_bdWordRealRun_typed_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (test : List (List Bool) × List (List Bool) × List Bool → Game) :
    Game.advantage
      ((bdWordRealRun F m n d).eval.bind test)
      ((bdTypedRealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      (m : ℝ≥0) / 2 ^ n := by
  have hreal :
      (bdWordRealRun F m n d).eval.bind test =
        (PMF.iid (F.sampleExp n d).eval m).bind fun a =>
          let r : ZMod m → ZMod (F.order d) :=
            fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
          let zs := List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m))
          let xs := List.ofFn fun i : Fin m =>
            F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m))
          test (zs, xs, F.encode d (groupKey (F.generator d) r)) := by
    simp only [bdWordRealRun, bdWordSampleExps, ProbComp.eval_bind, ProbComp.eval_replicate_iid,
      ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [bdWordRound2_ofFn, bdWordRound1_ofFn, bdWordGroupKey_ofFn]
  have htyped :
      ((bdTypedRealDist F m d).bind fun t => test (encodeTranscript F d t)) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun u =>
          let r := finToZModFunEquiv m (ZMod (F.order d)) u
          let zs := List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m))
          let xs := List.ofFn fun i : Fin m =>
            F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m))
          test (zs, xs, F.encode d (groupKey (F.generator d) r)) := by
    rw [bdTypedRealDist, ← pmf_map_finToZModFunEquiv_iid m]
    simp [PMF.bind_map, encodeTranscript, List.map_ofFn, Function.comp_def]
  rw [hreal, htyped]
  exact F.advantage_bind_iid_sampleExp_le n d m fun u =>
    let r := finToZModFunEquiv m (ZMod (F.order d)) u
    let zs := List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m))
    let xs := List.ofFn fun i : Fin m =>
      F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m))
    test (zs, xs, F.encode d (groupKey (F.generator d) r))

private theorem advantage_bdWordIdealRun_typed_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (test : List (List Bool) × List (List Bool) × List Bool → Game) :
    Game.advantage
      ((bdWordIdealRun F m n d).eval.bind test)
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      ((m : ℝ≥0) + 1) / 2 ^ n := by
  let gKeyFrom : (Fin m → ZMod (F.order d)) → F.Carrier d → Game := fun u kElem =>
    let r := finToZModFunEquiv m (ZMod (F.order d)) u
    let zs := List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m))
    let xs := List.ofFn fun i : Fin m =>
      F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m))
    test (zs, xs, F.encode d kElem)
  have hideal :
      (bdWordIdealRun F m n d).eval.bind test =
        (PMF.iid (F.sampleExp n d).eval m).bind fun a =>
          (F.sampleExp n d).eval.bind fun kExp =>
            gKeyFrom (fun i => (a i : ZMod (F.order d)))
              ((kExp : ZMod (F.order d)) • F.generator d) := by
    simp only [bdWordIdealRun, bdWordSampleExps, ProbComp.eval_bind, ProbComp.eval_replicate_iid,
      ProbComp.eval_pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun kExp => ?_))
    rw [bdWordRound2_ofFn, bdWordRound1_ofFn]
    simp [gKeyFrom, bdWordRound1Share, F.smul_encode, finToZModFunEquiv]
  let mid : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun u =>
      (F.sampleExp n d).eval.bind fun kExp =>
        gKeyFrom u ((kExp : ZMod (F.order d)) • F.generator d)
  have h1 : Game.advantage ((bdWordIdealRun F m n d).eval.bind test) mid ≤ (m : ℝ≥0) / 2 ^ n := by
    rw [hideal]
    exact F.advantage_bind_iid_sampleExp_le n d m fun u =>
      (F.sampleExp n d).eval.bind fun kExp => gKeyFrom u ((kExp : ZMod (F.order d)) • F.generator d)
  have htyped :
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun u =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            gKeyFrom u (γ • F.generator d) := by
    rw [bdTypedIdealDist, ← pmf_map_finToZModFunEquiv_iid m]
    simp [PMF.bind_map, encodeTranscript, List.map_ofFn, Function.comp_def, gKeyFrom]
  have h2 : Game.advantage mid
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
    rw [htyped]
    refine Game.advantage_bind_le_of_support _ _ _ fun u _ => ?_
    have hclose := Game.advantage_bind_le_of_closeTo (F.closeTo_uniform_sampleExp n d)
      (fun γ => gKeyFrom u (γ • F.generator d))
    simpa [PMF.bind_map, Game.advantage_comm, Function.comp_def] using hclose
  calc
    Game.advantage ((bdWordIdealRun F m n d).eval.bind test)
        ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t))
      ≤ Game.advantage ((bdWordIdealRun F m n d).eval.bind test) mid +
          Game.advantage mid
            ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) :=
        Game.advantage_triangle _ _ _
    _ ≤ (m : ℝ≥0) / 2 ^ n + (1 : ℝ≥0) / 2 ^ n := add_le_add h1 h2
    _ = ((m : ℝ≥0) + 1) / 2 ^ n := (add_div _ _ _).symm

end PassiveGames

/-! ### `m`-edge hybrid sequence and single-DDH involution embeddings -/

section HybridInvolution

private def bdHybridScalar {m q : ℕ} (k : ℕ) (r s : ZMod m → ZMod q) (i : ZMod m) : ZMod q :=
  if i.val < k then s i else r i * r (i + 1)

private noncomputable def bdHybridTyped (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (k : ℕ) (useUniformKey : Bool) :
    PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let s ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let p := bdHybridScalar k r s
  let zs := List.ofFn fun i : Fin m => r (i : ZMod m) • F.generator d
  let xs := List.ofFn fun i : Fin m =>
    (p (i : ZMod m) - p ((i : ZMod m) - 1)) • F.generator d
  let kElem :=
    if useUniformKey then kExp • F.generator d else (∑ i : ZMod m, p i) • F.generator d
  return (zs, xs, kElem)

private theorem bdHybridTyped_zero_false (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : bdHybridTyped F m d 0 false = bdTypedRealDist F m d := by
  unfold bdHybridTyped bdTypedRealDist
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdHybridScalar, Nat.not_lt_zero, ↓reduceIte, Bool.false_eq_true, PMF.bind_const,
    round1Pub, round2OfPub, groupKey]
  refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
  refine Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) ?_)
  · simp only [sub_smul, smul_sub]
    rw [smul_smul, smul_smul, sub_add_cancel, mul_comm (r ((i : ZMod m) - 1)) (r (i : ZMod m))]
  · rw [Finset.sum_smul]

private theorem bdHybridTyped_zero_true (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : bdHybridTyped F m d 0 true = bdTypedIdealDist F m d := by
  unfold bdHybridTyped bdTypedIdealDist
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdHybridScalar, Nat.not_lt_zero, ↓reduceIte, round1Pub, round2OfPub, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun kExp =>
    congrArg PMF.pure ?_))
  refine Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) rfl)
  simp only [sub_smul, smul_sub]
  rw [smul_smul, smul_smul, sub_add_cancel, mul_comm (r ((i : ZMod m) - 1)) (r (i : ZMod m))]

private def bdShiftInv (m q : ℕ) [Fact q.Prime] [NeZero m]
    (p : (ZMod m → ZMod q) × ZMod q) : (ZMod m → ZMod q) × ZMod q :=
  (fun i => p.1 i + (m : ZMod q)⁻¹ * (p.2 - ∑ j : ZMod m, p.1 j), ∑ j : ZMod m, p.1 j)

private theorem bdShiftInv_sum {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q)
    (p : (ZMod m → ZMod q) × ZMod q) :
    ∑ i : ZMod m, (bdShiftInv m q p).1 i = p.2 := by
  have hm0 : (m : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp h
    exact absurd (Nat.le_of_dvd (NeZero.pos m) hd) (not_le_of_gt hmq)
  simp only [bdShiftInv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul, add_sub_cancel]

private theorem bdShiftInv_involutive {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q) :
    Function.Involutive (bdShiftInv m q) := by
  intro p
  refine Prod.ext (funext fun i => ?_) (bdShiftInv_sum hmq p)
  change (bdShiftInv m q p).1 i +
    (m : ZMod q)⁻¹ * ((bdShiftInv m q p).2 - ∑ j : ZMod m, (bdShiftInv m q p).1 j) = p.1 i
  rw [bdShiftInv_sum hmq p]
  simp only [bdShiftInv]
  ring

private theorem uniformOfFintype_bind_prod {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind f =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype β).bind fun b => f (a, b) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp [PMF.bind_map, Function.comp_def]

private theorem uniformOfFintype_bind_uncurry {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (f : α → β → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => f a b) =
      (PMF.uniformOfFintype (α × β)).bind (fun p => f p.1 p.2) :=
  (uniformOfFintype_bind_prod (fun p : α × β => f p.1 p.2)).symm

private theorem bdHybridTyped_m_false_eq_true (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (hmq : m < F.order d) :
    bdHybridTyped F m d m false = bdHybridTyped F m d m true := by
  let q := F.order d
  have hsc : ∀ (r s : ZMod m → ZMod q), bdHybridScalar m r s = s := by
    intro r s; ext i; simp [bdHybridScalar, ZMod.val_lt i]
  unfold bdHybridTyped
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure, hsc,
    Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  let K : (ZMod m → ZMod (F.order d)) × ZMod (F.order d) →
      PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := fun p =>
    PMF.pure (List.ofFn (fun i : Fin m => r (i : ZMod m) • F.generator d),
      List.ofFn (fun i : Fin m => (p.1 (i : ZMod m) - p.1 ((i : ZMod m) - 1)) • F.generator d),
      p.2 • F.generator d)
  have hL :
      ((PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun s =>
        PMF.pure (List.ofFn (fun i : Fin m => r (i : ZMod m) • F.generator d),
          List.ofFn (fun i : Fin m => (s (i : ZMod m) - s ((i : ZMod m) - 1)) • F.generator d),
          (∑ x : ZMod m, s x) • F.generator d)) =
        (PMF.uniformOfFintype ((ZMod m → ZMod (F.order d)) × ZMod (F.order d))).bind
          (K ∘ bdShiftInv m (F.order d)) := by
    rw [uniformOfFintype_bind_prod]
    refine congrArg (PMF.bind _) (funext fun s => ?_)
    rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.pure _)]
    refine congrArg (PMF.bind _) (funext fun kExp => congrArg PMF.pure ?_)
    refine Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) rfl)
    simp [bdShiftInv]
  rw [hL,
    Probability.PMF.uniformOfFintype_bind_bijective (bdShiftInv_involutive hmq).bijective
      (k := K) (k' := K ∘ bdShiftInv m (F.order d)) (fun _ => rfl),
    uniformOfFintype_bind_prod]

private def bdEmbedZ (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) (k : ℕ)
    (u v : F.Carrier d) (r : ZMod m → ZMod (F.order d)) (i : ZMod m) : F.Carrier d :=
  let k0 : ZMod m := (k : ZMod m)
  if i = k0 then u else if i = k0 + 1 then v else r i • F.generator d

private def bdEmbedTerm (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) (k : ℕ)
    (u v w : F.Carrier d) (r s : ZMod m → ZMod (F.order d)) (i : ZMod m) : F.Carrier d :=
  let k0 : ZMod m := (k : ZMod m)
  if i.val < k then s i • F.generator d
  else if i = k0 then w
  else if i = k0 + 1 then r (k0 + 2) • v
  else if i = k0 - 1 then r (k0 - 1) • u
  else (r i * r (i + 1)) • F.generator d

private noncomputable def bdEmbedTyped (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (k : ℕ) (useUniformKey : Bool) (t : F.Carrier d × F.Carrier d × F.Carrier d) :
    PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let (u, v, w) := t
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let s ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => bdEmbedZ F m d k u v r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    bdEmbedTerm F m d k u v w r s (i : ZMod m) -
      bdEmbedTerm F m d k u v w r s ((i : ZMod m) - 1)
  let kElem :=
    if useUniformKey then kExp • F.generator d
    else ∑ i : ZMod m, bdEmbedTerm F m d k u v w r s i
  return (zs, xs, kElem)

private def bdRealUpdateInv {m q : ℕ} (k0 : ZMod m)
    (p : (ZMod m → ZMod q) × ZMod q × ZMod q) : (ZMod m → ZMod q) × ZMod q × ZMod q :=
  let (r, α, β) := p
  (Function.update (Function.update r k0 α) (k0 + 1) β, r k0, r (k0 + 1))

private theorem bdRealUpdateInv_involutive {m q : ℕ} (hm : 2 ≤ m) (k0 : ZMod m) :
    Function.Involutive (bdRealUpdateInv (q := q) k0) := by
  rintro ⟨r, α, β⟩
  have hne : k0 + 1 ≠ k0 := zmod_succ_ne_self hm k0
  refine Prod.ext (funext fun i => ?_) (by simp [bdRealUpdateInv, hne.symm])
  by_cases h1 : i = k0 + 1
  · subst h1; simp [bdRealUpdateInv]
  · by_cases h0 : i = k0
    · subst h0; simp [bdRealUpdateInv, hne.symm]
    · simp [bdRealUpdateInv, h1, h0]

private def bdRandomUpdateInv {m q : ℕ} (k0 : ZMod m) (p : (ZMod m → ZMod q) × ZMod q) :
    (ZMod m → ZMod q) × ZMod q :=
  (Function.update p.1 k0 p.2, p.1 k0)

private theorem bdRandomUpdateInv_involutive {m q : ℕ} (k0 : ZMod m) :
    Function.Involutive (bdRandomUpdateInv (q := q) k0) := by
  rintro ⟨s, γ⟩
  refine Prod.ext (funext fun i => ?_) (by simp [bdRandomUpdateInv])
  by_cases h : i = k0
  · subst h; simp [bdRandomUpdateInv]
  · simp [bdRandomUpdateInv]

private theorem bdEmbedZ_eq (F : PrimeOrderGroupFamily) {m : ℕ} (hm : 2 ≤ m)
    (d : F.Desc) (k : ℕ) (r : ZMod m → ZMod (F.order d)) (α β : ZMod (F.order d)) (i : ZMod m) :
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    bdEmbedZ F m d k (α • F.generator d) (β • F.generator d) r i = r' i • F.generator d := by
  intro k0 r'
  have hne : k0 + 1 ≠ k0 := zmod_succ_ne_self hm k0
  dsimp only [bdEmbedZ, r']
  change (if i = k0 then α • F.generator d else if i = k0 + 1 then β • F.generator d
    else r i • F.generator d) = _
  by_cases h0 : i = k0
  · simp [h0, Function.update_of_ne hne.symm]
  · by_cases h1 : i = k0 + 1
    · simp [h1, hne]
    · simp [h0, h1]

private theorem bdEmbedTerm_real_eq (F : PrimeOrderGroupFamily) {m : ℕ} (hm : 3 ≤ m)
    (d : F.Desc) (k : ℕ) (r s : ZMod m → ZMod (F.order d)) (α β : ZMod (F.order d)) (i : ZMod m) :
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d) r s i =
      bdHybridScalar k r' s i • F.generator d := by
  intro k0 r'
  have hm2 : 2 ≤ m := by omega
  have hne0 : k0 + 1 ≠ k0 := zmod_succ_ne_self hm2 k0
  have hne1 : k0 - 1 ≠ k0 := zmod_pred_ne_self hm2 k0
  have hne2 : k0 + 1 ≠ k0 - 1 := zmod_succ_ne_pred hm k0
  have h2ne0 : k0 + 2 ≠ k0 := fun h => hne2 (by
    rw [show k0 + 1 = (k0 + 2) - 1 by ring, h])
  have h2ne1 : k0 + 2 ≠ k0 + 1 := by
    simpa [add_assoc, one_add_one_eq_two] using zmod_succ_ne_self hm2 (k0 + 1)
  dsimp only [bdEmbedTerm, bdHybridScalar, r']
  change (if i.val < k then s i • F.generator d
    else if i = k0 then (α * β) • F.generator d
    else if i = k0 + 1 then r (k0 + 2) • (β • F.generator d)
    else if i = k0 - 1 then r (k0 - 1) • (α • F.generator d)
    else (r i * r (i + 1)) • F.generator d) = _
  split_ifs with hlt h0 h1 h2
  · rfl
  · rw [h0, Function.update_of_ne hne0.symm, Function.update_self, Function.update_self]
  · rw [h1, smul_smul, mul_comm, Function.update_self, add_assoc, one_add_one_eq_two,
      Function.update_of_ne h2ne1, Function.update_of_ne h2ne0]
  · have hsum : (k0 - 1) + 1 = k0 := by ring
    rw [h2, smul_smul, hsum, Function.update_of_ne hne2.symm, Function.update_of_ne hne1,
      Function.update_of_ne hne0.symm, Function.update_self]
  · have hi10 : i + 1 ≠ k0 := fun h => h2 (by rw [← h]; ring)
    have hi11 : i + 1 ≠ k0 + 1 := fun h => h0 (by simpa using h)
    rw [Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hi11,
      Function.update_of_ne hi10]

private theorem bdEmbedTerm_random_eq (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {k : ℕ} (hkm : k < m) (d : F.Desc) (r s : ZMod m → ZMod (F.order d))
    (α β γ : ZMod (F.order d)) (i : ZMod m) :
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    let s' := Function.update s k0 γ
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) (γ • F.generator d) r s i =
      bdHybridScalar (k + 1) r' s' i • F.generator d := by
  intro k0 r' s'
  have hkval : k0.val = k := ZMod.val_natCast_of_lt hkm
  by_cases h0 : i = k0
  · rw [h0]
    dsimp only [bdEmbedTerm, bdHybridScalar, s']
    simp only [k0, hkval, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, Function.update_self]
  · have hlt_iff : i.val < k + 1 ↔ i.val < k := by
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | heq
        · exact h
        · exfalso; apply h0; apply ZMod.val_injective; simp [hkval, heq]
      · exact Nat.lt_succ_of_lt
    have heq := bdEmbedTerm_real_eq F hm d k r s α β i
    dsimp only [bdEmbedTerm, bdHybridScalar, r', s'] at heq ⊢
    change (if i.val < k then _ else if i = k0 then _ else _) =
      (if i.val < k + 1 then Function.update s k0 γ i else _) • F.generator d
    have h0' : i ≠ (k : ZMod m) := h0
    simp only [h0', h0, ↓reduceIte] at heq ⊢
    simp only [hlt_iff, Function.update_of_ne h0] at heq ⊢
    exact heq

private theorem ddhRealTupleLaw_bind_bdEmbedTyped (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (d : F.Desc) (k : ℕ) (useUniformKey : Bool) :
    (F.ddhRealTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      bdHybridTyped F m d k useUniformKey := by
  let q := F.order d
  have hm2 : 2 ≤ m := by omega
  let k0 : ZMod m := (k : ZMod m)
  let G : (ZMod m → ZMod q) → PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :=
    fun r => (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun s =>
      (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
        let p := bdHybridScalar k r s
        PMF.pure (List.ofFn (fun i : Fin m => r (i : ZMod m) • F.generator d),
          List.ofFn (fun i : Fin m => (p (i : ZMod m) - p ((i : ZMod m) - 1)) • F.generator d),
          if useUniformKey then kExp • F.generator d else (∑ i : ZMod m, p i) • F.generator d)
  have hR : bdHybridTyped F m d k useUniformKey =
      (PMF.uniformOfFintype ((ZMod m → ZMod q) × ZMod q × ZMod q)).bind fun p =>
        G (bdRealUpdateInv k0 p).1 := by
    rw [Probability.PMF.uniformOfFintype_bind_bijective
      (bdRealUpdateInv_involutive (q := q) hm2 k0).bijective
      (k := fun p => G p.1) (k' := fun p => G (bdRealUpdateInv k0 p).1) (fun _ => rfl)]
    rw [uniformOfFintype_bind_prod]
    unfold bdHybridTyped
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [uniformOfFintype_bind_prod, PMF.bind_const, PMF.bind_const]
  rw [hR, PrimeOrderGroupFamily.ddhRealTupleLaw]
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdEmbedTyped, PMF.bind_bind, PMF.pure_bind]
  conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  conv_lhs => arg 2; ext r; rw [uniformOfFintype_bind_uncurry]
  rw [uniformOfFintype_bind_uncurry]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rcases p with ⟨r, α, β⟩
  dsimp only [G, bdRealUpdateInv, k0]
  refine congrArg (PMF.bind _) (funext fun s =>
    congrArg (PMF.bind _) (funext fun kExp => congrArg PMF.pure ?_))
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) ?_)
  · exact bdEmbedZ_eq F hm2 d k r α β (i : ZMod m)
  · simp only [bdEmbedTerm_real_eq F hm d k r s α β, sub_smul]
  · split_ifs
    · rfl
    · simp only [bdEmbedTerm_real_eq F hm d k r s α β, Finset.sum_smul]

private theorem bdHybridTyped_eq_updateInv (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm2 : 2 ≤ m) (d : F.Desc) (k : ℕ) (useUniformKey : Bool) :
    let q := F.order d
    let k0 : ZMod m := (k : ZMod m)
    let G : (ZMod m → ZMod q) → (ZMod m → ZMod q) →
        PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := fun r s =>
      (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
        let p := bdHybridScalar (k + 1) r s
        PMF.pure (List.ofFn (fun i : Fin m => r (i : ZMod m) • F.generator d),
          List.ofFn (fun i : Fin m => (p (i : ZMod m) - p ((i : ZMod m) - 1)) • F.generator d),
          if useUniformKey then kExp • F.generator d else (∑ i : ZMod m, p i) • F.generator d)
    bdHybridTyped F m d (k + 1) useUniformKey =
      (PMF.uniformOfFintype ((ZMod m → ZMod q) × ZMod q × ZMod q)).bind fun p =>
        (PMF.uniformOfFintype ((ZMod m → ZMod q) × ZMod q)).bind fun sg =>
          G (bdRealUpdateInv k0 p).1 (bdRandomUpdateInv k0 sg).1 := by
  intro q k0 G
  rw [Probability.PMF.uniformOfFintype_bind_bijective
    (bdRealUpdateInv_involutive (q := q) hm2 k0).bijective
    (k := fun p => (PMF.uniformOfFintype ((ZMod m → ZMod q) × ZMod q)).bind fun sg =>
      G p.1 (bdRandomUpdateInv k0 sg).1)
    (k' := fun p => (PMF.uniformOfFintype ((ZMod m → ZMod q) × ZMod q)).bind fun sg =>
      G (bdRealUpdateInv k0 p).1 (bdRandomUpdateInv k0 sg).1)
    (fun _ => rfl)]
  rw [uniformOfFintype_bind_prod]
  unfold bdHybridTyped
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [uniformOfFintype_bind_prod, PMF.bind_const, PMF.bind_const]
  rw [Probability.PMF.uniformOfFintype_bind_bijective
    (bdRandomUpdateInv_involutive (q := q) k0).bijective
    (k := fun sg : (ZMod m → ZMod q) × ZMod q => G r sg.1)
    (k' := fun sg => G r (bdRandomUpdateInv k0 sg).1) (fun _ => rfl)]
  rw [uniformOfFintype_bind_prod]
  refine congrArg (PMF.bind _) (funext fun s => (PMF.bind_const _ _).symm)

private theorem ddhRandomTupleLaw_bind_bdEmbedTyped (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) {k : ℕ} (hkm : k < m) (d : F.Desc) (useUniformKey : Bool) :
    (F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      bdHybridTyped F m d (k + 1) useUniformKey := by
  have hm2 : 2 ≤ m := by omega
  rw [bdHybridTyped_eq_updateInv F hm2 d k useUniformKey, PrimeOrderGroupFamily.ddhRandomTupleLaw]
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdEmbedTyped, PMF.bind_bind, PMF.pure_bind]
  conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  conv_lhs => arg 2; ext r; rw [uniformOfFintype_bind_uncurry]
  rw [uniformOfFintype_bind_uncurry]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rcases p with ⟨r, α, β⟩
  rw [PMF.bind_comm, uniformOfFintype_bind_uncurry]
  refine congrArg (PMF.bind _) (funext fun sg => ?_)
  rcases sg with ⟨s, γ⟩
  refine congrArg (PMF.bind _) (funext fun kExp => congrArg PMF.pure ?_)
  dsimp only [bdRealUpdateInv, bdRandomUpdateInv]
  refine Prod.ext (congrArg List.ofFn (funext fun i => ?_))
    (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) ?_)
  · exact bdEmbedZ_eq F hm2 d k r α β (i : ZMod m)
  · simp only [bdEmbedTerm_random_eq F hm hkm d r s α β γ, sub_smul]
  · split_ifs
    · rfl
    · simp only [bdEmbedTerm_random_eq F hm hkm d r s α β γ, Finset.sum_smul]

end HybridInvolution

/-! ### Executable word-level DDH reduction and security theorems -/

section WordReduction

/-- Look up the `idx`-th element of `xs : List ℕ` (default `0`) using a fold over `xs.zipIdx`. -/
@[expose] def bdListLookupNat (xs : List ℕ) (idx : ℕ) : ℕ :=
  xs.zipIdx.foldl (fun acc p => if p.2 == idx then p.1 else acc) 0

private theorem bdListLookupNat_foldl_from (xs : List ℕ) (start idx init : ℕ) :
    (xs.zipIdx start).foldl (fun acc p => if p.2 == idx then p.1 else acc) init =
      if start ≤ idx ∧ idx - start < xs.length then xs[idx - start]! else init := by
  induction xs generalizing start init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, ih]
    by_cases heq : start = idx
    · subst heq
      simp
    · by_cases hlt : start < idx
      · have hiff : (start + 1 ≤ idx ∧ idx - (start + 1) < xs.length) =
            (start ≤ idx ∧ idx - start < xs.length + 1) := propext (by omega)
        simp only [hiff]
        by_cases hc : start ≤ idx ∧ idx - start < xs.length + 1
        · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
          simp [heq, hc, hsub]
        · have hfalse : ¬ (start ≤ idx ∧ idx ≤ xs.length + start) := by omega
          simp [heq, hfalse]
      · have h2 : ¬ (start ≤ idx ∧ idx ≤ xs.length + start) := by omega
        simp [heq, hlt, h2]

private theorem bdListLookupNat_ofFn {m : ℕ} (a : Fin m → ℕ) {idx : ℕ} (hidx : idx < m) :
    bdListLookupNat (List.ofFn a) idx = a ⟨idx, hidx⟩ := by
  rw [bdListLookupNat, bdListLookupNat_foldl_from]
  simp [hidx]

private theorem encNat_length_mem_le (xs : List ℕ) (a : ℕ) (ha : a ∈ xs) :
    (encNat a).length ≤ (encList encNat xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encList_cons, List.mem_cons] at ha ⊢
    have hdel : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
      intro bs
      induction bs with
      | nil => simp [delimit]
      | cons b bs ihb => simp [delimit] at ihb ⊢; omega
    rcases ha with rfl | ha
    · have := hdel (encNat a); simp only [List.length_append] at *; omega
    · specialize ih ha; simp only [List.length_append] at *; omega

private theorem computableInPolyTime_bdListLookupNat {γ : Type} {enc : γ ↪ List Bool}
    {xs : γ → List ℕ} {idx : γ → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x => bdListLookupNat (xs x) (idx x)) enc encNat := by
  unfold bdListLookupNat
  refine ComputableInPolyTime.foldlWith_inv (encA := encProd encNat encUnary)
    (step := fun (idxVal : ℕ) (acc : ℕ) (p : ℕ × ℕ) => if p.2 == idxVal then p.1 else acc)
    hidx (ComputableInPolyTime.zipIdx encNat |>.comp hxs) (ComputableInPolyTime.const 0) ?_
    (fun x acc => (encNat acc).length ≤ max (encNat 0).length (encList encNat (xs x)).length)
    (by intro x; exact le_max_left _ _) ?_
    (size := fun x => max (encNat 0).length (encList encNat (xs x)).length) ?_
    (fun _ _ h => h)
  · have hu : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2)
        (encProd (encProd encNat encNat) (encProd encNat encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1)
        (encProd (encProd encNat encNat) (encProd encNat encUnary)) encNat := by fun_prop
    have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2)
        (encProd (encProd encNat encNat) (encProd encNat encUnary)) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1)
        (encProd (encProd encNat encNat) (encProd encNat encUnary)) encNat := by fun_prop
    have hbeq : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.2 == p.1.1))
        (encProd (encProd encNat encNat) (encProd encNat encUnary)) encBool :=
      ((by fun_prop : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
          (encProd encBool encBool) encBool).comp
        ((ComputableInPolyTime.binary_le' hu ht).prod
          (ComputableInPolyTime.binary_le' ht hu))).of_enc_eq
        fun p => congrArg encBool (Bool.eq_iff_iff.mpr (by simp; omega))
    exact (ComputableInPolyTime.ite hbeq hv ha).of_enc_eq fun p => rfl
  · intro x acc p hp hacc
    have hp1 : p.1 ∈ xs x := List.fst_mem_of_mem_zipIdx hp
    split_ifs
    · exact le_trans (encNat_length_mem_le (xs x) p.1 hp1) (le_max_right _ _)
    · exact hacc
  · exact ((PolyBounded.const _).add hxs.polyBounded_length).mono fun _ =>
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- Length-bounded gated addition for summing encoded group elements over `PrimeOrderGroupFamily`
without requiring `DecodablePrimeOrderGroupFamily`. -/
@[expose] def bdGatedAddBound (F : PrimeOrderGroupFamily) (c kB : ℕ) (d : F.Desc)
    (acc w : List Bool) : List Bool :=
  let b := c * ((F.encDesc d).length + 1) ^ kB
  let s := F.add (d, acc, w)
  if acc.length ≤ b && w.length ≤ b && s.length ≤ b then s else bdWordZero F d

private theorem computableInPolyTime_natPow_const (kB : ℕ) :
    ComputableInPolyTime (fun x : ℕ => x ^ kB) encNat encNat := by
  induction kB with
  | zero => simpa using (by fun_prop : ComputableInPolyTime (fun _ : ℕ => 1) encNat encNat)
  | succ k ih =>
    have hmul : ComputableInPolyTime (fun x : ℕ => x ^ k * x) encNat encNat := by fun_prop
    exact hmul.of_enc_eq fun x => by simp [pow_succ]

private theorem computableInPolyTime_bdGatedAddBound (F : PrimeOrderGroupFamily) (c kB : ℕ) :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => bdGatedAddBound F c kB p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
  let E := encProd F.encDesc (encProd encBits encBits)
  have hd : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.1) E F.encDesc := by
    fun_prop
  have hacc : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.1) E encBits := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.2) E encBits := by
    fun_prop
  have hlenD : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      (F.encDesc p.1).length) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_bits.comp (hd.of_enc_eq fun _ => rfl)))
  have hpow : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      c * ((F.encDesc p.1).length + 1) ^ kB) E encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c)
      ((computableInPolyTime_natPow_const kB).comp
        (ComputableInPolyTime.binary_add' hlenD (ComputableInPolyTime.const 1)))
  have hs : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      F.add (p.1, p.2.1, p.2.2)) E encBits := F.computableInPolyTime_add
  have hlenAcc : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.1.length)
      E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hacc)
  have hlenW : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.2.2.length)
      E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hw)
  have hlenS : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      (F.add (p.1, p.2.1, p.2.2)).length) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hs)
  have hzero : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => bdWordZero F p.1)
      E encBits := computableInPolyTime_bdWordZero F hd
  have hcond : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool =>
      let b := c * ((F.encDesc p.1).length + 1) ^ kB
      let s := F.add (p.1, p.2.1, p.2.2)
      p.2.1.length ≤ b && p.2.2.length ≤ b && s.length ≤ b) E encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_le' hlenAcc hpow)
        (ComputableInPolyTime.binary_le' hlenW hpow))
      (ComputableInPolyTime.binary_le' hlenS hpow)
  unfold bdGatedAddBound
  exact ComputableInPolyTime.ite hcond hs hzero

/-- Word-level transcript builder corresponding to `bdEmbedTyped` on canonical word inputs. -/
@[expose] def bdWordEmbedTranscript (F : PrimeOrderGroupFamily) (mVal c kB : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (kExp idx : ℕ) (rev : Bool) :
    List (List Bool) × List (List Bool) × List Bool :=
  let gW := F.encode d (F.generator d)
  let q := F.order d
  let idxNext := (idx + 1) % mVal
  let idxNext2 := (idx + 2) % mVal
  let idxPrev := (idx + mVal - 1) % mVal
  let rPrev := bdListLookupNat rs idxPrev
  let rNext2 := bdListLookupNat rs idxNext2
  let idxs := List.range mVal
  let rsNext := bdRotateLeft1 rs
  let tuples := idxs.zip (rs.zip (ss.zip rsNext))
  let zs := (idxs.zip rs).map fun p =>
    if p.1 == idx then uW
    else if p.1 == idxNext then vW
    else F.smul (d, p.2, gW)
  let terms := tuples.map fun t =>
    let (i, (rVal, (sVal, rNext))) := t
    if i < idx then F.smul (d, sVal, gW)
    else if i == idx then wW
    else if i == idxNext then F.smul (d, rNext2, vW)
    else if i == idxPrev then F.smul (d, rPrev, uW)
    else F.smul (d, (rVal * rNext) % q, gW)
  let xs := (terms.zip (bdRotateRight1 ([] : List Bool) terms)).map
    fun p => bdWordSub F d p.1 p.2
  let kW :=
    if rev then F.smul (d, kExp, gW)
    else terms.foldl (bdGatedAddBound F c kB d) (bdWordZero F d)
  (zs, xs, kW)

/-- Explicit PPT single-DDH adversary for `2 * m n`-hybrid Burmester–Desmedt passive security. -/
@[expose] noncomputable def bdWordEmbedDDH (F : PrimeOrderGroupFamily) (m : ℕ → ℕ) (c kB : ℕ)
    (A : BDWordDistinguisher F) :
    ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool :=
  fun n challenge => do
    let (d, uW, vW, wW) := challenge
    let j ← ProbComp.sampleModNat n (2 * m n)
    let rs ← bdWordSampleExps F (m n) n d
    let ss ← bdWordSampleExps F (m n) n d
    let kExp ← F.sampleExp n d
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    let (zs, xs, kW) := bdWordEmbedTranscript F (m n) c kB d uW vW wW rs ss kExp idx rev
    let b ← A n d zs xs kW
    return if rev then !b else b

private theorem encBits_length_le (w : List Bool) :
    (encBits w).length ≤ 2 * w.length + 2 := by
  simp only [encBits_apply]
  induction w with
  | nil => simp
  | cons b w ih => simp at ih ⊢; omega

private theorem bdWordEmbedZ_mod_eq {mVal : ℕ} {i k : ℕ}
    (hi : i < mVal) (hk : k < mVal) :
    i = k ↔ (((⟨i, hi⟩ : Fin mVal) : ZMod mVal) = (k : ZMod mVal)) := by
  constructor
  · intro h; simp [h]
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] using hv

private theorem bdWordEmbedTranscript_zs (F : PrimeOrderGroupFamily) {mVal c kB : ℕ}
    [NeZero mVal] (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).1 =
      List.ofFn fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal)) := by
  intro r
  apply List.ext_getElem (by simp [bdWordEmbedTranscript])
  intro i hi hi'
  have him : i < mVal := by simpa [bdWordEmbedTranscript] using hi
  simp only [bdWordEmbedTranscript, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn, F.smul_encode, bdEmbedZ]
  have h0 : (i == idx) = decide (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    exact bdWordEmbedZ_mod_eq him hidx
  have h1 : (i == (idx + 1) % mVal) =
      decide (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) + 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← zmod_cast_succ_mod (m := mVal) idx]
    exact bdWordEmbedZ_mod_eq him (Nat.mod_lt _ (NeZero.pos mVal))
  split_ifs with c0 c1 <;> simp_all [r, ZMod.val_natCast, Nat.mod_eq_of_lt him]

private def bdEmbedTermsRaw (F : PrimeOrderGroupFamily) (mVal : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (idx : ℕ) : List (List Bool) :=
  let gW := F.encode d (F.generator d)
  let q := F.order d
  let idxNext := (idx + 1) % mVal
  let idxNext2 := (idx + 2) % mVal
  let idxPrev := (idx + mVal - 1) % mVal
  let rPrev := bdListLookupNat rs idxPrev
  let rNext2 := bdListLookupNat rs idxNext2
  let tuples := (List.range mVal).zip (rs.zip (ss.zip (bdRotateLeft1 rs)))
  tuples.map fun t =>
    let (i, (rVal, (sVal, rNext))) := t
    if i < idx then F.smul (d, sVal, gW)
    else if i == idx then wW
    else if i == idxNext then F.smul (d, rNext2, vW)
    else if i == idxPrev then F.smul (d, rPrev, uW)
    else F.smul (d, (rVal * rNext) % q, gW)

private theorem bdWordEmbedTranscript_terms (F : PrimeOrderGroupFamily) {mVal : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (idx : ℕ) (hidx : idx < mVal) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) idx =
      List.ofFn fun i : Fin mVal =>
        F.encode d (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal)) := by
  intro r s
  have hPrevIdx : (idx + mVal - 1) % mVal < mVal := Nat.mod_lt _ (by omega)
  have hNext2Idx : (idx + 2) % mVal < mVal := Nat.mod_lt _ (by omega)
  apply List.ext_getElem (by simp [bdEmbedTermsRaw])
  intro i hi hi'
  have him : i < mVal := by simpa [bdEmbedTermsRaw] using hi
  have hrNext : (bdRotateLeft1 (List.ofFn a))[i]'(by simp [him]) =
      a ⟨(i + 1) % mVal, Nat.mod_lt _ (by omega)⟩ := by
    rw [bdRotateLeft1_getElem (xs := List.ofFn a) i (by simp [him])]; simp
  simp only [bdEmbedTermsRaw, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn, hrNext, bdListLookupNat_ofFn a hPrevIdx,
    bdListLookupNat_ofFn a hNext2Idx, F.smul_encode, ZMod.natCast_mod, Nat.cast_mul, bdEmbedTerm]
  have hlt : i < idx ↔ ((⟨i, him⟩ : Fin mVal) : ZMod mVal).val < idx := by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt him]
  have heq0 : i = idx ↔ (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal)) :=
    bdWordEmbedZ_mod_eq him hidx
  have heq1 : i = (idx + 1) % mVal ↔
      (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) + 1) := by
    rw [← zmod_cast_succ_mod (m := mVal) idx]
    exact bdWordEmbedZ_mod_eq him (Nat.mod_lt _ (by omega))
  have heqm : i = (idx + mVal - 1) % mVal ↔
      (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) - 1) := by
    rw [← zmod_cast_pred_mod hidx]
    exact bdWordEmbedZ_mod_eq him hPrevIdx
  have hidx2 : ((idx : ZMod mVal) + 2).val = (idx + 2) % mVal := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, ZMod.val_natCast]
  simp only [beq_iff_eq, hlt, heq0, heq1, heqm]
  split_ifs <;> simp_all [r, s, ZMod.val_natCast, Nat.mod_eq_of_lt him,
    zmod_cast_succ_val i, zmod_cast_pred_val hidx]

private theorem bdWordEmbedTranscript_xs (F : PrimeOrderGroupFamily) {mVal c kB : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).2.1 =
      List.ofFn fun i : Fin mVal => F.encode d
        (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
          bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1)) := by
  intro r s
  have hterms := bdWordEmbedTranscript_terms F hm3 d u v w a b idx hidx
  let terms := bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
    (List.ofFn a) (List.ofFn b) idx
  change (terms.zip (bdRotateRight1 ([] : List Bool) terms)).map
      (fun p => bdWordSub F d p.1 p.2) = _
  dsimp only [terms]; rw [hterms]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have him : i < mVal := by simpa using hi
  have hrot := bdRotateRight1_getElem ([] : List Bool)
    (xs := List.ofFn fun j : Fin mVal =>
      F.encode d (bdEmbedTerm F mVal d idx u v w r s (j : ZMod mVal))) i (by simp [him])
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn] at hrot ⊢
  rw [hrot]
  simp only [List.length_ofFn, bdWordSub_encode, zmod_cast_pred_mod him]
  dsimp only [r, s]

private theorem bdWordEmbedTranscript_kW (F : PrimeOrderGroupFamily) {mVal c kB : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc) (hBound : ∀ x : F.Carrier d,
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (u v w : F.Carrier d) (a b : Fin mVal → ℕ) (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).2.2 =
      F.encode d (if rev then (kExp : ZMod (F.order d)) • F.generator d
        else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i) := by
  intro r s
  have hterms := bdWordEmbedTranscript_terms F hm3 d u v w a b idx hidx
  dsimp only [bdWordEmbedTranscript]
  split_ifs with hrev
  · simp [F.smul_encode]
  · change (bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) idx).foldl (bdGatedAddBound F c kB d) (bdWordZero F d) = _
    rw [hterms]
    have hgate : ∀ (l : List (F.Carrier d)) (init : F.Carrier d),
        (l.map (F.encode d)).foldl (bdGatedAddBound F c kB d) (F.encode d init) =
          F.encode d (init + l.sum) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x l ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, List.sum_cons]
        have hstep : bdGatedAddBound F c kB d (F.encode d init) (F.encode d x) =
            F.encode d (init + x) := by simp [bdGatedAddBound, F.add_encode, hBound]
        rw [hstep, ih, add_assoc]
    have hmap : (List.ofFn fun i : Fin mVal =>
        F.encode d (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal))) =
        ((List.finRange mVal).map fun i : Fin mVal =>
          bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal)).map (F.encode d) := by
      rw [List.ofFn_eq_map, List.map_map]; rfl
    rw [hmap, bdWordZero_encode, hgate, zero_add]
    congr 1; rw [← Fin.sum_univ_def]
    cases mVal with
    | zero => omega
    | succ k =>
      refine Finset.sum_congr rfl fun (x : ZMod (k + 1)) _ => ?_
      change bdEmbedTerm F (k + 1) d idx u v w r s ((x.val : ℕ) : ZMod (k + 1)) =
        bdEmbedTerm F (k + 1) d idx u v w r s x
      rw [ZMod.natCast_zmod_val x]

private theorem bdWordEmbedTranscript_encode (F : PrimeOrderGroupFamily) {mVal c kB : ℕ}
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc) (hBound : ∀ x : F.Carrier d,
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (u v w : F.Carrier d) (a b : Fin mVal → ℕ) (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev =
      (List.ofFn (fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal))),
       List.ofFn (fun i : Fin mVal => F.encode d
         (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
           bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1))),
       F.encode d (if rev then (kExp : ZMod (F.order d)) • F.generator d
         else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i)) :=
  Prod.ext (bdWordEmbedTranscript_zs F d u v w a b kExp idx hidx rev)
    (Prod.ext (bdWordEmbedTranscript_xs F hm3 d u v w a b kExp idx hidx rev)
      (bdWordEmbedTranscript_kW F hm3 d hBound u v w a b kExp idx hidx rev))

private abbrev BDEmbedCtx (F : PrimeOrderGroupFamily) :=
  ℕ × F.Desc × List Bool × List Bool × List Bool × List ℕ × List ℕ × ℕ × ℕ

private abbrev encBDEmbedCtx (F : PrimeOrderGroupFamily) : BDEmbedCtx F ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
    (encProd (encList encNat) (encProd (encList encNat) (encProd encNat encNat)))))))

private abbrev BDTermParams (F : PrimeOrderGroupFamily) : Type :=
  F.Desc × List Bool × List Bool × List Bool × List Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev encBDTermParams (F : PrimeOrderGroupFamily) : BDTermParams F ↪ List Bool :=
  encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits (encProd encBits
    (encProd encNat (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))))))))

private def bdEmbedTermStep (F : PrimeOrderGroupFamily)
    (q : BDTermParams F × (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  if q.2.1 < q.1.2.2.2.2.2.1 then F.smul (q.1.1, q.2.2.2.1, q.1.2.1)
  else if q.2.1 == q.1.2.2.2.2.2.1 then q.1.2.2.2.2.1
  else if q.2.1 == q.1.2.2.2.2.2.2.1 then F.smul (q.1.1, q.1.2.2.2.2.2.2.2.2.2.2, q.1.2.2.2.1)
  else if q.2.1 == q.1.2.2.2.2.2.2.2.1 then F.smul (q.1.1, q.1.2.2.2.2.2.2.2.2.2.1, q.1.2.2.1)
  else F.smul (q.1.1, (q.2.2.1 * q.2.2.2.2) % q.1.2.2.2.2.2.2.2.2.1, q.1.2.1)

private theorem computableInPolyTime_bdEmbedTermStep (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (bdEmbedTermStep F)
      (encProd (encBDTermParams F) (encProd encNat (encProd encNat (encProd encNat encNat))))
      encBits := by
  let E := encProd (encBDTermParams F) (encProd encNat (encProd encNat (encProd encNat encNat)))
  have h1 := F.computableInPolyTime_smul.comp
    ((by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.1) E F.encDesc).prod
      ((by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.2.2.2.1)
          E encNat).prod
        (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.2.1) E encBits)))
  have h2 := F.computableInPolyTime_smul.comp
    ((by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.1) E F.encDesc).prod
      ((by fun_prop : ComputableInPolyTime
          (fun q : BDTermParams F × _ => q.1.2.2.2.2.2.2.2.2.2.2) E encNat).prod
        (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.2.2.2.1)
          E encBits)))
  have h3 := F.computableInPolyTime_smul.comp
    ((by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.1) E F.encDesc).prod
      ((by fun_prop : ComputableInPolyTime
          (fun q : BDTermParams F × _ => q.1.2.2.2.2.2.2.2.2.2.1) E encNat).prod
        (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.2.2.1)
          E encBits)))
  have h4 := F.computableInPolyTime_smul.comp
    ((by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.1) E F.encDesc).prod
      ((ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul'
            (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.2.2.1) E encNat)
            (by fun_prop : ComputableInPolyTime
              (fun q : BDTermParams F × _ => q.2.2.2.2) E encNat))
          (by fun_prop : ComputableInPolyTime
            (fun q : BDTermParams F × _ => q.1.2.2.2.2.2.2.2.2.1) E encNat)).prod
        (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.2.1) E encBits)))
  have hc0 := ComputableInPolyTime.binary_lt'
    (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.2.1) E encNat)
    (by fun_prop : ComputableInPolyTime
      (fun q : BDTermParams F × _ => q.1.2.2.2.2.2.1) E encNat)
  have hc1 : ComputableInPolyTime
      (fun q : BDTermParams F × _ => (q.2.1 == q.1.2.2.2.2.2.1)) E encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun q : BDTermParams F × _ => (q.2.1 == q.1.2.2.2.2.2.2.1)) E encBool := by fun_prop
  have hc3 : ComputableInPolyTime
      (fun q : BDTermParams F × _ => (q.2.1 == q.1.2.2.2.2.2.2.2.1)) E encBool := by fun_prop
  exact (ComputableInPolyTime.ite hc0 h1
    (ComputableInPolyTime.ite hc1
      (by fun_prop : ComputableInPolyTime (fun q : BDTermParams F × _ => q.1.2.2.2.2.1) E encBits)
      (ComputableInPolyTime.ite hc2 h2 (ComputableInPolyTime.ite hc3 h3 h4)))).of_enc_eq
    fun q => congrArg encBits
      (by simp only [bdEmbedTermStep, decide_eq_true_eq, Function.comp_apply])

private theorem computableInPolyTime_bdEmbedTermsRaw (F : PrimeOrderGroupFamily)
    {γ : Type} {enc : γ ↪ List Bool} {mUn : γ → ℕ} {d : γ → F.Desc}
    {uW vW wW : γ → List Bool} {rs ss : γ → List ℕ} {idx : γ → ℕ}
    (hm : ComputableInPolyTime mUn enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uW enc encBits) (hv : ComputableInPolyTime vW enc encBits)
    (hw : ComputableInPolyTime wW enc encBits) (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hss : ComputableInPolyTime ss enc (encList encNat))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime
      (fun x => bdEmbedTermsRaw F (mUn x) (d x) (uW x) (vW x) (wW x) (rs x) (ss x) (idx x))
      enc (encList encBits) := by
  let htuples : ComputableInPolyTime
      (fun x => (List.range (mUn x)).zip (rs x |>.zip (ss x |>.zip (bdRotateLeft1 (rs x)))))
      enc (encList (encProd encNat (encProd encNat (encProd encNat encNat)))) :=
    ComputableInPolyTime.zip _ _ |>.comp
      ((ComputableInPolyTime.range_binary.comp hm).prod
        ((ComputableInPolyTime.zip _ _).comp (hrs.prod ((ComputableInPolyTime.zip _ _).comp
          (hss.prod (computableInPolyTime_bdRotateLeft1 0 hrs))))))
  let hmBin := ComputableInPolyTime.unary_to_binary.comp hm
  let hgW := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  let hq := PrimeOrderGroupFamily.computableInPolyTime_order_comp hd
  let hidx1 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 1)) hmBin
  let hidx2 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 2)) hmBin
  let hidxP := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hidx hmBin)
      (ComputableInPolyTime.const 1)) hmBin
  let hrP := computableInPolyTime_bdListLookupNat hrs hidxP
  let hrN2 := computableInPolyTime_bdListLookupNat hrs hidx2
  let hpar : ComputableInPolyTime (fun x => (d x, F.encode (d x) (F.generator (d x)), uW x, vW x,
      wW x, idx x, (idx x + 1) % mUn x, (idx x + mUn x - 1) % mUn x, F.order (d x),
      bdListLookupNat (rs x) ((idx x + mUn x - 1) % mUn x),
      bdListLookupNat (rs x) ((idx x + 2) % mUn x)))
      enc (encBDTermParams F) :=
    hd.prod (hgW.prod (hu.prod (hv.prod (hw.prod (hidx.prod (hidx1.prod
      (hidxP.prod (hq.prod (hrP.prod hrN2)))))))))
  exact (ComputableInPolyTime.mapWith (computableInPolyTime_bdEmbedTermStep F)
    hpar htuples).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bdWordEmbedKey (F : PrimeOrderGroupFamily) (c kB : ℕ)
    (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    {γ : Type} {enc : γ ↪ List Bool} {d : γ → F.Desc} {terms : γ → List (List Bool)}
    {kExp : γ → ℕ} {rev : γ → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hterms : ComputableInPolyTime terms enc (encList encBits))
    (hkExp : ComputableInPolyTime kExp enc encNat)
    (hrev : ComputableInPolyTime rev enc encBool) :
    ComputableInPolyTime (fun x =>
      if rev x then F.smul (d x, kExp x, F.encode (d x) (F.generator (d x)))
      else (terms x).foldl (bdGatedAddBound F c kB (d x)) (bdWordZero F (d x))) enc encBits := by
  let hgW := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hthen : ComputableInPolyTime
      (fun x => F.smul (d x, kExp x, F.encode (d x) (F.generator (d x)))) enc encBits :=
    F.computableInPolyTime_smul.comp (hd.prod (hkExp.prod hgW))
  have hzero : ComputableInPolyTime (fun x => bdWordZero F (d x)) enc encBits :=
    computableInPolyTime_bdWordZero F hd
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool => bdGatedAddBound F c kB p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encBits) encBits) encBits :=
    (computableInPolyTime_bdGatedAddBound F c kB).comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (F.Desc × List Bool) × List Bool => (p.1.1, (p.1.2, p.2)))
        (encProd (encProd F.encDesc encBits) encBits)
        (encProd F.encDesc (encProd encBits encBits)))
  have hdel : ∀ bs : List Bool, bs.length ≤ (delimit bs).length := by
    intro bs
    induction bs with | nil => simp [delimit] | cons b bs ih => simp [delimit] at ih ⊢; omega
  have hfold : ComputableInPolyTime
      (fun x => (terms x).foldl (bdGatedAddBound F c kB (d x)) (bdWordZero F (d x)))
      enc encBits := by
    refine ComputableInPolyTime.foldlWith_inv hd hterms hzero hstep
      (fun x acc => acc.length ≤ c * ((F.encDesc (d x)).length + 1) ^ kB)
      (fun x => by rw [bdWordZero_encode]; exact hBound (d x) 0) ?_
      (size := fun x => 2 * (c * ((F.encDesc (d x)).length + 1) ^ kB) + 2) ?_
      (fun x acc h => (encBits_length_le acc).trans (by omega))
    · intro x acc w _ hacc
      dsimp only [bdGatedAddBound]
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      · rw [bdWordZero_encode]; exact hBound (d x) 0
    · have hlenD : PolyBounded (fun x => (enc x).length) (fun x => (F.encDesc (d x)).length) :=
        hd.polyBounded_length
      have h1 := PolyBounded.add hlenD (PolyBounded.const 1)
      have hpow : PolyBounded (fun x => (enc x).length)
          (fun x => ((F.encDesc (d x)).length + 1) ^ kB) := by
        clear hBound hstep hthen hzero
        induction kB with
        | zero => simpa using PolyBounded.const 1
        | succ k ih => simpa [pow_succ] using PolyBounded.mul ih h1
      exact PolyBounded.add (PolyBounded.mul (PolyBounded.const 2)
        (PolyBounded.mul (PolyBounded.const c) hpow)) (PolyBounded.const 2)
  exact ComputableInPolyTime.ite hrev hthen hfold

private theorem computableInPolyTime_bdEmbedZs (F : PrimeOrderGroupFamily) (c kB : ℕ)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun q : BDEmbedCtx F =>
      let (n, d, uW, vW, wW, rs, ss, kExp, j) := q
      let rev := m n ≤ j
      let idx := if j < m n then j else 2 * m n - 1 - j
      (bdWordEmbedTranscript F (m n) c kB d uW vW wW rs ss kExp idx rev).1)
      (encBDEmbedCtx F) (encList encBits) := by
  let E := encBDEmbedCtx F
  have hn : ComputableInPolyTime (fun q : BDEmbedCtx F => q.1) E encUnary := by fun_prop
  have hmUn : ComputableInPolyTime (fun q : BDEmbedCtx F => m q.1) E encUnary := hm.comp hn
  have hmBin : ComputableInPolyTime (fun q : BDEmbedCtx F => m q.1) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmUn
  have hd : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.1) E F.encDesc := by fun_prop
  have hu : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.1) E encBits := by fun_prop
  have hv : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.1) E encBits := by fun_prop
  have hrs : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.1) E (encList encNat) := by
    fun_prop
  have hj : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.2.2.2) E encNat := by
    fun_prop
  have hidx := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hj hmBin) hj
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hmBin)
        (ComputableInPolyTime.const 1)) hj)
  let hgW := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  let htuples := ComputableInPolyTime.zip _ _ |>.comp
    ((ComputableInPolyTime.range_binary.comp hmUn).prod hrs)
  let hidxN := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 1)) hmBin
  let encZP := encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
    (encProd encNat encNat))))
  let EZ := encProd encZP (encProd encNat encNat)
  have hstep : ComputableInPolyTime (fun p :
      (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ =>
      if p.2.1 == p.1.2.2.2.2.1 then p.1.2.2.1
      else if p.2.1 == p.1.2.2.2.2.2 then p.1.2.2.2.1
      else F.smul (p.1.1, p.2.2, p.1.2.1)) EZ encBits := by
    have hsm := F.computableInPolyTime_smul.comp
      ((by fun_prop : ComputableInPolyTime
          (fun p : (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ => p.1.1)
          EZ F.encDesc).prod
        ((by fun_prop : ComputableInPolyTime
            (fun p : (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ => p.2.2)
            EZ encNat).prod
          (by fun_prop : ComputableInPolyTime
            (fun p : (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ => p.1.2.1)
            EZ encBits)))
    have hc0 : ComputableInPolyTime (fun p :
        (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ =>
        p.2.1 == p.1.2.2.2.2.1) EZ encBool := by fun_prop
    have hc1 : ComputableInPolyTime (fun p :
        (F.Desc × List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ × ℕ =>
        p.2.1 == p.1.2.2.2.2.2) EZ encBool := by fun_prop
    exact ComputableInPolyTime.ite hc0 (by fun_prop)
      (ComputableInPolyTime.ite hc1 (by fun_prop) hsm)
  have hraw : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      let idx := if q.2.2.2.2.2.2.2.2 < m q.1 then q.2.2.2.2.2.2.2.2
        else 2 * m q.1 - 1 - q.2.2.2.2.2.2.2.2
      ((List.range (m q.1)).zip q.2.2.2.2.2.1).map fun p =>
        if p.1 == idx then q.2.2.1
        else if p.1 == (idx + 1) % m q.1 then q.2.2.2.1
        else F.smul (q.2.1, p.2, F.encode q.2.1 (F.generator q.2.1))) E (encList encBits) :=
    (ComputableInPolyTime.mapWith hstep
      (hd.prod (hgW.prod (hu.prod (hv.prod (hidx.prod hidxN))))) htuples).of_enc_eq fun q => by
        simp only [Function.comp_def, decide_eq_true_eq]
  refine hraw.of_enc_eq fun q => ?_
  rfl

private theorem computableInPolyTime_bdWordEmbedTranscript (F : PrimeOrderGroupFamily)
    (c kB : ℕ) (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun q : BDEmbedCtx F =>
      let (n, d, uW, vW, wW, rs, ss, kExp, j) := q
      let rev := m n ≤ j
      let idx := if j < m n then j else 2 * m n - 1 - j
      bdWordEmbedTranscript F (m n) c kB d uW vW wW rs ss kExp idx rev)
      (encBDEmbedCtx F) encBDWordTuple := by
  let E := encBDEmbedCtx F
  have hn : ComputableInPolyTime (fun q : BDEmbedCtx F => q.1) E encUnary := by fun_prop
  have hmUn : ComputableInPolyTime (fun q : BDEmbedCtx F => m q.1) E encUnary := hm.comp hn
  have hmBin : ComputableInPolyTime (fun q : BDEmbedCtx F => m q.1) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmUn
  have hd : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.1) E F.encDesc := by fun_prop
  have hu : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.1) E encBits := by fun_prop
  have hv : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.1) E encBits := by fun_prop
  have hw : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.1) E encBits := by fun_prop
  have hrs : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.1) E (encList encNat) := by
    fun_prop
  have hss : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.2.1) E
      (encList encNat) := by fun_prop
  have hkExp : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.2.2.1) E encNat := by
    fun_prop
  have hj : ComputableInPolyTime (fun q : BDEmbedCtx F => q.2.2.2.2.2.2.2.2) E encNat := by
    fun_prop
  have hrev := ComputableInPolyTime.binary_le' hmBin hj
  have hidx := ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hj hmBin) hj
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hmBin)
        (ComputableInPolyTime.const 1)) hj)
  have hzs := computableInPolyTime_bdEmbedZs F c kB hm
  have hterms := computableInPolyTime_bdEmbedTermsRaw F hmUn hd hu hv hw hrs hss hidx
  have hxs : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      (bdWordEmbedTranscript F (m q.1) c kB q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        (if q.2.2.2.2.2.2.2.2 < m q.1 then q.2.2.2.2.2.2.2.2
          else 2 * m q.1 - 1 - q.2.2.2.2.2.2.2.2)
        (decide (m q.1 ≤ q.2.2.2.2.2.2.2.2))).2.1) E (encList encBits) := by
    refine (ComputableInPolyTime.mapWith
      (computableInPolyTime_bdWordSub F
        (by fun_prop : ComputableInPolyTime
          (fun p : F.Desc × List Bool × List Bool => p.1)
          (encProd F.encDesc (encProd encBits encBits)) F.encDesc)
        (by fun_prop : ComputableInPolyTime
          (fun p : F.Desc × List Bool × List Bool => p.2.1)
          (encProd F.encDesc (encProd encBits encBits)) encBits)
        (by fun_prop : ComputableInPolyTime
          (fun p : F.Desc × List Bool × List Bool => p.2.2)
          (encProd F.encDesc (encProd encBits encBits)) encBits))
      hd ((ComputableInPolyTime.zip _ _).comp
        (hterms.prod (computableInPolyTime_bdRotateRight1 ([] : List Bool) hterms)))).of_enc_eq
      fun q => ?_
    simp only [Function.comp_def, decide_eq_true_eq, bdWordEmbedTranscript, bdEmbedTermsRaw]
  have hkW : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      (bdWordEmbedTranscript F (m q.1) c kB q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        (if q.2.2.2.2.2.2.2.2 < m q.1 then q.2.2.2.2.2.2.2.2
          else 2 * m q.1 - 1 - q.2.2.2.2.2.2.2.2)
        (decide (m q.1 ≤ q.2.2.2.2.2.2.2.2))).2.2) E encBits := by
    refine (computableInPolyTime_bdWordEmbedKey F c kB hBound hd hterms hkExp hrev).of_enc_eq
      fun q => ?_
    simp only [decide_eq_true_eq, bdWordEmbedTranscript, bdEmbedTermsRaw]
  exact (hzs.prod (hxs.prod hkW)).of_enc_eq fun q => by
    rcases q with ⟨n, d, uW, vW, wW, rs, ss, kExp, j⟩; rfl

private theorem isPPT_bdWordEmbedDDH (F : PrimeOrderGroupFamily) {c kB : ℕ}
    (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    {A : BDWordDistinguisher F} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
      encBool (fun x => bdWordEmbedDDH F m c kB A x.1 x.2) := by
  let E0 := encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
  have hn0 : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool => x.1)
      E0 encUnary := by fun_prop
  have hmBin0 : ComputableInPolyTime
      (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool => 2 * m x.1) E0 encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_to_binary.comp (hm.comp hn0))
  have hj : IsPPTOn E0 encNat fun x => ProbComp.sampleModNat x.1 (2 * m x.1) :=
    isPPTOn_sampleModNat hn0 hmBin0
  refine IsPPTOn.bind_with hj ?_
  have hrs : IsPPTOn (encProd E0 encNat) (encList encNat) fun x =>
      bdWordSampleExps F (m x.1.1) x.1.1 x.1.2.1 :=
    isPPTOn_bdWordSampleExps F (hm.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  refine IsPPTOn.bind_with hrs ?_
  have hss : IsPPTOn (encProd (encProd E0 encNat) (encList encNat)) (encList encNat) fun x =>
      bdWordSampleExps F (m x.1.1.1) x.1.1.1 x.1.1.2.1 :=
    isPPTOn_bdWordSampleExps F (hm.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  refine IsPPTOn.bind_with hss ?_
  have hk : IsPPTOn (encProd (encProd (encProd E0 encNat) (encList encNat)) (encList encNat))
      encNat fun x => F.sampleExp x.1.1.1.1 x.1.1.1.2.1 :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  refine IsPPTOn.bind_with hk ?_
  let E4 := encProd (encProd (encProd (encProd E0 encNat) (encList encNat)) (encList encNat)) encNat
  have hctx : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => (x.1.1.1.1.1, x.1.1.1.1.2.1, x.1.1.1.1.2.2.1,
          x.1.1.1.1.2.2.2.1, x.1.1.1.1.2.2.2.2, x.1.1.2, x.1.2, x.2, x.1.1.1.2))
      E4 (encBDEmbedCtx F) := by fun_prop
  have htr := (computableInPolyTime_bdWordEmbedTranscript F c kB hBound hm).comp hctx
  have hn4 : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => x.1.1.1.1.1) E4 encUnary := by fun_prop
  have hd4 : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => x.1.1.1.1.2.1) E4 F.encDesc := by fun_prop
  have hA' := hA.comp hn4 hd4
    ((by fun_prop : ComputableInPolyTime (fun t => t.1) encBDWordTuple (encList encBits)).comp htr)
    ((by fun_prop : ComputableInPolyTime (fun t => t.2.1) encBDWordTuple
      (encList encBits)).comp htr)
    ((by fun_prop : ComputableInPolyTime (fun t => t.2.2) encBDWordTuple encBits).comp htr)
  refine IsPPTOn.bind_with hA' ?_
  have hmB : ComputableInPolyTime (fun x : _ × Bool => m x.1.1.1.1.1.1) (encProd E4 encBool)
      encNat := ComputableInPolyTime.unary_to_binary.comp (hm.comp (by fun_prop))
  have hj4 : ComputableInPolyTime (fun x : (((((ℕ × F.Desc × List Bool × List Bool ×
      List Bool) × ℕ) × List ℕ) × List ℕ) × ℕ) × Bool => x.1.1.1.1.2)
      (encProd E4 encBool) encNat := by fun_prop
  have hrev := ComputableInPolyTime.binary_le' hmB hj4
  have hnot : ComputableInPolyTime (fun x : (((((ℕ × F.Desc × List Bool × List Bool ×
      List Bool) × ℕ) × List ℕ) × List ℕ) × ℕ) × Bool => !x.2)
      (encProd E4 encBool) encBool := ComputableInPolyTime.bool_not.comp (by fun_prop)
  have hid : ComputableInPolyTime (fun x : (((((ℕ × F.Desc × List Bool × List Bool ×
      List Bool) × ℕ) × List ℕ) × List ℕ) × ℕ) × Bool => x.2)
      (encProd E4 encBool) encBool := by fun_prop
  exact (ComputableInPolyTime.ite hrev hnot hid).isPPTOn.congr
    fun x => by simp only [decide_eq_true_eq]

private theorem polynomiallyBounded_of_computableInPolyTime_unary {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) : PolynomiallyBounded m := by
  obtain ⟨g, hg, hle⟩ := hm.polyBounded_length
  have henc : ∀ k : ℕ, (encUnary k).length = k := by intro k; simp [encUnary_apply]
  exact hg.mono_of_le (show m ≤ g from fun a => by simpa [henc] using hle a)

private theorem succProbability_map_not (g : Game) :
    (Game.succProbability (PMF.map Bool.not g) : ℝ) = 1 - (g.succProbability : ℝ) := by
  rw [Game.succProbability_not, Game.failProbability_eq,
    NNReal.coe_sub g.succProbability_le_one, NNReal.coe_one]

private noncomputable def bdEmbedWordWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (c kB : ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (tupleLaw d).bind fun t =>
      (ProbComp.sampleModNat n (2 * m n)).eval.bind fun j =>
        (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
          (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
            (F.sampleExp n d).eval.bind fun kExp =>
              let rev := m n ≤ j
              let idx := if j < m n then j else 2 * m n - 1 - j
              let tr := bdWordEmbedTranscript F (m n) c kB d (F.encode d t.1) (F.encode d t.2.1)
                (F.encode d t.2.2) rs ss kExp idx rev
              (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

private noncomputable def bdEmbedExactWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (2 * m))).bind fun j =>
    (setup n).bind fun d =>
      let rev := m ≤ j.val
      let idx := if j.val < m then j.val else 2 * m - 1 - j.val
      (tupleLaw d).bind fun t =>
        (bdEmbedTyped F m d idx rev t).bind fun tr =>
          let w := encodeTranscript F d tr
          (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)

private theorem bdWordEmbedDDH_ddhRealGame_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (c kB : ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m c kB A
    F.ddhRealGame setup
        (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n =
      bdEmbedWordWithTupleLaw F setup F.ddhRealTupleLaw m c kB A n := by
  unfold PrimeOrderGroupFamily.ddhRealGame Game.withSetup ddhRealExperiment
    PrimeOrderGroupFamily.ddhRealTupleLaw bdWordEmbedDDH bdEmbedWordWithTupleLaw
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
    PMF.map, Function.comp_def]
  have hif : ∀ (p : Prop) [Decidable p] (x : Bool),
      (if p then Bool.not else id) x = (if p then !x else x) := fun p _ x => by split_ifs <;> rfl
  simp only [hif]

private theorem bdWordEmbedDDH_ddhRandomGame_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (c kB : ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m c kB A
    F.ddhRandomGame setup
        (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n =
      bdEmbedWordWithTupleLaw F setup F.ddhRandomTupleLaw m c kB A n := by
  unfold PrimeOrderGroupFamily.ddhRandomGame Game.withSetup ddhRandomExperiment
    PrimeOrderGroupFamily.ddhRandomTupleLaw bdWordEmbedDDH bdEmbedWordWithTupleLaw
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
    PMF.map, Function.comp_def]
  have hif : ∀ (p : Prop) [Decidable p] (x : Bool),
      (if p then Bool.not else id) x = (if p then !x else x) := fun p _ x => by split_ifs <;> rfl
  simp only [hif]

private noncomputable def bdEmbedEvalF (F : PrimeOrderGroupFamily) (mVal : ℕ) [NeZero mVal]
    (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ) (rev : Bool) (A : BDWordDistinguisher F)
    (n : ℕ) (r s : ZMod mVal → ZMod (F.order d)) (kElem : F.Carrier d) : Game :=
  let zs := List.ofFn fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal))
  let xs := List.ofFn fun i : Fin mVal => F.encode d
    (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
      bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1))
  let kW := F.encode d
    (if rev then kElem else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i)
  (A n d zs xs kW).eval.map (if rev then Bool.not else id)

private theorem bdEmbedInner_wordRun_eq (F : PrimeOrderGroupFamily) (mVal n c kB : ℕ)
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc) (hBound : ∀ x : F.Carrier d,
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (u v w : F.Carrier d) (idx : ℕ) (hidx : idx < mVal) (rev : Bool)
    (A : BDWordDistinguisher F) :
    ((bdWordSampleExps F mVal n d).eval.bind fun rs =>
      (bdWordSampleExps F mVal n d).eval.bind fun ss =>
        (F.sampleExp n d).eval.bind fun kExp =>
          let tr := bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v)
            (F.encode d w) rs ss kExp idx rev
          (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)) =
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun a =>
        (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
          (F.sampleExp n d).eval.bind fun kExp =>
            bdEmbedEvalF F mVal d u v w idx rev A n
              (fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d)))
              (fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d)))
              ((kExp : ZMod (F.order d)) • F.generator d) := by
  simp only [bdWordSampleExps, ProbComp.eval_replicate_iid, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun kExp => ?_)))
  simp [bdWordEmbedTranscript_encode F hm3 d hBound u v w a b kExp idx hidx rev,
    bdEmbedEvalF]

private theorem advantage_bdEmbedInner_close_le (F : PrimeOrderGroupFamily) (mVal n c kB : ℕ)
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc) (hBound : ∀ x : F.Carrier d,
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (u v w : F.Carrier d) (idx : ℕ) (hidx : idx < mVal) (rev : Bool)
    (A : BDWordDistinguisher F) :
    let wordRun : Game :=
      (bdWordSampleExps F mVal n d).eval.bind fun rs =>
        (bdWordSampleExps F mVal n d).eval.bind fun ss =>
          (F.sampleExp n d).eval.bind fun kExp =>
            let tr := bdWordEmbedTranscript F mVal c kB d (F.encode d u) (F.encode d v)
              (F.encode d w) rs ss kExp idx rev
            (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)
    let typedRun : Game :=
      (bdEmbedTyped F mVal d idx rev (u, v, w)).bind fun tr =>
        let tw := encodeTranscript F d tr
        (A n d tw.1 tw.2.1 tw.2.2).eval.map (if rev then Bool.not else id)
    wordRun.advantage typedRun ≤ (2 * (mVal : ℝ≥0) + 1) / 2 ^ n := by
  intro wordRun typedRun
  let q := F.order d
  let evalF' : (Fin mVal → ZMod q) → (Fin mVal → ZMod q) → F.Carrier d → Game :=
    fun ua ub k => bdEmbedEvalF F mVal d u v w idx rev A n
      (finToZModFunEquiv mVal (ZMod q) ua) (finToZModFunEquiv mVal (ZMod q) ub) k
  have hw_eq := bdEmbedInner_wordRun_eq F mVal n c kB hm3 d hBound u v w idx hidx rev A
  have ht_eq : typedRun =
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
        (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ub =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            evalF' ua ub (γ • F.generator d) := by
    simp only [typedRun, bdEmbedTyped, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    simp_rw [← pmf_map_finToZModFunEquiv_iid mVal]
    simp only [PMF.bind_map, Function.comp_def, encodeTranscript, List.map_ofFn]
    rfl
  let mid1 : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua (fun i => (b i : ZMod q)) ((kExp : ZMod q) • F.generator d)
  let mid2 : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ub =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua ub ((kExp : ZMod q) • F.generator d)
  have h1 : wordRun.advantage mid1 ≤ (mVal : ℝ≥0) / 2 ^ n := by
    dsimp only [wordRun]
    rw [hw_eq]
    exact F.advantage_bind_iid_sampleExp_le n d mVal fun ua =>
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua (fun i => (b i : ZMod q)) ((kExp : ZMod q) • F.generator d)
  have h2 : mid1.advantage mid2 ≤ (mVal : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_of_support _ _ _ fun ua _ =>
      F.advantage_bind_iid_sampleExp_le n d mVal fun ub =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua ub ((kExp : ZMod q) • F.generator d)
  have h3 : mid2.advantage typedRun ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [ht_eq]
    refine Game.advantage_bind_le_of_support _ _ _ fun ua _ =>
      Game.advantage_bind_le_of_support _ _ _ fun ub _ => ?_
    have hc := Game.advantage_bind_le_of_closeTo (F.closeTo_uniform_sampleExp n d)
      (fun γ => evalF' ua ub (γ • F.generator d))
    rw [PMF.bind_map, Game.advantage_comm] at hc
    exact hc
  calc wordRun.advantage typedRun
      ≤ wordRun.advantage mid1 + (mid1.advantage mid2 + mid2.advantage typedRun) :=
        (Game.advantage_triangle _ mid1 _).trans
          (add_le_add_right (Game.advantage_triangle _ mid2 _) _)
    _ ≤ (mVal : ℝ≥0) / 2 ^ n + ((mVal : ℝ≥0) / 2 ^ n + (1 : ℝ≥0) / 2 ^ n) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = (2 * (mVal : ℝ≥0) + 1) / 2 ^ n := by ring

private noncomputable def bdEmbedMidGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (c kB : ℕ) (A : BDWordDistinguisher F) (n : ℕ) [NeZero (2 * m n)] : Game :=
  (PMF.uniformOfFintype (Fin (2 * m n))).bind fun j =>
    (setup n).bind fun d =>
      let rev := m n ≤ j.val
      let idx := if j.val < m n then j.val else 2 * m n - 1 - j.val
      (tupleLaw d).bind fun t =>
        (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
          (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
            (F.sampleExp n d).eval.bind fun kExp =>
              let tr := bdWordEmbedTranscript F (m n) c kB d (F.encode d t.1)
                (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
              (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

private theorem advantage_bdEmbedWordWithTupleLaw_exact_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (hm3 : ∀ n, 3 ≤ m n) (c kB : ℕ)
    (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (A : BDWordDistinguisher F) (n : ℕ) :
    let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
    (bdEmbedWordWithTupleLaw F setup tupleLaw m c kB A n).advantage
        (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n) ≤
      (4 * (m n : ℝ≥0) + 1) / 2 ^ n := by
  let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
  let : NeZero (2 * m n) := ⟨by have := hm3 n; omega⟩
  let mid := bdEmbedMidGame F setup tupleLaw m c kB A n
  have h1 : (bdEmbedWordWithTupleLaw F setup tupleLaw m c kB A n).advantage mid ≤
      (2 * (m n : ℝ≥0)) / 2 ^ n := by
    have hswap : bdEmbedWordWithTupleLaw F setup tupleLaw m c kB A n =
        (ProbComp.sampleModNat n (2 * m n)).eval.bind fun j =>
          (setup n).bind fun d =>
            let rev := m n ≤ j
            let idx := if j < m n then j else 2 * m n - 1 - j
            (tupleLaw d).bind fun t =>
              (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
                (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
                  (F.sampleExp n d).eval.bind fun kExp =>
                    let tr := bdWordEmbedTranscript F (m n) c kB d (F.encode d t.1)
                      (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
                    (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id) := by
      unfold bdEmbedWordWithTupleLaw
      refine (congrArg (PMF.bind _) (funext fun d => PMF.bind_comm _ _ _)).trans ?_
      rw [PMF.bind_comm]
    rw [hswap]
    simpa [mid, bdEmbedMidGame, Nat.cast_mul, Nat.cast_ofNat] using
      Game.advantage_bind_sampleModNat_fin_le n (2 * m n) fun j =>
        (setup n).bind fun d =>
          let rev := m n ≤ j
          let idx := if j < m n then j else 2 * m n - 1 - j
          (tupleLaw d).bind fun t =>
            (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
              (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
                (F.sampleExp n d).eval.bind fun kExp =>
                  let tr := bdWordEmbedTranscript F (m n) c kB d (F.encode d t.1)
                    (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
                  (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)
  have h2 : mid.advantage (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n) ≤
      (2 * (m n : ℝ≥0) + 1) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun j _ =>
      Game.advantage_bind_le_of_support _ _ _ fun d _ =>
        Game.advantage_bind_le_of_support _ _ _ fun t _ => ?_
    have hidx : (if j.val < m n then j.val else 2 * m n - 1 - j.val) < m n := by
      have := j.isLt; split_ifs <;> omega
    have hres := advantage_bdEmbedInner_close_le F (m n) n c kB (hm3 n) d (hBound d)
      t.1 t.2.1 t.2.2 (if j.val < m n then j.val else 2 * m n - 1 - j.val) hidx
      (decide (m n ≤ j.val)) A
    simpa only [decide_eq_true_eq] using hres
  calc (bdEmbedWordWithTupleLaw F setup tupleLaw m c kB A n).advantage
        (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n)
      ≤ (bdEmbedWordWithTupleLaw F setup tupleLaw m c kB A n).advantage mid +
          mid.advantage (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n) :=
        Game.advantage_triangle _ mid _
    _ ≤ (2 * (m n : ℝ≥0)) / 2 ^ n + (2 * (m n : ℝ≥0) + 1) / 2 ^ n :=
        add_le_add h1 h2
    _ = (4 * (m n : ℝ≥0) + 1) / 2 ^ n := by ring

private noncomputable def bdPerDHybrid (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  if j < m then
    (bdHybridTyped F m d j false).bind fun tr =>
      let w := encodeTranscript F d tr
      (A n d w.1 w.2.1 w.2.2).eval
  else
    (bdHybridTyped F m d (2 * m - j) true).bind fun tr =>
      let w := encodeTranscript F d tr
      (A n d w.1 w.2.1 w.2.2).eval

private noncomputable def bdAvgHybrid (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  (setup n).bind fun d => bdPerDHybrid F m d A n j

private theorem succProbability_bind_sub_eq {α : Type*} (μ : PMF α) (g1 g2 : α → Game) :
    (Game.succProbability (μ.bind g1) : ℝ) - (Game.succProbability (μ.bind g2) : ℝ) =
      ∑' a, (μ a).toReal * ((Game.succProbability (g1 a) : ℝ) -
        (Game.succProbability (g2 a) : ℝ)) := by
  have hs : ∀ g : α → Game, Summable fun a => (μ a).toReal * (Game.succProbability (g a) : ℝ) := by
    intro g
    exact (Probability.PMF.summable_toReal μ).of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Game.succProbability (g a)).coe_nonneg)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (NNReal.coe_le_one.mpr (Game.succProbability_le_one (g a))))
  simp only [Game.coe_succProbability, PMF.bind_apply]
  rw [ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (g1 a) true)),
    ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (g2 a) true))]
  simp_rw [ENNReal.toReal_mul, ← Game.coe_succProbability]
  rw [← (hs g1).tsum_sub (hs g2)]
  refine tsum_congr fun a => by ring

private theorem bdHybridStep_succProbability_sub (F : PrimeOrderGroupFamily)
    (m : ℕ) [NeZero m] (hm3 : 3 ≤ m) (d : F.Desc) (hd : m < F.order d)
    (A : BDWordDistinguisher F) (n j : ℕ) (hj : j < 2 * m) :
    let rev := m ≤ j
    let idx := if j < m then j else 2 * m - 1 - j
    let rGame : Game := (F.ddhRealTupleLaw d).bind fun t =>
      (bdEmbedTyped F m d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
    let xGame : Game := (F.ddhRandomTupleLaw d).bind fun t =>
      (bdEmbedTyped F m d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
    ((bdPerDHybrid F m d A n j).succProbability : ℝ) -
        ((bdPerDHybrid F m d A n (j + 1)).succProbability : ℝ) =
      (rGame.succProbability : ℝ) - (xGame.succProbability : ℝ) := by
  intro rev idx rGame xGame
  have hidx : idx < m := by dsimp [idx]; split_ifs <;> omega
  have hr : rGame =
      ((F.ddhRealTupleLaw d).bind (bdEmbedTyped F m d idx rev)).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id) := by
    simp [rGame, PMF.bind_bind]
  have hx : xGame =
      ((F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d idx rev)).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id) := by
    simp [xGame, PMF.bind_bind]
  rw [hr, hx, ddhRealTupleLaw_bind_bdEmbedTyped F hm3 d idx rev,
    ddhRandomTupleLaw_bind_bdEmbedTyped F hm3 hidx d rev]
  by_cases hjm : j < m
  · have hrev : ¬ rev := by omega
    have hidx' : idx = j := by simp [idx, hjm]
    simp only [hrev, hidx', ↓reduceIte, decide_false, PMF.map_id, bdPerDHybrid, hjm]
    by_cases hj1 : j + 1 < m
    · simp [hj1]
    · have heq : j + 1 = m := by omega
      have h2m : 2 * m - (j + 1) = m := by omega
      simp only [hj1, ↓reduceIte, h2m]
      rw [heq, bdHybridTyped_m_false_eq_true F d hd]
  · have hrev : rev := Nat.le_of_not_lt hjm
    have hidx' : idx = 2 * m - 1 - j := by simp [idx, hjm]
    have hn1 : ¬ j + 1 < m := by omega
    have h2m1 : 2 * m - (j + 1) = 2 * m - 1 - j := by omega
    have h2m0 : 2 * m - j = (2 * m - 1 - j) + 1 := by omega
    simp only [hrev, hidx', ↓reduceIte, decide_true, bdPerDHybrid, hjm, hn1]
    rw [h2m1, h2m0, ← PMF.map_bind, ← PMF.map_bind, succProbability_map_not,
      succProbability_map_not]
    ring

private theorem bdAvgHybrid_advantage_eq (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d)
    (A : BDWordDistinguisher F) (n : ℕ) :
    let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
    let : NeZero (2 * m n) := ⟨by have := hm3 n; omega⟩
    (bdAvgHybrid F setup (m n) A n 0).advantage (bdAvgHybrid F setup (m n) A n (2 * m n)) =
      (2 * m n : ℝ≥0) *
        (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
          (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n) := by
  let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
  let : NeZero (2 * m n) := ⟨by have := hm3 n; omega⟩
  let g1 : ℕ → Game := fun j => (setup n).bind fun d =>
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    (F.ddhRealTupleLaw d).bind fun t =>
      (bdEmbedTyped F (m n) d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
  let g2 : ℕ → Game := fun j => (setup n).bind fun d =>
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    (F.ddhRandomTupleLaw d).bind fun t =>
      (bdEmbedTyped F (m n) d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
  have hred := Game.succProbability_hybrid_reduction (bdAvgHybrid F setup (m n) A n) g1 g2
    (2 * m n) (2 * m n) le_rfl 1 fun j hj => by
      dsimp only [bdAvgHybrid, g1, g2]
      rw [one_mul, succProbability_bind_sub_eq, succProbability_bind_sub_eq]
      refine tsum_congr fun d => ?_
      by_cases hd : d ∈ (setup n).support
      · rw [bdHybridStep_succProbability_sub F (m n) (hm3 n) d (hm_lt n d hd) A n j hj]
      · have h0 : (setup n) d = 0 := by rwa [PMF.mem_support_iff, not_not] at hd
        simp [h0]
  have h1eq : (PMF.uniformOfFintype (Fin (2 * m n))).bind
      (fun i => if i.val < 2 * m n then g1 i.val else PMF.pure false) =
      bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n := by
    congr 1; ext i; simp [i.isLt, g1]
  have h2eq : (PMF.uniformOfFintype (Fin (2 * m n))).bind
      (fun i => if i.val < 2 * m n then g2 i.val else PMF.pure false) =
      bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n := by
    congr 1; ext i; simp [i.isLt, g2]
  rw [h1eq, h2eq, mul_one] at hred
  rw [← NNReal.coe_inj]
  simp only [Game.coe_advantage, NNReal.coe_mul, NNReal.coe_natCast]
  rw [hred, abs_mul, abs_of_nonneg (by positivity)]; push_cast; ring

private theorem advantage_bdEmbedExact_ddh_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (hm3 : ∀ n, 3 ≤ m n) (c kB : ℕ)
    (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (A : BDWordDistinguisher F) (n : ℕ) :
    let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
    let W := bdWordEmbedDDH F m c kB A
    (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
        (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n) ≤
      (F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
          F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
            W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
      (8 * (m n : ℝ≥0) + 2) / 2 ^ n := by
  intro _ W
  have he1 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRealTupleLaw m hm3 c kB
    hBound A n
  have he2 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRandomTupleLaw m hm3 c kB
    hBound A n
  dsimp only at he1 he2
  rw [← bdWordEmbedDDH_ddhRealGame_eq] at he1
  rw [← bdWordEmbedDDH_ddhRandomGame_eq] at he2
  rw [Game.advantage_comm] at he1
  calc (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
        (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n)
      ≤ (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
          (F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
            F.encode d w)) n) +
          ((F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
              F.encode d w)) n).advantage
            (F.ddhRandomGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
              F.encode d w)) n) +
            (F.ddhRandomGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
              F.encode d w)) n).advantage
            (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n)) :=
        (Game.advantage_triangle _ _ _).trans (add_le_add_right (Game.advantage_triangle _ _ _) _)
    _ ≤ _ := by
        refine (add_le_add he1 (add_le_add_right he2 _)).trans_eq ?_
        ring

/-- Concrete word-level reduction of passive Burmester–Desmedt security to single-instance DDH. -/
theorem advantage_bdWordPassive_le_ddh (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (hm3 : ∀ n, 3 ≤ m n) (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d)
    (c kB : ℕ) (hBound : ∀ d (x : F.Carrier d),
      (F.encode d x).length ≤ c * ((F.encDesc d).length + 1) ^ kB)
    (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m c kB A
    (bdWordPassiveRealGame F setup m A n).advantage (bdWordPassiveIdealGame F setup m A n) ≤
      (2 * m n : ℝ≥0) *
          (F.ddhRealGame setup
            (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n).advantage
            (F.ddhRandomGame setup
              (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
        (2 * m n : ℝ≥0) * ((8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
        (2 * (m n : ℝ≥0) + 1) / 2 ^ n := by
  let : NeZero (m n) := ⟨by have := hm3 n; omega⟩
  intro W
  have hreal_bound :
      (bdWordPassiveRealGame F setup m A n).advantage (bdAvgHybrid F setup (m n) A n 0) ≤
        (m n : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    simp only [bdPerDHybrid, Nat.pos_of_ne_zero (NeZero.ne (m n)), ↓reduceIte,
      bdHybridTyped_zero_false]
    exact advantage_bdWordRealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval
  have hideal_bound :
      (bdWordPassiveIdealGame F setup m A n).advantage
          (bdAvgHybrid F setup (m n) A n (2 * m n)) ≤
        ((m n : ℝ≥0) + 1) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    have hnot : ¬ (2 * m n < m n) := by have := hm3 n; omega
    simp only [bdPerDHybrid, hnot, ↓reduceIte, Nat.sub_self, bdHybridTyped_zero_true]
    exact advantage_bdWordIdealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval
  have hddh_tri := advantage_bdEmbedExact_ddh_le F setup m hm3 c kB hBound A n
  dsimp only at hddh_tri
  rw [Game.advantage_comm] at hideal_bound
  calc (bdWordPassiveRealGame F setup m A n).advantage (bdWordPassiveIdealGame F setup m A n)
      ≤ (bdWordPassiveRealGame F setup m A n).advantage (bdAvgHybrid F setup (m n) A n 0) +
          ((bdAvgHybrid F setup (m n) A n 0).advantage (bdAvgHybrid F setup (m n) A n (2 * m n)) +
            (bdAvgHybrid F setup (m n) A n (2 * m n)).advantage
              (bdWordPassiveIdealGame F setup m A n)) :=
        (Game.advantage_triangle _ _ _).trans (add_le_add_right (Game.advantage_triangle _ _ _) _)
    _ ≤ (m n : ℝ≥0) / 2 ^ n +
          ((2 * m n : ℝ≥0) * ((F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u,
              F.encode d v, F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
                W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
              (8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
            ((m n : ℝ≥0) + 1) / 2 ^ n) := by
        refine add_le_add hreal_bound (add_le_add ?_ hideal_bound)
        rw [bdAvgHybrid_advantage_eq F setup m hm3 hm_lt A n]
        exact mul_le_mul_of_nonneg_left hddh_tri (by positivity)
    _ = _ := by ring

/-- Under `F.DDH setup`, Burmester–Desmedt achieves word-level passive key indistinguishability
for any polynomial-time unary party count `m : ℕ → ℕ` with `3 ≤ m n` and `m n < F.order d` on
the setup support. -/
theorem PrimeOrderGroupFamily.DDH.bdWordPassiveSecure {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d) :
    BDWordPassiveSecure F setup m := by
  intro A hA
  obtain ⟨c, kB, hBound⟩ := F.exists_length_encode_le
  have hDDH_w := (F.ddh_iff_encoded setup).mp hDDH (bdWordEmbedDDH F m c kB A)
    (isPPT_bdWordEmbedDDH F hBound hm hA)
  have hm_pb : PolynomiallyBounded m := polynomiallyBounded_of_computableInPolyTime_unary hm
  have hm2_pb : PolynomiallyBounded (fun n => 2 * m n) :=
    PolynomiallyBounded.mul (PolynomiallyBounded.const 2) hm_pb
  have h8_pb : PolynomiallyBounded (fun n => 8 * m n + 2) :=
    PolynomiallyBounded.add (PolynomiallyBounded.mul (PolynomiallyBounded.const 8) hm_pb)
      (PolynomiallyBounded.const 2)
  have h2_pb : PolynomiallyBounded (fun n => 2 * m n + 1) :=
    PolynomiallyBounded.add hm2_pb (PolynomiallyBounded.const 1)
  have herr1 : Negligible fun n => (2 * m n : ℝ≥0) * (((8 * m n + 2 : ℕ) : ℝ≥0) / 2 ^ n) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using
      (h8_pb.negligible_div_two_pow).polynomiallyBounded_mul hm2_pb
  have herr2 : Negligible fun n => ((2 * m n + 1 : ℕ) : ℝ≥0) / 2 ^ n :=
    h2_pb.negligible_div_two_pow
  refine negligible_of_le (((hDDH_w.polynomiallyBounded_mul hm2_pb).add herr1).add herr2)
    fun n => ?_
  calc (bdWordPassiveRealGame F setup m A n).advantage (bdWordPassiveIdealGame F setup m A n)
      ≤ _ := advantage_bdWordPassive_le_ddh F setup m hm3 hm_lt c kB hBound A n
    _ = _ := by
      dsimp only [Pi.add_apply]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

end WordReduction

/-! ### Decodable typed passive security bridge -/

section DecodableBridge

/-- Wrap a typed passive distinguisher into a word-level distinguisher by validating canonical
encodings with `F.isElem` and decoding with `F.decode`. -/
@[expose] noncomputable def bdPassiveToWordDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (A : BDPassiveDistinguisher F.toPrimeOrderGroupFamily) :
    BDWordDistinguisher F.toPrimeOrderGroupFamily :=
  fun n d zs xs kW =>
    if zs.all (fun w => F.isElem (d, w)) && xs.all (fun w => F.isElem (d, w)) &&
        F.isElem (d, kW) then
      A n d (zs.map fun w => (F.decode d w).getD 0) (xs.map fun w => (F.decode d w).getD 0)
        ((F.decode d kW).getD 0)
    else
      return false

private theorem encList_map_congr {α β : Type} (e : β ↪ List Bool) (f : α → β)
    (g : α ↪ List Bool) {l : List α} (h : ∀ a ∈ l, e (f a) = g a) :
    encList e (l.map f) = encList g l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, encList_cons, List.mem_cons] at h ⊢
    rw [h a (Or.inl rfl), ih fun b hb => h b (Or.inr hb)]

private def bdWordValidCond (F : DecodablePrimeOrderGroupFamily)
    (x : BDWordInput F.toPrimeOrderGroupFamily) : Bool :=
  x.round1Words.all (fun w => F.isElem (x.groupParameters, w)) &&
    x.round2Words.all (fun w => F.isElem (x.groupParameters, w)) &&
    F.isElem (x.groupParameters, x.candidateKeyWord)

private def bdToPassiveInput (F : DecodablePrimeOrderGroupFamily)
    (x : BDWordInput F.toPrimeOrderGroupFamily) : BDPassiveInput F.toPrimeOrderGroupFamily :=
  if bdWordValidCond F x then
    ⟨x.secParam, x.groupParameters,
      x.round1Words.map fun w => (F.decode x.groupParameters w).getD 0,
      x.round2Words.map fun w => (F.decode x.groupParameters w).getD 0,
      (F.decode x.groupParameters x.candidateKeyWord).getD 0⟩
  else ⟨x.secParam, x.groupParameters, [], [], 0⟩

private theorem computableInPolyTime_bdWordValidCond (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (bdWordValidCond F)
      (encBDWordInput F.toPrimeOrderGroupFamily) encBool := by
  let F0 := F.toPrimeOrderGroupFamily
  let E := encBDWordInput F0
  have hd : ComputableInPolyTime (fun x : BDWordInput F0 => x.groupParameters) E F0.encDesc := by
    fun_prop
  have hz : ComputableInPolyTime (fun x : BDWordInput F0 => x.round1Words) E
      (encList encBits) := by fun_prop
  have hx : ComputableInPolyTime (fun x : BDWordInput F0 => x.round2Words) E
      (encList encBits) := by fun_prop
  have hk : ComputableInPolyTime (fun x : BDWordInput F0 => x.candidateKeyWord) E encBits := by
    fun_prop
  have ha1 := ComputableInPolyTime.allWith F.computableInPolyTime_isElem hd hz
  have ha2 := ComputableInPolyTime.allWith F.computableInPolyTime_isElem hd hx
  have ha3 := F.computableInPolyTime_isElem_app hd hk
  exact (ha1.bool_and' ha2).bool_and' ha3

private theorem computableInPolyTime_bdToPassiveInput (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (bdToPassiveInput F) (encBDWordInput F.toPrimeOrderGroupFamily)
      (encBDPassiveInput F.toPrimeOrderGroupFamily) := by
  let F0 := F.toPrimeOrderGroupFamily
  let E := encBDWordInput F0
  have hcond := computableInPolyTime_bdWordValidCond F
  have h0 := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
    (by fun_prop :
      ComputableInPolyTime (fun x : BDWordInput F0 => x.groupParameters) E F0.encDesc)
  have hfallback : ComputableInPolyTime (fun x : BDWordInput F0 =>
      if bdWordValidCond F x then x
      else ⟨x.secParam, x.groupParameters, [], [], F0.encode x.groupParameters 0⟩) E E :=
    ComputableInPolyTime.ite hcond (by fun_prop)
      (encBDWordInput_mk_polyTime F0 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) h0)
  refine hfallback.of_enc_eq fun x => ?_
  by_cases hc : bdWordValidCond F x = true
  · simp only [bdToPassiveInput, hc, ↓reduceIte, encBDPassiveInput_apply, encBDWordInput_apply, E]
    simp only [bdWordValidCond, Bool.and_eq_true, List.all_eq_true] at hc
    rw [encList_map_congr _ _ encBits fun w hw => by simp [F.encode_decode_getD, hc.1.1 w hw],
      encList_map_congr _ _ encBits fun w hw => by simp [F.encode_decode_getD, hc.1.2 w hw]]
    simp [F0, F.encode_decode_getD, hc.2, encBits]
  · simp only [bdToPassiveInput, hc, Bool.false_eq_true, ↓reduceIte, encBDPassiveInput_apply,
      encBDWordInput_apply, E, encList_nil]
    rfl

private theorem isPPT_bdPassiveToWordDistinguisher (F : DecodablePrimeOrderGroupFamily)
    {A : BDPassiveDistinguisher F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    (bdPassiveToWordDistinguisher F A).IsPPT := by
  refine BDWordDistinguisher.IsPPT.of_isPPTOn ?_
  refine (IsPPTOn.ite (condition := fun x => bdWordValidCond F x = true)
    ((computableInPolyTime_bdWordValidCond F).of_enc_eq fun _ => by simp)
    (BDPassiveDistinguisher.IsPPT.preprocess hA (computableInPolyTime_bdToPassiveInput F))
    (ComputableInPolyTime.const false).isPPTOn).congr fun x => ?_
  by_cases hc : bdWordValidCond F x = true
  · have htp : bdToPassiveInput F x = ⟨x.secParam, x.groupParameters,
        x.round1Words.map fun w => (F.decode x.groupParameters w).getD 0,
        x.round2Words.map fun w => (F.decode x.groupParameters w).getD 0,
        (F.decode x.groupParameters x.candidateKeyWord).getD 0⟩ := by
      dsimp only [bdToPassiveInput]
      simp only [hc, ↓reduceIte]
    rw [htp]
    simp only [hc, ↓reduceIte]
    dsimp only [bdPassiveToWordDistinguisher]
    change _ = ProbComp.eval (if bdWordValidCond F x = true then _ else _)
    simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    dsimp only [bdPassiveToWordDistinguisher]
    change _ = ProbComp.eval (if bdWordValidCond F x = true then _ else _)
    simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Under `F.toPrimeOrderGroupFamily.DDH setup`, Burmester–Desmedt achieves decoded typed passive
key indistinguishability for any polynomial-time unary party count `m : ℕ → ℕ` with `3 ≤ m n` and
`m n < F.order d` on the setup support. -/
theorem PrimeOrderGroupFamily.DDH.bdTypedPassiveSecure {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d) :
    @BDPassiveSecure F.toPrimeOrderGroupFamily setup m (fun n => ⟨by have := hm3 n; omega⟩) := by
  let : ∀ n, NeZero (m n) := fun n => ⟨by have := hm3 n; omega⟩
  intro A hA
  let W := bdPassiveToWordDistinguisher F A
  have hword := PrimeOrderGroupFamily.DDH.bdWordPassiveSecure hDDH hm hm3 hm_lt W
    (isPPT_bdPassiveToWordDistinguisher F hA)
  have hm_pb := polynomiallyBounded_of_computableInPolyTime_unary hm
  have h1_pb : PolynomiallyBounded (fun n => m n + 1) :=
    PolynomiallyBounded.add hm_pb (PolynomiallyBounded.const 1)
  have herr : Negligible fun n => ((m n : ℝ≥0) / 2 ^ n) + (((m n + 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
    (hm_pb.negligible_div_two_pow).add h1_pb.negligible_div_two_pow
  refine negligible_of_le (hword.add herr) fun n => ?_
  have hmatch : ∀ d (t : List (F.Carrier d) × List (F.Carrier d) × F.Carrier d),
      (W n d (encodeTranscript F.toPrimeOrderGroupFamily d t).1
        (encodeTranscript F.toPrimeOrderGroupFamily d t).2.1
        (encodeTranscript F.toPrimeOrderGroupFamily d t).2.2).eval =
        (A n d t.1 t.2.1 t.2.2).eval := by
    intro d ⟨zs, xs, k⟩
    simp [W, bdPassiveToWordDistinguisher, encodeTranscript, List.all_eq_true, F.isElem_encode,
      List.map_map, Function.comp_def, F.decode_encode]
  have hreal : (bdWordPassiveRealGame F.toPrimeOrderGroupFamily setup m W n).advantage
      (bdTypedPassiveRealGame F.toPrimeOrderGroupFamily setup m A n) ≤
      (m n : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    simpa only [bdTypedPassiveRealGame, hmatch] using
      advantage_bdWordRealRun_typed_le F.toPrimeOrderGroupFamily (m n) n d fun tw =>
        (W n d tw.1 tw.2.1 tw.2.2).eval
  have hideal : (bdWordPassiveIdealGame F.toPrimeOrderGroupFamily setup m W n).advantage
      (bdTypedPassiveIdealGame F.toPrimeOrderGroupFamily setup m A n) ≤
      ((m n : ℝ≥0) + 1) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    simpa only [bdTypedPassiveIdealGame, hmatch] using
      advantage_bdWordIdealRun_typed_le F.toPrimeOrderGroupFamily (m n) n d fun tw =>
        (W n d tw.1 tw.2.1 tw.2.2).eval
  rw [Game.advantage_comm] at hreal
  calc (bdTypedPassiveRealGame F.toPrimeOrderGroupFamily setup m A n).advantage
        (bdTypedPassiveIdealGame F.toPrimeOrderGroupFamily setup m A n)
      ≤ _ := (Game.advantage_triangle _ (bdWordPassiveRealGame _ setup m W n) _).trans
          (add_le_add_right (Game.advantage_triangle _ (bdWordPassiveIdealGame _ setup m W n) _) _)
    _ ≤ (m n : ℝ≥0) / 2 ^ n +
          ((bdWordPassiveRealGame F.toPrimeOrderGroupFamily setup m W n).advantage
            (bdWordPassiveIdealGame F.toPrimeOrderGroupFamily setup m W n) +
            ((m n : ℝ≥0) + 1) / 2 ^ n) :=
        add_le_add hreal (add_le_add_right hideal _)
    _ = _ := by
      dsimp only [Pi.add_apply]
      simp only [Nat.cast_add, Nat.cast_one]
      ring

end DecodableBridge

end Cslib.Crypto.Protocols.BurmesterDesmedt
