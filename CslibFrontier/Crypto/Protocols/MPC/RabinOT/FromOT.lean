/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Rabin Oblivious Transfer from 1-out-of-2 Oblivious Transfer

**Standalone concrete reductions** (relates to #1212; motivated by [Crepeau1988] and [Rabin1981],
not claiming a primary-source-checked theorem locator from either paper): two zero-error,
message-free semi-honest reductions realizing `rabinOTFunctionality` in the sequential
1-out-of-2 OT hybrid model (`otWorld M`), with exact (perfect) semi-honest privacy against all
four static coalitions `I : Finset (Fin 2)` and unrestricted `ProbComp` simulators (no `IsPPTOn`
witness):

1. **One call with optional bits** (`otToRabinProtocol`): the sender draws a fair coin `s` and
   submits `(some b, none)` if `s = false` and `(none, some b)` if `s = true` to one
   `otSpec (Option Bool)`; the receiver draws a fair coin `c` as its choice bit and outputs its
   answer, which is `some b` iff `c = s`.
2. **Two calls with bits** (`otBoolToRabinProtocol`): both calls use the receiver's choice bit
   `c`; the first transfers the indicator pair `(!s, s)` (`ok = (c == s)`), and the second
   transfers `b` on side `s` and `false` on side `!s`. The receiver outputs `some val` if `ok`
   and `none` otherwise.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.RabinOTCoins`: shared coin type (one fair bit per party).
* `Cslib.Crypto.Protocols.MPC.otToRabinProtocol`, `Cslib.Crypto.Protocols.MPC.otToRabinSim`:
  one-call reduction over `Option Bool` and its simulator.
* `Cslib.Crypto.Protocols.MPC.otBoolToRabinProtocol`,
  `Cslib.Crypto.Protocols.MPC.otBoolToRabinSim`: two-call reduction over `Bool` and its simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otToRabin`,
  `Cslib.Crypto.Protocols.MPC.map_snd_evalWith_otToRabin`: one-call reduction.
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_otBoolToRabin`,
  `Cslib.Crypto.Protocols.MPC.map_snd_evalWith_otBoolToRabin`: two-call reduction.

## References

* [C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988].
* [M. O. Rabin, *How to Exchange Secrets with Oblivious Transfer*][Rabin1981].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability

/-! ### Coins, views and the generic simulator -/

/-- Private randomness of the reductions: the sender (party `0`) and the receiver (party `1`)
each draw one fair bit. -/
abbrev RabinOTCoins : Fin 2 → Type :=
  Fin.cases (motive := fun _ => Type) Bool (fun _ => Bool)

/-- Package the sender's bit `s` and the receiver's bit `c` into a coin tuple. -/
private def rabinOTCoins (p : Bool × Bool) (i : Fin 2) : RabinOTCoins i :=
  Fin.cases (motive := fun i => RabinOTCoins i) p.1 (fun _ => p.2) i

/-- Independent local coin samplers: each party draws a fair bit. -/
private noncomputable def rabinOTSampleCoins (i : Fin 2) : ProbComp (RabinOTCoins i) :=
  Fin.cases (motive := fun i => ProbComp (RabinOTCoins i)) (ProbComp.uniform Bool)
    (fun _ => ProbComp.uniform Bool) i

/-- The views of a reduction of Rabin-OT to `k` sequential calls to `otSpec M`, on sender bit
`b`, sender coin `s`, receiver coin `c` and receiver OT answers `r`. -/
private def rabinOTViews (k : ℕ) (M : Type) (b s c : Bool) (r : Fin k → M) (i : Fin 2) :
    PartyView (rabinOTSpec.Query ()) RabinOTCoins (seqBatchOTSchedule k M) i :=
  Fin.cases
    (motive := fun i => PartyView (rabinOTSpec.Query ()) RabinOTCoins (seqBatchOTSchedule k M) i)
    ⟨b, s, seqOTReceived k 0 (fun _ => ())⟩
    (fun | ⟨0, _⟩ => ⟨(), c, seqOTReceived k 1 r⟩) i

private theorem restrict_rabinOTViews_congr {k : ℕ} {M : Type} (I : Finset (Fin 2))
    {b s c b' s' c' : Bool} {r r' : Fin k → M}
    (h0 : (0 : Fin 2) ∈ I → b = b' ∧ s = s') (h1 : (1 : Fin 2) ∈ I → c = c' ∧ r = r') :
    I.restrict (rabinOTViews k M b s c r) = I.restrict (rabinOTViews k M b' s' c' r') := by
  funext ⟨i, hi⟩
  fin_cases i
  · obtain ⟨rfl, rfl⟩ := h0 hi
    rfl
  · obtain ⟨rfl, rfl⟩ := h1 hi
    rfl

/-- Generic all-coalition simulator for the reductions of Rabin-OT to `k` calls of
`otSpec M`, where `enc y` gives the receiver's OT answers from its Rabin output `y`. It draws a
fair bit `v` as the sender's coin, and as the receiver's coin `v` if `y` is not an erasure and
`!v` otherwise. -/
private noncomputable def rabinOTSim (k : ℕ) (M : Type) (enc : Option Bool → Fin k → M)
    (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule k M) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  fun xI yI => do
    let v ← ProbComp.uniform Bool
    let b : Bool := if h : (0 : Fin 2) ∈ I then xI ⟨0, h⟩ else false
    let y : Option Bool := if h : (1 : Fin 2) ∈ I then yI ⟨1, h⟩ else none
    return I.restrict (rabinOTViews k M b v (if y.isSome then v else !v) (enc y))

private def rabinOTCoinEquiv : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.2, if p.1 then p.2 else !p.2)
  invFun q := (q.2 == q.1, q.1)
  left_inv := fun ⟨u, v⟩ => by cases u <;> cases v <;> rfl
  right_inv := fun ⟨s, c⟩ => by cases s <;> cases c <;> rfl

private theorem eval_pi_rabinOTSampleCoins :
    ProbComp.eval (OracleComp.pi rabinOTSampleCoins) =
      (PMF.uniformOfFintype (Bool × Bool)).map rabinOTCoins := by
  rw [OracleComp.pi_succ, ProbComp.eval_bind,
    ← PMF.uniformOfFintype_bind_map (f := fun s c => rabinOTCoins (s, c))]
  refine congr (congrArg PMF.bind (ProbComp.eval_uniform Bool)) (funext fun s => ?_)
  have h1 : ProbComp.eval (OracleComp.pi fun i : Fin 1 => rabinOTSampleCoins i.succ) =
      (PMF.uniformOfFintype Bool).map
        (fun c : Bool => Fin.cons (α := fun j : Fin 1 => RabinOTCoins j.succ) c fun i =>
          i.elim0) := by
    rw [OracleComp.pi_succ, ProbComp.eval_bind, OracleComp.pi_zero, PMF.map]
    refine congr (congrArg PMF.bind (ProbComp.eval_uniform Bool)) (funext fun c => ?_)
    simp only [pmf_norm, Function.comp_def]
  rw [ProbComp.eval_map, h1, PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext fun c =>
    funext (β := RabinOTCoins) fun i => by fin_cases i <;> rfl)

private theorem perfectSemiHonestPrivate_rabinOT_of_evalWith {k : ℕ} {M : Type}
    (proto : Protocol 2 (otSpec M) (seqBatchOTSchedule k M) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()))
    (enc : Option Bool → Fin k → M)
    (h : ∀ x, proto.evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews k M (x 0) p.1 p.2 (enc (rabinOTAnswer x (p.2 == p.1) 1)),
          rabinOTAnswer x (p.2 == p.1))) :
    PerfectSemiHonestPrivate proto (otWorld M) rabinOTFunctionality (rabinOTSim k M enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, h, PMF.map_comp]
  change (ProbComp.eval (rabinOTWorld () x)).bind _ = _
  rw [eval_rabinOTWorld, PMF.bind_map]
  simp only [rabinOTSim, pmf_norm, ProbComp.eval_uniform]
  rw [PMF.map]
  relabel_uniform rabinOTCoinEquiv with p
  obtain ⟨u, v⟩ := p
  simp only [Prod.map, id, rabinOTCoinEquiv]
  congr 1
  refine Prod.ext ?_ ?_
  · apply restrict_rabinOTViews_congr
    · intro h0
      simp only [h0, ↓reduceDIte]
      exact ⟨rfl, rfl⟩
    · intro h1
      simp only [h1, ↓reduceDIte]
      cases u <;> cases v <;> exact ⟨rfl, rfl⟩
  · cases u <;> cases v <;> rfl

private theorem map_snd_evalWith_rabinOT_of_evalWith {k : ℕ} {M : Type}
    (proto : Protocol 2 (otSpec M) (seqBatchOTSchedule k M) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()))
    (enc : Option Bool → Fin k → M)
    (h : ∀ x, proto.evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews k M (x 0) p.1 p.2 (enc (rabinOTAnswer x (p.2 == p.1) 1)),
          rabinOTAnswer x (p.2 == p.1)))
    (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    (proto.evalWith (otWorld M) x).map Prod.snd = ProbComp.eval (rabinOTFunctionality x) := by
  have hpriv := congrArg (PMF.map Prod.snd)
    (perfectSemiHonestPrivate_rabinOT_of_evalWith proto enc h ∅ x)
  rw [eval_idealJoint, Protocol.realJoint, PMF.map_bind, PMF.map_comp] at hpriv
  simp only [pmf_norm, Function.comp_def, Prod.map_snd, id_eq] at hpriv
  exact hpriv.symm.trans ((congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _))

/-! ### Rabin-OT from one 1-out-of-2 OT of optional bits -/

/-- One-call reduction of Rabin-OT to `otSpec (Option Bool)`: the sender draws `s`, submitting
`(some b, none)` if `s = false` and `(none, some b)` if `s = true`; the receiver draws `c` as its
choice bit and outputs the received value (`some b` iff `c = s`). -/
noncomputable def otToRabinProtocol :
    Protocol 2 (otSpec (Option Bool)) (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()) where
  sampleCoins := rabinOTSampleCoins
  steps := seqOTSteps 1
    (fun _ s => Fin.cases
      (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s → OTIn (Option Bool) s)
      (fun st => (fun (b s : Bool) => if s then (none, some b) else (some b, none)) st.1 st.2)
      (fun _ st => st.2) s)
    (fun s => Fin.cases
      (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s →
        (Fin 1 → OTOut (Option Bool) s) → rabinOTSpec.Answer () s)
      (fun _ _ => ()) (fun _ _ ans => ans 0) s)

/-- Exact execution of `otToRabinProtocol`: the coins `(s, c)` are uniform, the views are
`rabinOTViews`, and the outputs are `rabinOTAnswer x (c == s)`. -/
private theorem evalWith_otToRabinProtocol (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    otToRabinProtocol.evalWith (otWorld (Option Bool)) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews 1 (Option Bool) (x 0) p.1 p.2 (fun _ => rabinOTAnswer x (p.2 == p.1) 1),
          rabinOTAnswer x (p.2 == p.1)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi rabinOTSampleCoins)).bind _ = _
  rw [eval_pi_rabinOTSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext ⟨s, c⟩
  dsimp only [Function.comp_def, otToRabinProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl

/-- All-coalition simulator for `otToRabinProtocol`. -/
noncomputable def otToRabinSim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 (Option Bool)) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  rabinOTSim 1 (Option Bool) (fun y _ => y) I

/-- Perfect semi-honest privacy of `otToRabinProtocol` against every static coalition
`I : Finset (Fin 2)` (use `.semiHonestAdvantage_eq_zero` for distinguishing advantage). -/
theorem perfectSemiHonestPrivate_otToRabin :
    PerfectSemiHonestPrivate otToRabinProtocol (otWorld (Option Bool)) rabinOTFunctionality
      otToRabinSim :=
  perfectSemiHonestPrivate_rabinOT_of_evalWith otToRabinProtocol (fun y _ => y)
    evalWith_otToRabinProtocol

/-- Exact correctness of `otToRabinProtocol`: its joint output law is the ideal Rabin-OT law. -/
theorem map_snd_evalWith_otToRabin (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    (otToRabinProtocol.evalWith (otWorld (Option Bool)) x).map Prod.snd =
      ProbComp.eval (rabinOTFunctionality x) :=
  map_snd_evalWith_rabinOT_of_evalWith otToRabinProtocol (fun y _ => y)
    evalWith_otToRabinProtocol x

/-! ### Rabin-OT from two 1-out-of-2 OTs of bits -/

/-- Two-call reduction of Rabin-OT to `otSpec Bool`, both with receiver choice bit `c`: the first
call transfers `(!s, s)` (indicating `c = s`), and the second transfers `b` on side `s` and `false`
on side `!s`. -/
noncomputable def otBoolToRabinProtocol :
    Protocol 2 (otSpec Bool) (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ())
      RabinOTCoins (rabinOTSpec.Answer ()) where
  sampleCoins := rabinOTSampleCoins
  steps := seqOTSteps 2
    (fun j s => Fin.cases
      (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s → OTIn Bool s)
      (fun st => (fun (b r : Bool) => Fin.cases (motive := fun _ => Bool × Bool) (!r, r)
        (fun _ => (if !r then b else false, if r then b else false)) j) st.1 st.2)
      (fun _ st => st.2) s)
    (fun s => Fin.cases
      (motive := fun s => rabinOTSpec.Query () s × RabinOTCoins s →
        (Fin 2 → OTOut Bool s) → rabinOTSpec.Answer () s)
      (fun _ _ => ())
      (fun _ _ ans => (fun (ok val : Bool) => if ok then some val else none) (ans 0) (ans 1)) s)

/-- Exact execution of `otBoolToRabinProtocol`. -/
private theorem evalWith_otBoolToRabinProtocol (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    otBoolToRabinProtocol.evalWith (otWorld Bool) x =
      (PMF.uniformOfFintype (Bool × Bool)).map fun p =>
        (rabinOTViews 2 Bool (x 0) p.1 p.2
            ![(rabinOTAnswer x (p.2 == p.1) 1).isSome,
              (rabinOTAnswer x (p.2 == p.1) 1).getD false],
          rabinOTAnswer x (p.2 == p.1)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi rabinOTSampleCoins)).bind _ = _
  rw [eval_pi_rabinOTSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext ⟨s, c⟩
  dsimp only [Function.comp_def, otBoolToRabinProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · rfl
    · simp only [rabinOTViews]
      congr 2
      funext j
      fin_cases j <;> cases s <;> cases c <;> rfl
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · cases s <;> cases c <;> rfl

/-- All-coalition simulator for `otBoolToRabinProtocol`. -/
noncomputable def otBoolToRabinSim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 2 Bool) (rabinOTSpec.Query ()) RabinOTCoins
      (rabinOTSpec.Answer ()) I :=
  rabinOTSim 2 Bool (fun y => ![y.isSome, y.getD false]) I

/-- Perfect semi-honest privacy of `otBoolToRabinProtocol` against every static coalition
`I : Finset (Fin 2)` (use `.semiHonestAdvantage_eq_zero` for distinguishing advantage). -/
theorem perfectSemiHonestPrivate_otBoolToRabin :
    PerfectSemiHonestPrivate otBoolToRabinProtocol (otWorld Bool) rabinOTFunctionality
      otBoolToRabinSim :=
  perfectSemiHonestPrivate_rabinOT_of_evalWith otBoolToRabinProtocol
    (fun y => ![y.isSome, y.getD false]) evalWith_otBoolToRabinProtocol

/-- Exact correctness of `otBoolToRabinProtocol`: its joint output law is the ideal Rabin-OT
law. -/
theorem map_snd_evalWith_otBoolToRabin (x : (i : Fin 2) → rabinOTSpec.Query () i) :
    (otBoolToRabinProtocol.evalWith (otWorld Bool) x).map Prod.snd =
      ProbComp.eval (rabinOTFunctionality x) :=
  map_snd_evalWith_rabinOT_of_evalWith otBoolToRabinProtocol
    (fun y => ![y.isSome, y.getD false]) evalWith_otBoolToRabinProtocol x

end Cslib.Crypto.Protocols.MPC
