/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.RoundProtocol
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymmetric bit budgets and alternating `[a, b]`-bit communication protocols

This module defines per-player bit budgets (`Protocol.aliceBits`, `Protocol.bobBits`) on canonical
`Cslib.Communication.Protocol`, alternating `t`-round `[a, b]`-bit asymmetric communication
protocols (`AsymProto X Y Z a b t turn`), and public-coin asymmetric protocols (`PublicCoinAsym`),
together with compilation to `Protocol` and `RoundProtocol`, player-swapping symmetries, and Yao's
averaging principle (`PublicCoinAsym.Solves.exists_distError_le`)
[Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998].

## Main definitions

* `Cslib.Communication.Protocol.aliceBits`, `Cslib.Communication.Protocol.bobBits`:
  per-player worst-case bit budgets on deterministic bit-level protocols.
* `Cslib.Communication.AsymProto`, `Cslib.Communication.PublicCoinAsym`: alternating `t`-round
  `[a, b]`-bit asymmetric communication protocols (deterministic and public-coin).
* `Cslib.Communication.AsymProto.toProtocol`, `Cslib.Communication.AsymProto.toRoundProtocol`:
  compilation into canonical bit-level `Protocol` and `RoundProtocol`.
* `Cslib.Communication.AsymProto.distError`, `Cslib.Communication.PublicCoinAsym.errorProb`,
  `Cslib.Communication.PublicCoinAsym.Solves`: distributional and worst-case error predicates.

## Main results

* `Cslib.Communication.Protocol.depth_le_aliceBits_add_bobBits`,
  `Cslib.Communication.Protocol.aliceBits_aliceSend_le`,
  `Cslib.Communication.Protocol.bobBits_bobSend_le`: bit-budget bounds on `Protocol`.
* `Cslib.Communication.AsymProto.aliceBits_toProtocol_le`,
  `Cslib.Communication.AsymProto.bobBits_toProtocol_le`: alternating bit budgets under compilation.
* `Cslib.Communication.PublicCoinAsym.Solves.exists_distError_le`: Yao's averaging principle for
  `PublicCoinAsym`.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators Cslib.Probability.PMF

/-! ### Asymmetric bit budgets on `Protocol` -/

namespace Protocol

variable {X Y X' Y' Z : Type*}

/-- Worst-case number of bits sent by Alice in the deterministic protocol `p`. -/
@[expose]
def aliceBits : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.aliceBits p₁.aliceBits + 1
  | .bob _ p₀ p₁ => max p₀.aliceBits p₁.aliceBits

/-- Worst-case number of bits sent by Bob in the deterministic protocol `p`. -/
@[expose]
def bobBits : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.bobBits p₁.bobBits
  | .bob _ p₀ p₁ => max p₀.bobBits p₁.bobBits + 1

@[simp] theorem aliceBits_output (z : Z) : (output z : Protocol X Y Z).aliceBits = 0 := rfl
@[simp] theorem bobBits_output (z : Z) : (output z : Protocol X Y Z).bobBits = 0 := rfl

@[simp] theorem aliceBits_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (alice send p₀ p₁).aliceBits = max p₀.aliceBits p₁.aliceBits + 1 := rfl

@[simp] theorem aliceBits_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (bob send p₀ p₁).aliceBits = max p₀.aliceBits p₁.aliceBits := rfl

@[simp] theorem bobBits_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (alice send p₀ p₁).bobBits = max p₀.bobBits p₁.bobBits := rfl

@[simp] theorem bobBits_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (bob send p₀ p₁).bobBits = max p₀.bobBits p₁.bobBits + 1 := rfl

theorem depth_le_aliceBits_add_bobBits (p : Protocol X Y Z) :
    p.depth ≤ p.aliceBits + p.bobBits := by
  induction p with
  | output _ => simp
  | alice _ p₀ p₁ ih₀ ih₁ =>
      simp only [depth_alice, aliceBits_alice, bobBits_alice]
      omega
  | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [depth_bob, aliceBits_bob, bobBits_bob]
      omega

theorem aliceBits_le_depth (p : Protocol X Y Z) : p.aliceBits ≤ p.depth := by
  induction p with
  | output _ => simp
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
      simp only [aliceBits, depth]
      omega

theorem bobBits_le_depth (p : Protocol X Y Z) : p.bobBits ≤ p.depth := by
  induction p with
  | output _ => simp
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
      simp only [bobBits, depth]
      omega

@[simp] theorem aliceBits_swap (p : Protocol X Y Z) : p.swap.aliceBits = p.bobBits := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [swap, ih₀, ih₁]

@[simp] theorem bobBits_swap (p : Protocol X Y Z) : p.swap.bobBits = p.aliceBits := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [swap, ih₀, ih₁]

private theorem swap_invol (p : Protocol X Y Z) : p.swap.swap = p := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [swap, ih₀, ih₁]

@[simp] theorem aliceBits_comap (f : X' → X) (g : Y' → Y) (p : Protocol X Y Z) :
    (p.comap f g).aliceBits = p.aliceBits := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [comap, ih₀, ih₁]

@[simp] theorem bobBits_comap (f : X' → X) (g : Y' → Y) (p : Protocol X Y Z) :
    (p.comap f g).bobBits = p.bobBits := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [comap, ih₀, ih₁]

private theorem measure_aliceSend_le {m : Protocol X Y Z → ℕ} {step : ℕ}
    (hstep : ∀ s p₀ p₁, m (alice s p₀ p₁) ≤ max (m p₀) (m p₁) + step) :
    ∀ {n d : ℕ} {msg : X → BitString n} {cont : BitString n → Protocol X Y Z},
      (∀ w, m (cont w) ≤ d) → m (aliceSend n msg cont) ≤ n * step + d
  | 0, _, _, _, h => by simpa [aliceSend] using h _
  | n + 1, _, msg, cont, h => by
      have h₀ := measure_aliceSend_le hstep (n := n) (msg := fun x => Fin.tail (msg x))
        (cont := fun w => cont (Fin.cons false w)) fun w => h _
      have h₁ := measure_aliceSend_le hstep (n := n) (msg := fun x => Fin.tail (msg x))
        (cont := fun w => cont (Fin.cons true w)) fun w => h _
      have hroot := hstep (fun x => msg x 0)
        (aliceSend n (fun x => Fin.tail (msg x)) fun w => cont (Fin.cons false w))
        (aliceSend n (fun x => Fin.tail (msg x)) fun w => cont (Fin.cons true w))
      calc m (aliceSend (n + 1) msg cont)
          ≤ max (m (aliceSend n (fun x => Fin.tail (msg x)) fun w => cont (Fin.cons false w)))
              (m (aliceSend n (fun x => Fin.tail (msg x)) fun w => cont (Fin.cons true w))) +
              step := hroot
        _ ≤ (n * step + _) + step := Nat.add_le_add_right (max_le h₀ h₁) step
        _ = (n + 1) * step + _ := by ring

theorem aliceBits_aliceSend_le {n d : ℕ} {msg : X → BitString n}
    {cont : BitString n → Protocol X Y Z} (h : ∀ m, (cont m).aliceBits ≤ d) :
    (aliceSend n msg cont).aliceBits ≤ n + d := by
  simpa only [Nat.mul_one] using
    measure_aliceSend_le (m := aliceBits) (step := 1) (fun _ _ _ => le_rfl) h

theorem bobBits_aliceSend_le {n d : ℕ} {msg : X → BitString n}
    {cont : BitString n → Protocol X Y Z} (h : ∀ m, (cont m).bobBits ≤ d) :
    (aliceSend n msg cont).bobBits ≤ d := by
  simpa only [Nat.mul_zero, Nat.zero_add] using
    measure_aliceSend_le (m := bobBits) (step := 0) (fun _ _ _ => le_rfl) h

theorem aliceBits_bobSend_le {n d : ℕ} {msg : Y → BitString n}
    {cont : BitString n → Protocol X Y Z} (h : ∀ m, (cont m).aliceBits ≤ d) :
    (bobSend n msg cont).aliceBits ≤ d := by
  simpa [bobSend] using bobBits_aliceSend_le (msg := msg) fun m => by simpa using h m

theorem bobBits_bobSend_le {n d : ℕ} {msg : Y → BitString n}
    {cont : BitString n → Protocol X Y Z} (h : ∀ m, (cont m).bobBits ≤ d) :
    (bobSend n msg cont).bobBits ≤ n + d := by
  simpa [bobSend] using aliceBits_aliceSend_le (msg := msg) fun m => by simpa using h m

end Protocol

/-! ### Alternating `t`-round `[a, b]`-bit asymmetric protocols -/

/-- An alternating `t`-round `[a, b]`-bit asymmetric communication protocol between Alice (`X`)
and Bob (`Y`): when `turn = true`, Alice sends an `a`-bit message (`BitString a`) and passes the
turn to Bob; when `turn = false`, Bob sends a `b`-bit message (`BitString b`) and passes the turn
to Alice [Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998]. -/
inductive AsymProto (X Y Z : Type*) (a b : ℕ) : ℕ → Bool → Type _
  /-- Terminate early or at round `0` with output `z`. -/
  | output {t : ℕ} {turn : Bool} (z : Z) : AsymProto X Y Z a b t turn
  /-- Alice sends an `a`-bit message and hands the turn to Bob. -/
  | alice {t : ℕ} (send : X → BitString a) (next : BitString a → AsymProto X Y Z a b t false) :
      AsymProto X Y Z a b (t + 1) true
  /-- Bob sends a `b`-bit message and hands the turn to Alice. -/
  | bob {t : ℕ} (send : Y → BitString b) (next : BitString b → AsymProto X Y Z a b t true) :
      AsymProto X Y Z a b (t + 1) false

namespace AsymProto

variable {X Y X' Y' Z : Type*} {a b t : ℕ} {turn : Bool}

/-- Output produced by running `P` on Alice's input `x` and Bob's input `y`. -/
@[expose]
def run : {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn → X → Y → Z
  | _, _, .output z, _, _ => z
  | _, _, .alice send next, x, y => (next (send x)).run x y
  | _, _, .bob send next, x, y => (next (send y)).run x y

@[simp] theorem run_output (z : Z) (x : X) (y : Y) :
    (output z : AsymProto X Y Z a b t turn).run x y = z := rfl

@[simp] theorem run_alice (send : X → BitString a)
    (next : BitString a → AsymProto X Y Z a b t false) (x : X) (y : Y) :
    (alice send next).run x y = (next (send x)).run x y := rfl

@[simp] theorem run_bob (send : Y → BitString b) (next : BitString b → AsymProto X Y Z a b t true)
    (x : X) (y : Y) : (bob send next).run x y = (next (send y)).run x y := rfl

/-- Precompose Alice's input with `φ` and Bob's input with `ψ`. -/
@[expose]
def comap (φ : X' → X) (ψ : Y' → Y) :
    {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn → AsymProto X' Y' Z a b t turn
  | _, _, .output z => .output z
  | _, _, .alice send next => .alice (send ∘ φ) fun m => (next m).comap φ ψ
  | _, _, .bob send next => .bob (send ∘ ψ) fun m => (next m).comap φ ψ

@[simp] theorem run_comap (φ : X' → X) (ψ : Y' → Y) :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (x : X') (y : Y'),
      (P.comap φ ψ).run x y = P.run (φ x) (ψ y)
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, x, y => run_comap φ ψ (next (send (φ x))) x y
  | _, _, .bob send next, x, y => run_comap φ ψ (next (send (ψ y))) x y

/-- Swap Alice and Bob, flipping message sizes `(a, b)` and the starting turn. -/
@[expose]
def swapPlayers :
    {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn → AsymProto Y X Z b a t (!turn)
  | _, _, .output z => .output z
  | _, _, .alice send next => .bob send fun m => (next m).swapPlayers
  | _, _, .bob send next => .alice send fun m => (next m).swapPlayers

@[simp] theorem run_swapPlayers :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (y : Y) (x : X),
      P.swapPlayers.run y x = P.run x y
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, y, x => run_swapPlayers (next (send x)) y x
  | _, _, .bob send next, y, x => run_swapPlayers (next (send y)) y x

/-- Pad a `t`-round `AsymProto` with one extra unused round budget, preserving its output. -/
@[expose]
def padRound :
    {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn → AsymProto X Y Z a b (t + 1) turn
  | _, _, .output z => .output z
  | _, _, .alice send next => .alice send fun m => (next m).padRound
  | _, _, .bob send next => .bob send fun m => (next m).padRound

@[simp] theorem run_padRound :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (x : X) (y : Y),
      P.padRound.run x y = P.run x y
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, x, y => run_padRound (next (send x)) x y
  | _, _, .bob send next, x, y => run_padRound (next (send y)) x y

/-- Compile an alternating `[a, b]`-bit `AsymProto` into a canonical bit-level `Protocol`. -/
@[expose]
def toProtocol : {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn → Protocol X Y Z
  | _, _, .output z => .output z
  | _, _, .alice send next => Protocol.aliceSend a send fun m => (next m).toProtocol
  | _, _, .bob send next => Protocol.bobSend b send fun m => (next m).toProtocol

@[simp] theorem run_toProtocol :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (x : X) (y : Y),
      P.toProtocol.run x y = P.run x y
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, x, y => by
      simp only [toProtocol, Protocol.run_aliceSend, run_alice]
      exact run_toProtocol (next (send x)) x y
  | _, _, .bob send next, x, y => by
      simp only [toProtocol, Protocol.run_bobSend, run_bob]
      exact run_toProtocol (next (send y)) x y

private theorem toProtocol_swapPlayers :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn),
      P.swapPlayers.toProtocol = P.toProtocol.swap
  | _, _, .output _ => rfl
  | _, _, .alice send next => by
      simp only [swapPlayers, toProtocol, Protocol.bobSend]
      congr 1
      have hcongr : (fun m => (next m).swapPlayers.toProtocol.swap) =
          (fun m => (next m).toProtocol) := funext fun m => by
        rw [toProtocol_swapPlayers (next m), Protocol.swap_invol]
      rw [hcongr]
  | _, _, .bob send next => by
      simp only [swapPlayers, toProtocol, Protocol.bobSend, Protocol.swap_invol]
      congr 1
      funext m
      exact toProtocol_swapPlayers (next m)

theorem aliceBits_toProtocol_le :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn),
      P.toProtocol.aliceBits ≤ ((t + if turn then 1 else 0) / 2) * a
  | _, _, .output _ => Nat.zero_le _
  | t + 1, true, .alice _ next => by
      refine (Protocol.aliceBits_aliceSend_le fun m => aliceBits_toProtocol_le (next m)).trans ?_
      have hdiv : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      simp only [ite_true, hdiv, Nat.add_mul, one_mul]
      exact le_of_eq (add_comm _ _)
  | t + 1, false, .bob _ next => by
      refine (Protocol.aliceBits_bobSend_le fun m => aliceBits_toProtocol_le (next m)).trans ?_
      simp only [ite_true]
      exact le_rfl

theorem bobBits_toProtocol_le {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) :
    P.toProtocol.bobBits ≤ ((t + if turn then 0 else 1) / 2) * b := by
  have h := aliceBits_toProtocol_le P.swapPlayers
  rw [toProtocol_swapPlayers, Protocol.aliceBits_swap] at h
  cases turn <;> simpa using h

/-- Embed an alternating `[a, b]`-bit `AsymProto` into a canonical `t`-round `RoundProtocol` over
the common message alphabet `BitString (max a b)`. -/
@[expose]
def toRoundProtocol :
    {t : ℕ} → {turn : Bool} → AsymProto X Y Z a b t turn →
      RoundProtocol X Y (BitString (max a b)) Z t
  | _, _, .output z => .output z
  | _, _, .alice send next =>
      .alice (fun x i => if h : i.val < a then send x ⟨i.val, h⟩ else false)
        fun m => (next fun i => m ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left a b)⟩).toRoundProtocol
  | _, _, .bob send next =>
      .bob (fun y i => if h : i.val < b then send y ⟨i.val, h⟩ else false)
        fun m => (next fun i => m ⟨i.val, lt_of_lt_of_le i.isLt (le_max_right a b)⟩).toRoundProtocol

@[simp] theorem run_toRoundProtocol :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (x : X) (y : Y),
      P.toRoundProtocol.run x y = P.run x y
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, x, y => by
      simp only [toRoundProtocol, RoundProtocol.run_alice, run_alice]
      have hrec : (fun i : Fin a =>
          if h : (⟨i.val, lt_of_lt_of_le i.isLt (le_max_left a b)⟩ : Fin (max a b)).val < a
          then send x ⟨i.val, h⟩ else false) = send x := funext fun i => by simp [i.isLt]
      rw [hrec]
      exact run_toRoundProtocol (next (send x)) x y
  | _, _, .bob send next, x, y => by
      simp only [toRoundProtocol, RoundProtocol.run_bob, run_bob]
      have hrec : (fun i : Fin b =>
          if h : (⟨i.val, lt_of_lt_of_le i.isLt (le_max_right a b)⟩ : Fin (max a b)).val < b
          then send y ⟨i.val, h⟩ else false) = send y := funext fun i => by simp [i.isLt]
      rw [hrec]
      exact run_toRoundProtocol (next (send y)) x y

/-- Distributional error of a deterministic `AsymProto` on `ν : PMF (X × Y)` for computing `f`. -/
@[expose]
noncomputable def distError [Fintype X] [Fintype Y] [DecidableEq Z]
    (P : AsymProto X Y Z a b t turn) (ν : PMF (X × Y)) (f : X → Y → Z) : ℝ :=
  ∑ xy : X × Y, (ν xy).toReal * if P.run xy.1 xy.2 = f xy.1 xy.2 then 0 else 1

theorem distError_nonneg [Fintype X] [Fintype Y] [DecidableEq Z]
    (P : AsymProto X Y Z a b t turn) (ν : PMF (X × Y)) (f : X → Y → Z) :
    0 ≤ P.distError ν f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem distError_comap [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq Z]
    (φ : X' → X) (ψ : Y' → Y) (P : AsymProto X Y Z a b t turn)
    (ν : PMF (X' × Y')) (f : X → Y → Z) :
    (P.comap φ ψ).distError ν (fun x y => f (φ x) (ψ y)) =
      P.distError (ν.map fun xy => (φ xy.1, ψ xy.2)) f := by
  simp only [distError, run_comap]
  exact (PMF.sum_map_mul ν (fun xy => (φ xy.1, ψ xy.2))
    (fun xy => if P.run xy.1 xy.2 = f xy.1 xy.2 then (0 : ℝ) else 1)).symm

/-- Pulling back `distError` along an input embedding `(φ, ψ)` when `f ∘ (φ × ψ)` agrees with
`f'` on the support of `ν`. -/
theorem distError_comap_of_support [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq Z] (φ : X' → X) (ψ : Y' → Y)
    (P : AsymProto X Y Z a b t turn) (ν : PMF (X' × Y')) (f : X → Y → Z) (f' : X' → Y' → Z)
    (heq : ∀ q ∈ ν.support, f (φ q.1) (ψ q.2) = f' q.1 q.2) :
    (P.comap φ ψ).distError ν f' = P.distError (ν.map fun q => (φ q.1, ψ q.2)) f := by
  rw [← distError_comap]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ ν.support
  · simp only [heq q hq]
  · simp [show ν q = 0 by simpa [PMF.mem_support_iff] using hq]

theorem distError_swapPlayers [Fintype X] [Fintype Y] [DecidableEq Z]
    (P : AsymProto X Y Z a b t turn) (ν : PMF (X × Y)) (f : X → Y → Z) :
    P.swapPlayers.distError (ν.map Prod.swap) (fun y x => f x y) = P.distError ν f := by
  simp only [distError]
  rw [PMF.sum_map_mul]
  exact Finset.sum_congr rfl fun xy _ => by simp [run_swapPlayers]

end AsymProto

/-- A public-coin randomized `t`-round `[a, b]`-bit asymmetric protocol: a distribution over
deterministic `AsymProto`s. -/
abbrev PublicCoinAsym (X Y Z : Type*) (a b t : ℕ) (turn : Bool) : Type _ :=
  PMF (AsymProto X Y Z a b t turn)

/-- `AsymProto` as a `RandomizedCost` model with uniform unit cost `0` (rounds and message lengths
are tracked statically in the type). -/
@[expose]
def AsymProto.randomizedCost (X Y Z : Type*) (a b t : ℕ) (turn : Bool) :
    RandomizedCost (AsymProto X Y Z a b t turn) (X × Y) Z where
  eval P xy := P.run xy.1 xy.2
  cost _ := 0

/-- Worst-case error probability of a public-coin asymmetric protocol `μ` on `(x, y)` for `f`. -/
@[expose]
noncomputable def PublicCoinAsym.errorProb {X Y Z : Type*} {a b t : ℕ} {turn : Bool}
    (μ : PublicCoinAsym X Y Z a b t turn) (f : X → Y → Z) (x : X) (y : Y) : ℝ :=
  PMF.errorProb (fun (P : AsymProto X Y Z a b t turn) (xy : X × Y) => P.run xy.1 xy.2 = f xy.1 xy.2)
    μ (x, y)

/-- A public-coin asymmetric protocol `μ` solves `f` with worst-case error at most `ε`. -/
@[expose]
def PublicCoinAsym.Solves {X Y Z : Type*} {a b t : ℕ} {turn : Bool}
    (μ : PublicCoinAsym X Y Z a b t turn) (ε : ℝ) (f : X → Y → Z) : Prop :=
  ∀ x y, μ.errorProb f x y ≤ ε

/-- **Yao's averaging principle for `PublicCoinAsym`**: if `μ` solves `f` with worst-case error at
most `ε`, then for every finite input distribution `ν : PMF (X × Y)` there is a deterministic
protocol `P : AsymProto X Y Z a b t turn` with `P.distError ν f ≤ ε`. -/
theorem PublicCoinAsym.Solves.exists_distError_le {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Z] {a b t : ℕ} {turn : Bool} {μ : PublicCoinAsym X Y Z a b t turn} {ε : ℝ}
    {f : X → Y → Z} (hμ : μ.Solves ε f) (ν : PMF (X × Y)) :
    ∃ P : AsymProto X Y Z a b t turn, P.distError ν f ≤ ε := by
  have hsol : (AsymProto.randomizedCost X Y Z a b t turn).Solves μ ε
      (fun xy z => z = f xy.1 xy.2) Set.univ := fun xy _ => hμ xy.1 xy.2
  obtain ⟨P, -, hP⟩ :=
    RandomizedCost.Solves.exists_distributionalError_le hsol (ν := ν) (fun _ _ => Set.mem_univ _)
  refine ⟨P, ?_⟩
  have heq : (AsymProto.randomizedCost X Y Z a b t turn).distributionalError P ν
      (fun xy z => z = f xy.1 xy.2) = P.distError ν f := by
    classical
    rw [RandomizedCost.distributionalError, PMF.errorProb, PMF.toOuterMeasure_apply_toReal,
      AsymProto.distError]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [Set.mem_ofPred_eq, AsymProto.randomizedCost]
    by_cases h : P.run xy.1 xy.2 = f xy.1 xy.2 <;> simp [h]
  simpa only [heq] using hP

end Cslib.Communication
