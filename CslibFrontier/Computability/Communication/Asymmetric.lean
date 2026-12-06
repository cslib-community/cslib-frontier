/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.RoundProtocol
public import Cslib.Probability.PMF
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric communication, Richness Lemma, Round Elimination, and static cell-probe lower bounds

This module formalizes the asymmetric communication complexity framework of
[Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998] (STOC 1995 / *JCSS*
1998; see also [Miltersen][Miltersen1999]), the information-theoretic distributional round
elimination lemma and predecessor lower bound of [Sen and Venkatesh][SenVenkatesh2008], and the
bridge to static cell-probe data structures (`Cslib.CellProbe.Mem`, `Cslib.CellProbe.ProbeTree`).

## Asymmetric communication and static cell-probe compilation

1. **Asymmetric bit budgets on canonical `Protocol` (`Protocol.aliceBits`, `Protocol.bobBits`):**
   Tracks Alice's and Bob's worst-case bit counts separately on `Cslib.Communication.Protocol`,
   with `depth_le_aliceBits_add_bobBits`, `aliceBits_aliceSend_le`, `bobBits_bobSend_le`.
2. **Alternating `t`-round `[a, b]`-bit protocols (`AsymProto X Y Z a b t turn`,
   `PublicCoinAsym`):** Alice sends `a`-bit messages (`BitString a`) on Alice turns (`turn = true`)
   and Bob sends `b`-bit messages (`BitString b`) on Bob turns (`turn = false`).
   `AsymProto.toProtocol` compiles into canonical `Protocol X Y Z` with exact `run` agreement and
   asymmetric bit bounds `aliceBits ≤ ((t + if turn then 1 else 0) / 2) * a` and
   `bobBits ≤ ((t + if turn then 0 else 1) / 2) * b`; `AsymProto.toRoundProtocol` embeds into
   canonical `RoundProtocol`. Public-coin protocols satisfy Yao's averaging principle
   (`PublicCoinAsym.Solves.exists_distError_le`).
3. **Static cell-probe compilation (`StaticCellProbe`, `StaticCellProbe.toAsymProto`,
   `StaticCellProbe.toProtocol`):** Any static cell-probe data structure over canonical
   `Cslib.CellProbe.Mem S w` and `Cslib.CellProbe.ProbeTree S w Z` answering queries in worst-case
   depth `t` (including write-using query trees, simulated locally by Alice via a write overlay at
   zero communication cost) compiles into a `(2 * t + 1)`-round `[max (Nat.clog 2 S) 1, w]`-bit
   Alice-first `AsymProto` and a canonical `Protocol` with `aliceBits ≤ t * Nat.clog 2 S + 1` and
   `bobBits ≤ t * w`.

## Richness Lemma and exponential lower bounds

* **Deterministic Richness Lemma (`Protocol.richness_lemma`,
  [Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5 and
  Appendix][MiltersenNisanSafraWigderson1998]):**
  If `f : X → Y → Bool` is `(u, v)`-rich (`IsRich f u v`: at least `v` columns each have at least
  `u` `true`-entries, `1 ≤ u`, `1 ≤ v`) and `p : Protocol X Y Bool` computes `f`, then `f` contains
  a monochromatic `1`-rectangle `A × B` with `u ≤ 2 ^ p.aliceBits * A.card` and
  `v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card`.
* **One-sided randomized Richness Lemma (`PublicCoin.oneSided_richness_lemma`,
  [Miltersen, Nisan, Safra and Wigderson, Section 3.1,
  Lemma 5][MiltersenNisanSafraWigderson1998]):**
  Extends the Richness Lemma to one-sided-error (`≤ 1 / 2`) public-coin protocols with
  `u ≤ 8 * 2 ^ a * A.card` and `v ≤ 8 * 2 ^ (a + b) * B.card`.
* **Applications (asymmetric communication & static cell-probe lower bounds):**
  1. **Index (`indexFun`, `indexFun_asym_lower_bound`, `indexFun_staticCellProbe_lower_bound`):**
     `n ≤ 2 ^ (a + 1) * (a + b + 1)` and `n ≤ 2 ^ (t * ⌈log₂ S⌉ + 2) * (t * ⌈log₂ S⌉ + t * w + 2)`.
  2. **Asymmetric Set Disjointness (`asymDisj`, `asymDisj_asym_lower_bound`,
     `asymDisj_staticCellProbe_lower_bound`):**
     `(n / 2 - k) ^ k ≤ 2 ^ a * (a + b + 1) ^ k` for `k`-subset vs. `n`-bit-set disjointness.
  3. **Partial Match (`partialMatch`, `partialMatch_asym_lower_bound_of_disj`,
     `partialMatch_asym_lower_bound_of_index`, `partialMatch_staticCellProbe_lower_bound_of_disj`,
     `partialMatch_staticCellProbe_lower_bound_of_index`):**
     Both exponential disjointness-regime and index-regime asymmetric and static cell-probe lower
     bounds.

## Round Elimination Lemma and Predecessor lower bounds

* **Exact deterministic Round Elimination (`det_round_elim_alice_prefix`,
  `det_round_elim_bob`):** Eliminates a first `a`-bit Alice message on `aliceElimPrefix k f`
  (`2 ^ a ≤ k`) or `b`-bit Bob message on `bobElim k f` (`2 ^ b ≤ k`) with zero error.
* **Information-theoretic distributional Round Elimination (`dist_round_elim_alice_prefix`,
  `dist_round_elim_bob`, [Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
  [Miltersen, Nisan, Safra and Wigderson, Section 4.1,
  Lemma 11][MiltersenNisanSafraWigderson1998]):**
  Using the exact KL chain rule on `k`-fold i.i.d. distributions conditioned on an `a`-bit message,
  Pinsker's inequality (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`), and
  statistical-distance score bounds (`Cslib.Probability.PMF.abs_sum_mul_sub_le`), eliminates an
  `a`-bit Alice message on `aliceElimPrefix k f` (or `b`-bit Bob message on `bobElim k f`) with
  additive distributional error at most `√(a * Real.log 2 / (2 * k))` — linear in `a` rather than
  `2 ^ a`.
* **Colored Predecessor lower bounds (`colorPred`, `colorPred_publicCoin_lower_bound`,
  `colorPred_staticCellProbe_lower_bound`, `colorPred_det_lower_bound`,
  [Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008];
  [Miltersen, Nisan, Safra and Wigderson, Section 4.2,
  Theorem 13][MiltersenNisanSafraWigderson1998]):**
  Alternates Alice-prefix and Bob-bucket self-reductions of `colorPred m n` over an inductively
  constructed hard distribution, proving that every `2 * r`-round public-coin `[a, b]`-bit
  protocol solving `colorPred m n` with error at most `1 / 6` satisfies
  `m < (2 * Nat.clog 2 (72 * b * r ^ 2) + 1) * (72 * a * r ^ 2) ^ r ∨ n < 2 * (72 * b * r ^ 2) ^ r`,
  and every `r`-probe deterministic static cell-probe data structure with `S` cells of `w`-bit words
  satisfies the same trade-off with `r + 1` in place of `r` and `a = max (Nat.clog 2 S) 1`
  (corresponding asymptotically to `Ω(log log U / log log log U)` and `Ω(√(log n / log log n))`
  for `U = 2 ^ m`, polynomial space `S = n ^ O(1)`, and word size `w = (log U) ^ O(1)`).

## Main definitions

* `Cslib.Communication.Protocol.aliceBits`, `Cslib.Communication.Protocol.bobBits`:
  per-player bit budgets on deterministic protocols.
* `Cslib.Communication.AsymProto`, `Cslib.Communication.PublicCoinAsym`: alternating `t`-round
  `[a, b]`-bit asymmetric communication protocols (deterministic and public-coin).
* `Cslib.Communication.StaticCellProbe`: static cell-probe data structures on canonical
  `Cslib.CellProbe.{Mem, ProbeTree}`.
* `Cslib.Communication.IsRich`, `Cslib.Communication.indexFun`, `Cslib.Communication.asymDisj`,
  `Cslib.Communication.partialMatch`: richness predicate and explicit hard problems.
* `Cslib.Communication.aliceElimPrefix`, `Cslib.Communication.bobElim`,
  `Cslib.Communication.aliceElimDist`, `Cslib.Communication.bobElimDist`: round-elimination
  selection problems and distributions.
* `Cslib.Communication.colorPred`: Boolean colored predecessor problem on `Fin (2 ^ m)` with `n`
  elements.

## Main results

* `Cslib.Communication.StaticCellProbe.toAsymProto`,
  `Cslib.Communication.StaticCellProbe.run_toAsymProto`: static cell-probe-to-asymmetric
  communication compilation.
* `Cslib.Communication.Protocol.richness_lemma`,
  `Cslib.Communication.PublicCoin.oneSided_richness_lemma`: deterministic and one-sided randomized
  Richness Lemmas.
* `Cslib.Communication.indexFun_asym_lower_bound`,
  `Cslib.Communication.asymDisj_asym_lower_bound`,
  `Cslib.Communication.partialMatch_asym_lower_bound_of_disj`,
  `Cslib.Communication.partialMatch_asym_lower_bound_of_index` (and their `StaticCellProbe`
  counterparts).
* `Cslib.Communication.det_round_elim_alice_prefix`, `Cslib.Communication.det_round_elim_bob`,
  `Cslib.Communication.dist_round_elim_alice_prefix`, `Cslib.Communication.dist_round_elim_bob`:
  deterministic and distributional MNSW98 Round Elimination Lemmas.
* `Cslib.Communication.colorPred_publicCoin_lower_bound`,
  `Cslib.Communication.colorPred_staticCellProbe_lower_bound`,
  `Cslib.Communication.colorPred_det_lower_bound`: unconditional asymmetric communication and
  static cell-probe lower bounds for Predecessor.

## References

* [P. B. Miltersen, N. Nisan, S. Safra, A. Wigderson, *On Data Structures and Asymmetric
  Communication Complexity*][MiltersenNisanSafraWigderson1998]
* [P. Sen, S. Venkatesh, *Lower Bounds for Predecessor Searching in the Cell Probe
  Model*][SenVenkatesh2008]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/

public section

namespace Cslib.Communication

open Finset Cslib.BitString Cslib.Probability Cslib.CellProbe
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: Asymmetric bit budgets on `Protocol` and alternating `AsymProto` -/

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
  | alice _ p₀ p₁ ih₀ ih₁ => simp only [depth_alice, aliceBits_alice, bobBits_alice]; omega
  | bob _ p₀ p₁ ih₀ ih₁ => simp only [depth_bob, aliceBits_bob, bobBits_bob]; omega

theorem aliceBits_le_depth (p : Protocol X Y Z) : p.aliceBits ≤ p.depth := by
  induction p with
  | output _ => simp
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp only [aliceBits, depth]; omega

theorem bobBits_le_depth (p : Protocol X Y Z) : p.bobBits ≤ p.depth := by
  induction p with
  | output _ => simp
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp only [bobBits, depth]; omega

@[simp] theorem aliceBits_swap (p : Protocol X Y Z) : p.swap.aliceBits = p.bobBits := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [swap, ih₀, ih₁]

@[simp] theorem bobBits_swap (p : Protocol X Y Z) : p.swap.bobBits = p.aliceBits := by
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

theorem bobBits_toProtocol_le :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn),
      P.toProtocol.bobBits ≤ ((t + if turn then 0 else 1) / 2) * b
  | _, _, .output _ => Nat.zero_le _
  | t + 1, true, .alice _ next => by
      refine (Protocol.bobBits_aliceSend_le fun m => bobBits_toProtocol_le (next m)).trans ?_
      simp only [ite_true, add_zero]
      exact le_rfl
  | t + 1, false, .bob _ next => by
      refine (Protocol.bobBits_bobSend_le fun m => bobBits_toProtocol_le (next m)).trans ?_
      have hdiv : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      simp only [Bool.false_eq_true, ite_false, hdiv, Nat.add_mul, one_mul]
      exact le_of_eq (add_comm _ _)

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

/-! ### Section 2: Static cell-probe data structures and asymmetric communication compilation -/

/-- A deterministic **static cell-probe data structure** over `S` cells of `w`-bit words
(`Cslib.CellProbe.Mem S w`), storing a preprocessed table `table d` for each database `d : D` and
answering each query `q : Q` by executing the adaptive cell-probe tree `query q`
[Miltersen, Nisan, Safra and Wigderson][MiltersenNisanSafraWigderson1998],
[Miltersen][Miltersen1999]. -/
structure StaticCellProbe (Q D Z : Type) (S w : ℕ) where
  /-- Preprocessing map encoding each database `d : D` into `S` cells of `w`-bit words. -/
  table : D → CellProbe.Mem S w
  /-- Adaptive cell-probe query algorithm for each query `q : Q`. -/
  query : Q → CellProbe.ProbeTree S w Z

namespace StaticCellProbe

variable {Q D Z : Type} {S w t : ℕ}

/-- Output returned by `ds` on query `q` and database `d`. -/
@[expose]
def eval (ds : StaticCellProbe Q D Z S w) (q : Q) (d : D) : Z :=
  (ds.query q).eval (ds.table d)

/-- `ds` answers every query in at most `t` cell probes (worst-case tree depth `≤ t`). -/
@[expose]
def RunsInProbes (ds : StaticCellProbe Q D Z S w) (t : ℕ) : Prop :=
  ∀ q : Q, (ds.query q).depth ≤ t

/-- Encode a cell index `i : Fin S` into `a` bits (`S ≤ 2 ^ a`) via `BitString.equivFin`. -/
private def encodeCell {S a : ℕ} (ha : S ≤ 2 ^ a) (i : Fin S) : BitString a :=
  (BitString.equivFin a).symm (Fin.castLE ha i)

/-- Bob's `w`-bit word reply to an `a`-bit cell-address message `cellBits` against memory `m`. -/
private def replyWord {S w a : ℕ} (m : CellProbe.Mem S w) (cellBits : BitString a) :
    BitString w :=
  let idx := (BitString.equivFin a cellBits).val
  (BitString.equivFin w).symm (if h : idx < S then m ⟨idx, h⟩ else ⟨0, Nat.two_pow_pos w⟩)

private theorem decode_replyWord_encodeCell {S w a : ℕ} (ha : S ≤ 2 ^ a)
    (m : CellProbe.Mem S w) (cell : Fin S) :
    BitString.equivFin w (replyWord m (encodeCell ha cell)) = m cell := by
  simp only [replyWord, encodeCell, Equiv.apply_symm_apply, Fin.val_castLE, cell.isLt, dite_true,
    Fin.eta]

/-- Apply Alice's local write overlay `ov : Fin S → Option (Fin (2 ^ w))` on top of Bob's static
memory `m : CellProbe.Mem S w`. -/
private def applyOverlay (ov : Fin S → Option (Fin (2 ^ w))) (m : CellProbe.Mem S w) :
    CellProbe.Mem S w :=
  fun i => (ov i).getD (m i)

/-- Step Alice's local write-free / cached prefix of a `ProbeTree`, stopping either at an output
`.pure z` or at the first read of an uncached cell `i : Fin S` (returning the cell index and
continuation). Because writes and reads of previously written cells consume probes locally without
communication, the remaining tree depth strictly decreases on every emitted read. -/
private def peelLocal (ov : Fin S → Option (Fin (2 ^ w))) :
    CellProbe.ProbeTree S w Z →
      Z ⊕ (Fin S × (Fin S → Option (Fin (2 ^ w))) × (Fin (2 ^ w) → CellProbe.ProbeTree S w Z))
  | .pure z => .inl z
  | .liftBind (.write i v) k => peelLocal (Function.update ov i (some v)) (k PUnit.unit)
  | .liftBind (.read i) k =>
      match ov i with
      | some v => peelLocal ov (k v)
      | none => .inr (i, ov, k)

private theorem peelLocal_eval :
    ∀ (tr : CellProbe.ProbeTree S w Z) (ov : Fin S → Option (Fin (2 ^ w))) (m : CellProbe.Mem S w),
      match peelLocal ov tr with
      | .inl z => ProbeTree.eval tr (applyOverlay ov m) = z
      | .inr (i, ov', k) =>
          ProbeTree.eval tr (applyOverlay ov m) = ProbeTree.eval (k (m i)) (applyOverlay ov' m) ∧
          ∀ v, ProbeTree.depth (k v) < ProbeTree.depth tr
  | .pure z, ov, m => by simp [peelLocal, ProbeTree.eval]
  | .liftBind (.write i v) k, ov, m => by
      have hov : Function.update (applyOverlay ov m) i v =
          applyOverlay (Function.update ov i (some v)) m := funext fun j => by
        by_cases h : j = i
        · subst h; simp [applyOverlay]
        · simp [applyOverlay, h]
      have ih := peelLocal_eval (k PUnit.unit) (Function.update ov i (some v)) m
      change match peelLocal (Function.update ov i (some v)) (k PUnit.unit) with
        | .inl z => ProbeTree.eval (.liftBind (.write i v) k) (applyOverlay ov m) = z
        | .inr (i', ov', k') =>
            ProbeTree.eval (.liftBind (.write i v) k) (applyOverlay ov m) =
              ProbeTree.eval (k' (m i')) (applyOverlay ov' m) ∧
            ∀ val, ProbeTree.depth (k' val) < ProbeTree.depth (.liftBind (.write i v) k)
      cases hpeel : peelLocal (Function.update ov i (some v)) (k PUnit.unit) with
      | inl z =>
          rw [hpeel] at ih
          change ProbeTree.eval (k PUnit.unit) (Function.update (applyOverlay ov m) i v) = z
          rw [hov]; exact ih
      | inr p =>
          rcases p with ⟨i', ov', k'⟩
          rw [hpeel] at ih
          refine ⟨?_, fun val => lt_trans (ih.2 val) (Nat.lt_succ_self _)⟩
          change ProbeTree.eval (k PUnit.unit) (Function.update (applyOverlay ov m) i v) = _
          rw [hov]; exact ih.1
  | .liftBind (.read i) k, ov, m => by
      simp only [peelLocal]
      cases hovi : ov i with
      | some v =>
          dsimp only
          have hmi : applyOverlay ov m i = v := by simp [applyOverlay, hovi]
          have ih := peelLocal_eval (k v) ov m
          cases hpeel : peelLocal ov (k v) with
          | inl z =>
              dsimp only
              rw [hpeel] at ih
              change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = z
              rw [hmi]; exact ih
          | inr p =>
              dsimp only
              rcases p with ⟨i', ov', k'⟩
              rw [hpeel] at ih
              refine ⟨?_, fun val => lt_of_lt_of_le (ih.2 val) ?_⟩
              · change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = _
                rw [hmi]; exact ih.1
              · exact Nat.le_succ_of_le (Finset.le_sup (f := fun u => ProbeTree.depth (k u))
                  (mem_univ v))
      | none =>
          dsimp only
          have hmi : applyOverlay ov m i = m i := by simp [applyOverlay, hovi]
          refine ⟨?_, fun v => Nat.lt_succ_of_le
            (Finset.le_sup (f := fun u => ProbeTree.depth (k u)) (mem_univ v))⟩
          change ProbeTree.eval (k (applyOverlay ov m i)) (applyOverlay ov m) = _
          rw [hmi]

/-- Alice's `a`-bit cell-address message for one round of static cell-probe simulation. -/
private def aliceCellMsg {S w a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (st : CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w)))) : BitString a :=
  match peelLocal st.2 st.1 with
  | .inl _ => encodeCell ha ⟨0, hS⟩
  | .inr (cell, _, _) => encodeCell ha cell

/-- Update Alice's `(tree, overlay)` state after receiving Bob's `w`-bit word `wordBits`. -/
private def advanceState {S w : ℕ}
    (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w))))
    (wordBits : BitString w) (q : Q) :
    CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w))) :=
  match peelLocal (state q).2 (state q).1 with
  | .inl z => (.pure z, (state q).2)
  | .inr (_, ov', k) => (k (BitString.equivFin w wordBits), ov')

/-- Shared single-step correctness for `advanceState` when Bob replies with `replyWord`. -/
private theorem advanceState_step {S w a : ℕ} (hS : 0 < S) (ha : S ≤ 2 ^ a)
    (m : CellProbe.Mem S w)
    (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w))))
    (q : Q) {t : ℕ} (hdep : (state q).1.depth ≤ t + 1) :
    let nextSt := advanceState state (replyWord m (aliceCellMsg hS ha (state q)))
    (nextSt q).1.depth ≤ t ∧
      (nextSt q).1.eval (applyOverlay (nextSt q).2 m) =
        (state q).1.eval (applyOverlay (state q).2 m) := by
  dsimp only
  have hpeel := peelLocal_eval (state q).1 (state q).2 m
  cases hp : peelLocal (state q).2 (state q).1 with
  | inl z =>
      rw [hp] at hpeel
      simp only [advanceState, hp, ProbeTree.depth, ProbeTree.eval]
      exact ⟨Nat.zero_le t, hpeel.symm⟩
  | inr p =>
      rcases p with ⟨cell, ov', k⟩
      rw [hp] at hpeel
      have hword : BitString.equivFin w (replyWord m (aliceCellMsg hS ha (state q))) = m cell := by
        simp only [aliceCellMsg, hp]
        exact decode_replyWord_encodeCell ha m cell
      simp only [advanceState, hp, hword]
      exact ⟨by have := hpeel.2 (m cell); omega, hpeel.1.symm⟩

private theorem le_pow_max_clog (S : ℕ) : S ≤ 2 ^ max (Nat.clog 2 S) 1 :=
  (Nat.le_pow_clog (by omega : 1 < 2) S).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

/-- Compile a `t`-probe Boolean `StaticCellProbe` (`0 < S`) into a `(2 * t + 1)`-round
`[max (Nat.clog 2 S) 1, w]`-bit Alice-first `AsymProto`: Alice sends `t` cell addresses (using a
local write overlay so local writes and cached reads cost zero communication), Bob replies with `t`
`w`-bit words, and Alice sends her final `1`-bit Boolean output in round `2 * t + 1`. -/
private def compileBoolLoop (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    (t : ℕ) → (Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w)))) →
      AsymProto Q D Bool (max (Nat.clog 2 S) 1) w (2 * t + 1) true
  | 0, state =>
      .alice
        (fun q _ =>
          match peelLocal (state q).2 (state q).1 with
          | .inl z => z
          | .inr _ => false)
        fun bs => .output (bs ⟨0, by omega⟩)
  | t + 1, state =>
      .alice (fun q => aliceCellMsg hS (le_pow_max_clog S) (state q)) fun cellBits =>
        .bob (fun d => replyWord (table d) cellBits) fun wordBits =>
          compileBoolLoop hS table t (advanceState state wordBits)

private theorem run_compileBoolLoop (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w))))
      (q : Q) (d : D),
      (state q).1.depth ≤ t →
      (compileBoolLoop hS table t state).run q d =
        (state q).1.eval (applyOverlay (state q).2 (table d))
  | 0, state, q, d, hdep => by
      have hpeel := peelLocal_eval (state q).1 (state q).2 (table d)
      simp only [compileBoolLoop, AsymProto.run_alice, AsymProto.run_output]
      cases hp : peelLocal (state q).2 (state q).1 with
      | inl z => rw [hp] at hpeel; exact hpeel.symm
      | inr p =>
          rcases p with ⟨_, _, k⟩
          rw [hp] at hpeel
          have := hpeel.2 ⟨0, Nat.two_pow_pos w⟩
          omega
  | t + 1, state, q, d, hdep => by
      simp only [compileBoolLoop, AsymProto.run_alice, AsymProto.run_bob]
      obtain ⟨hdep', heval'⟩ := advanceState_step hS (le_pow_max_clog S) (table d) state q hdep
      exact (run_compileBoolLoop hS table t _ q d hdep').trans heval'

/-- **Static cell-probe to alternating asymmetric protocol compilation**: any `t`-probe
Boolean `StaticCellProbe Q D Bool S w` (`0 < S`) compiles into a `(2 * t + 1)`-round
`[max (Nat.clog 2 S) 1, w]`-bit Alice-first `AsymProto` with identical outputs. -/
def toAsymProto (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    AsymProto Q D Bool (max (Nat.clog 2 S) 1) w (2 * t + 1) true :=
  compileBoolLoop hS ds.table t fun q => (ds.query q, fun _ => none)

theorem run_toAsymProto (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) {t : ℕ}
    (hrun : ds.RunsInProbes t) (q : Q) (d : D) :
    (ds.toAsymProto hS t).run q d = ds.eval q d := by
  have h := run_compileBoolLoop hS ds.table t (fun q' => (ds.query q', fun _ => none)) q d (hrun q)
  have hov : applyOverlay (fun _ : Fin S => (none : Option (Fin (2 ^ w)))) (ds.table d) =
      ds.table d := funext fun _ => rfl
  simpa only [toAsymProto, eval, hov] using h

/-- Direct bit-level `Protocol` compilation of a `t`-probe Boolean `StaticCellProbe` with sharp
per-player bit budgets `aliceBits ≤ t * Nat.clog 2 S + 1` and `bobBits ≤ t * w` (no `max · 1`
overhead on cell addresses when `S = 1`). -/
private def compileBoolProtocol (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    (t : ℕ) → (Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w)))) →
      Protocol Q D Bool
  | 0, state =>
      .alice (fun q => match peelLocal (state q).2 (state q).1 with | .inl z => z | .inr _ => false)
        (.output false) (.output true)
  | t + 1, state =>
      Protocol.aliceSend (Nat.clog 2 S)
        (fun q => aliceCellMsg hS (Nat.le_pow_clog (by omega : 1 < 2) S) (state q))
        fun cellBits =>
          Protocol.bobSend w (fun d => replyWord (table d) cellBits) fun wordBits =>
            compileBoolProtocol hS table t (advanceState state wordBits)

private theorem run_compileBoolProtocol (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w))))
      (q : Q) (d : D),
      (state q).1.depth ≤ t →
      (compileBoolProtocol hS table t state).run q d =
        (state q).1.eval (applyOverlay (state q).2 (table d))
  | 0, state, q, d, hdep => by
      have hpeel := peelLocal_eval (state q).1 (state q).2 (table d)
      simp only [compileBoolProtocol, Protocol.run_alice, Protocol.run_output]
      cases hp : peelLocal (state q).2 (state q).1 with
      | inl z => rw [hp] at hpeel; cases z <;> simp [hpeel]
      | inr p =>
          rcases p with ⟨_, _, k⟩
          rw [hp] at hpeel
          have := hpeel.2 ⟨0, Nat.two_pow_pos w⟩
          omega
  | t + 1, state, q, d, hdep => by
      simp only [compileBoolProtocol, Protocol.run_aliceSend, Protocol.run_bobSend]
      obtain ⟨hdep', heval'⟩ :=
        advanceState_step hS (Nat.le_pow_clog (by omega : 1 < 2) S) (table d) state q hdep
      exact (run_compileBoolProtocol hS table t _ q d hdep').trans heval'

private theorem aliceBits_compileBoolProtocol_le (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w)))),
      (compileBoolProtocol hS table t state).aliceBits ≤ t * Nat.clog 2 S + 1
  | 0, _ => by simp [compileBoolProtocol]
  | t + 1, state => by
      refine (Protocol.aliceBits_aliceSend_le fun _ =>
        Protocol.aliceBits_bobSend_le fun _ =>
          aliceBits_compileBoolProtocol_le hS table t _).trans ?_
      rw [Nat.succ_mul]; omega

private theorem bobBits_compileBoolProtocol_le (hS : 0 < S) (table : D → CellProbe.Mem S w) :
    ∀ (t : ℕ) (state : Q → CellProbe.ProbeTree S w Bool × (Fin S → Option (Fin (2 ^ w)))),
      (compileBoolProtocol hS table t state).bobBits ≤ t * w
  | 0, _ => by simp [compileBoolProtocol]
  | t + 1, state => by
      refine (Protocol.bobBits_aliceSend_le fun _ =>
        Protocol.bobBits_bobSend_le fun _ => bobBits_compileBoolProtocol_le hS table t _).trans ?_
      rw [Nat.succ_mul]; omega

/-- Compile a `t`-probe Boolean `StaticCellProbe` (`0 < S`) directly into a canonical bit-level
`Protocol Q D Bool` with `aliceBits ≤ t * Nat.clog 2 S + 1` and `bobBits ≤ t * w`. -/
def toProtocol (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) : Protocol Q D Bool :=
  compileBoolProtocol hS ds.table t fun q => (ds.query q, fun _ => none)

theorem run_toProtocol (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) {t : ℕ}
    (hrun : ds.RunsInProbes t) (q : Q) (d : D) :
    (ds.toProtocol hS t).run q d = ds.eval q d := by
  have h := run_compileBoolProtocol hS ds.table t (fun q' => (ds.query q', fun _ => none)) q d
    (hrun q)
  have hov : applyOverlay (fun _ : Fin S => (none : Option (Fin (2 ^ w)))) (ds.table d) =
      ds.table d := funext fun _ => rfl
  simpa only [toProtocol, eval, hov] using h

theorem aliceBits_toProtocol_le (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    (ds.toProtocol hS t).aliceBits ≤ t * Nat.clog 2 S + 1 :=
  aliceBits_compileBoolProtocol_le hS ds.table t _

theorem bobBits_toProtocol_le (ds : StaticCellProbe Q D Bool S w) (hS : 0 < S) (t : ℕ) :
    (ds.toProtocol hS t).bobBits ≤ t * w :=
  bobBits_compileBoolProtocol_le hS ds.table t _

end StaticCellProbe

/-! ### Section 3: The MNSW98 Richness Lemma and exponential lower bounds -/

/-- A Boolean matrix `f : X → Y → Bool` is **`(u, v)`-rich** when at least `v` columns `y : Y`
each contain at least `u` `true`-entries
[Miltersen, Nisan, Safra and Wigderson, Section 3.1][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def IsRich {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (u v : ℕ) : Prop :=
  v ≤ #{y : Y | u ≤ #{x : X | f x y = true}}

/-- Sub-rectangle inductive form of the MNSW98 Richness Lemma. -/
private theorem richness_lemma_aux {X Y : Type*} (p : Protocol X Y Bool) :
    ∀ (S : Finset X) (T : Finset Y) (u v : ℕ), 1 ≤ u → 1 ≤ v →
      v ≤ (T.filter fun y => u ≤ (S.filter fun x => p.run x y = true).card).card →
      ∃ (A : Finset X) (B : Finset Y), A ⊆ S ∧ B ⊆ T ∧
        (∀ x ∈ A, ∀ y ∈ B, p.run x y = true) ∧
        u ≤ 2 ^ p.aliceBits * A.card ∧
        v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  classical
  induction p with
  | output b =>
      intro S T u v hu hv hrich
      cases b with
      | false =>
          have h0 : (T.filter fun _ => u ≤ (S.filter fun _ => false = true).card).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => by simp; omega)
          change v ≤ (T.filter fun _ => u ≤ (S.filter fun _ => false = true).card).card at hrich
          omega
      | true =>
          change v ≤ (T.filter fun y => u ≤ (S.filter fun x => true = true).card).card at hrich
          have hne : (T.filter fun y => u ≤ (S.filter fun x => true = true).card).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨y₀, hy₀⟩ := hne
          have huS : u ≤ S.card := by simpa using (mem_filter.mp hy₀).2
          have hvT : v ≤ T.card := hrich.trans (card_filter_le _ _)
          exact ⟨S, T, subset_rfl, subset_rfl, fun _ _ _ _ => rfl, by simpa using huS,
            by simpa using hvT⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
      intro S T u v hu hv hrich
      let T_b (b : Bool) := T.filter fun y => send y = b
      let p_b (b : Bool) := cond b p₁ p₀
      let G_b (b : Bool) :=
        (T_b b).filter fun y => u ≤ (S.filter fun x => (p_b b).run x y = true).card
      have hcov : (T.filter fun y => u ≤ (S.filter fun x =>
          (Protocol.bob send p₀ p₁).run x y = true).card) ⊆ G_b false ∪ G_b true := by
        intro y hy
        have hy' := mem_filter.mp hy
        cases hsy : send y with
        | false =>
            exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy'.1, hsy⟩, by
              simpa [p_b, Protocol.run_bob, hsy] using hy'.2⟩)
        | true =>
            exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy'.1, hsy⟩, by
              simpa [p_b, Protocol.run_bob, hsy] using hy'.2⟩)
      have hsum : v ≤ (G_b false).card + (G_b true).card :=
        hrich.trans ((card_le_card hcov).trans (card_union_le _ _))
      set v' := (v + 1) / 2
      have hv' : 1 ≤ v' := by omega
      obtain ⟨b, hb⟩ : ∃ b, v' ≤ (G_b b).card :=
        if h0 : v' ≤ (G_b false).card then ⟨false, h0⟩ else ⟨true, by omega⟩
      obtain ⟨A, B, hAS, hBTb, hacc, hA, hB⟩ : ∃ A B, A ⊆ S ∧ B ⊆ T_b b ∧
          (∀ x ∈ A, ∀ y ∈ B, (p_b b).run x y = true) ∧
          u ≤ 2 ^ (p_b b).aliceBits * A.card ∧
          v' ≤ 2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card := by
        cases b with
        | false => exact ih₀ S (T_b false) u v' hu hv' hb
        | true => exact ih₁ S (T_b true) u v' hu hv' hb
      have hbits : (p_b b).aliceBits ≤ (Protocol.bob send p₀ p₁).aliceBits ∧
          (p_b b).bobBits + 1 ≤ (Protocol.bob send p₀ p₁).bobBits := by
        cases b <;> simp only [p_b, Bool.cond_false, Bool.cond_true, Protocol.aliceBits_bob,
          Protocol.bobBits_bob] <;> omega
      refine ⟨A, B, hAS, hBTb.trans (filter_subset _ _), fun x hx y hy => ?_, ?_, ?_⟩
      · have hsy : send y = b := (mem_filter.mp (hBTb hy)).2
        cases b <;> simpa [p_b, Protocol.run_bob, hsy] using hacc x hx y hy
      · exact hA.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hbits.1))
      · calc v ≤ 2 * v' := by omega
          _ ≤ 2 * (2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card) :=
              Nat.mul_le_mul_left 2 hB
          _ = 2 ^ ((p_b b).aliceBits + (p_b b).bobBits + 1) * B.card := by rw [pow_succ']; ring
          _ ≤ 2 ^ ((Protocol.bob send p₀ p₁).aliceBits + (Protocol.bob send p₀ p₁).bobBits) *
                B.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  | alice send p₀ p₁ ih₀ ih₁ =>
      intro S T u v hu hv hrich
      let S_b (b : Bool) := S.filter fun x => send x = b
      let p_b (b : Bool) := cond b p₁ p₀
      set u' := (u + 1) / 2
      set v' := (v + 1) / 2
      have hu' : 1 ≤ u' := by omega
      have hv' : 1 ≤ v' := by omega
      let G_b (b : Bool) :=
        T.filter fun y => u' ≤ ((S_b b).filter fun x => (p_b b).run x y = true).card
      have hcov : (T.filter fun y => u ≤ (S.filter fun x =>
          (Protocol.alice send p₀ p₁).run x y = true).card) ⊆ G_b false ∪ G_b true := by
        intro y hy
        have hy' := mem_filter.mp hy
        have hsplit : (S.filter fun x => (Protocol.alice send p₀ p₁).run x y = true) ⊆
            ((S_b false).filter fun x => (p_b false).run x y = true) ∪
              ((S_b true).filter fun x => (p_b true).run x y = true) := by
          intro x hx
          have hx' := mem_filter.mp hx
          cases hsx : send x with
          | false =>
              exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx'.1, hsx⟩, by
                simpa [p_b, Protocol.run_alice, hsx] using hx'.2⟩)
          | true =>
              exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx'.1, hsx⟩, by
                simpa [p_b, Protocol.run_alice, hsx] using hx'.2⟩)
        have hsum_u : u ≤ ((S_b false).filter fun x => (p_b false).run x y = true).card +
            ((S_b true).filter fun x => (p_b true).run x y = true).card :=
          hy'.2.trans ((card_le_card hsplit).trans (card_union_le _ _))
        by_cases h0 : u' ≤ ((S_b false).filter fun x => (p_b false).run x y = true).card
        · exact mem_union_left _ (mem_filter.mpr ⟨hy'.1, h0⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hy'.1, by omega⟩)
      have hsum_v : v ≤ (G_b false).card + (G_b true).card :=
        hrich.trans ((card_le_card hcov).trans (card_union_le _ _))
      obtain ⟨b, hb⟩ : ∃ b, v' ≤ (G_b b).card :=
        if h0 : v' ≤ (G_b false).card then ⟨false, h0⟩ else ⟨true, by omega⟩
      obtain ⟨A, B, hASb, hBT, hacc, hA, hB⟩ : ∃ A B, A ⊆ S_b b ∧ B ⊆ T ∧
          (∀ x ∈ A, ∀ y ∈ B, (p_b b).run x y = true) ∧
          u' ≤ 2 ^ (p_b b).aliceBits * A.card ∧
          v' ≤ 2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card := by
        cases b with
        | false => exact ih₀ (S_b false) T u' v' hu' hv' hb
        | true => exact ih₁ (S_b true) T u' v' hu' hv' hb
      have hbits : (p_b b).aliceBits + 1 ≤ (Protocol.alice send p₀ p₁).aliceBits ∧
          (p_b b).bobBits ≤ (Protocol.alice send p₀ p₁).bobBits := by
        cases b <;> simp only [p_b, Bool.cond_false, Bool.cond_true, Protocol.aliceBits_alice,
          Protocol.bobBits_alice] <;> omega
      refine ⟨A, B, hASb.trans (filter_subset _ _), hBT, fun x hx y hy => ?_, ?_, ?_⟩
      · have hsx : send x = b := (mem_filter.mp (hASb hx)).2
        cases b <;> simpa [p_b, Protocol.run_alice, hsx] using hacc x hx y hy
      · calc u ≤ 2 * u' := by omega
          _ ≤ 2 * (2 ^ (p_b b).aliceBits * A.card) := Nat.mul_le_mul_left 2 hA
          _ = 2 ^ ((p_b b).aliceBits + 1) * A.card := by rw [pow_succ']; ring
          _ ≤ 2 ^ (Protocol.alice send p₀ p₁).aliceBits * A.card :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hbits.1)
      · calc v ≤ 2 * v' := by omega
          _ ≤ 2 * (2 ^ ((p_b b).aliceBits + (p_b b).bobBits) * B.card) :=
              Nat.mul_le_mul_left 2 hB
          _ = 2 ^ ((p_b b).aliceBits + (p_b b).bobBits + 1) * B.card := by rw [pow_succ']; ring
          _ ≤ 2 ^ ((Protocol.alice send p₀ p₁).aliceBits + (Protocol.alice send p₀ p₁).bobBits) *
                B.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **MNSW98 Richness Lemma** (deterministic step)
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5 and
Appendix][MiltersenNisanSafraWigderson1998]:
if a `(u, v)`-rich Boolean function `f : X → Y → Bool` (`1 ≤ u`, `1 ≤ v`) is computed by a
deterministic `Protocol X Y Bool` `p`, then `f` contains a monochromatic `1`-rectangle `A × B`
satisfying `u ≤ 2 ^ p.aliceBits * A.card` and `v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card`. -/
theorem Protocol.richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hrich : IsRich f u v)
    (p : Protocol X Y Bool) (hp : ∀ x y, p.run x y = f x y) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 2 ^ p.aliceBits * A.card ∧
      v ≤ 2 ^ (p.aliceBits + p.bobBits) * B.card := by
  have hrich_p :
      v ≤ (univ.filter fun y => u ≤ (univ.filter fun x => p.run x y = true).card).card := by
    change v ≤ (univ.filter fun y => u ≤ (univ.filter fun x => f x y = true).card).card at hrich
    simpa only [hp] using hrich
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ := richness_lemma_aux p univ univ u v hu hv hrich_p
  exact ⟨A, B, fun x hx y hy => by rw [← hp x y]; exact hacc x hx y hy, hA, hB⟩

/-- **One-sided-error public-coin Richness Lemma**
[Miltersen, Nisan, Safra and Wigderson, Section 3.1, Lemma 5][MiltersenNisanSafraWigderson1998]:
if `μ : PublicCoin X Y Bool` uses at most `a` Alice bits and `b` Bob bits on its support, never
accepts a `false`-entry of `f`, and errs with probability at most `1 / 2` on every `true`-entry of
`(u, v)`-rich `f` (`4 ≤ u`, `4 ≤ v`), then `f` contains a monochromatic `1`-rectangle `A × B` with
`u ≤ 8 * 2 ^ a * A.card` and `v ≤ 8 * 2 ^ (a + b) * B.card`. -/
theorem PublicCoin.oneSided_richness_lemma {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {u v a b : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) (hrich : IsRich f u v)
    (μ : PublicCoin X Y Bool)
    (hbits : ∀ p ∈ μ.support, p.aliceBits ≤ a ∧ p.bobBits ≤ b)
    (hzero : ∀ p ∈ μ.support, ∀ x y, p.run x y = true → f x y = true)
    (herr : ∀ x y, f x y = true → μ.errorProb (fun x y z => f x y = z) x y ≤ 1 / 2) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧
      u ≤ 8 * 2 ^ a * A.card ∧
      v ≤ 8 * 2 ^ (a + b) * B.card := by
  classical
  -- Mark exactly `u` true-entries in each of the `≥ v` rich columns.
  set R : Finset Y := univ.filter fun y => u ≤ #{x : X | f x y = true}
  have hR_ge : v ≤ R.card := hrich
  have hex_sub (y : Y) (hy : y ∈ R) :
      ∃ S : Finset X, S ⊆ univ.filter (fun x => f x y = true) ∧ S.card = u :=
    exists_subset_card_eq (mem_filter.mp hy).2
  choose Sy hSy_sub hSy_card using hex_sub
  let M : Finset (X × Y) := R.attach.biUnion fun y => (Sy y.val y.property).map
    ⟨fun x => (x, y.val), fun _ _ h => (Prod.mk.inj h).1⟩
  have hM_card : M.card = R.card * u := by
    have hdisj : Set.PairwiseDisjoint (↑R.attach : Set {y // y ∈ R})
        (fun y => (Sy y.val y.property).map ⟨fun x => (x, y.val),
            fun _ _ h => (Prod.mk.inj h).1⟩) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro xy h1 h2
      rcases mem_map.mp h1 with ⟨_, _, rfl⟩
      rcases mem_map.mp h2 with ⟨_, _, heq⟩
      exact hne (Subtype.ext (Prod.mk.inj heq).2.symm)
    rw [card_biUnion hdisj]
    simp only [card_map, hSy_card, Finset.sum_const, card_attach, smul_eq_mul]
  have hM_true : ∀ xy ∈ M, f xy.1 xy.2 = true := by
    intro xy hxy
    rcases mem_biUnion.mp hxy with ⟨y, _, hy⟩
    rcases mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (mem_filter.mp (hSy_sub y.val y.property hx)).2
  -- Pick a deterministic `p ∈ μ.support` achieving distributional error `≤ 1 / 2` on `Unif(M)`.
  have hM_ne : M.Nonempty :=
    Finset.card_pos.mp (by rw [hM_card]; exact Nat.mul_pos (by omega) (by omega))
  let ν : PMF (X × Y) := PMF.uniformOfFinset M hM_ne
  have hsol : (Protocol.randomizedCost X Y Bool).Solves μ (1 / 2)
      (fun xy z => f xy.1 xy.2 = z) (↑M : Set (X × Y)) :=
    fun xy hxy => herr xy.1 xy.2 (hM_true xy hxy)
  obtain ⟨p, hp_supp, hp_err⟩ :=
    RandomizedCost.Solves.exists_distributionalError_le hsol (ν := ν) (fun xy hxy => by
      simpa [ν, PMF.mem_support_uniformOfFinset_iff] using hxy)
  -- Convert distributional error `≤ 1 / 2` on `Unif(M)` to `M.card ≤ 2 * #{xy ∈ M | p.run = true}`.
  have hacc_count : M.card ≤ 2 * (M.filter fun xy => p.run xy.1 xy.2 = true).card := by
    have herr_eq :
        (Protocol.randomizedCost X Y Bool).distributionalError p ν (fun xy z => f xy.1 xy.2 = z) =
          ((M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card : ℝ) / (M.card : ℝ) := by
      rw [RandomizedCost.distributionalError, PMF.errorProb, PMF.toOuterMeasure_apply_toReal]
      trans ∑ xy ∈ M, (1 / (M.card : ℝ)) * (if ¬ p.run xy.1 xy.2 = true then (1 : ℝ) else 0)
      · rw [← Finset.sum_subset (subset_univ M)]
        · refine Finset.sum_congr rfl fun xy hxy => ?_
          have hft : f xy.1 xy.2 = true := hM_true xy hxy
          have hν : (ν xy).toReal = 1 / (M.card : ℝ) := by
            simp [ν, PMF.uniformOfFinset_apply, hxy]
          simp only [Protocol.randomizedCost, Set.mem_ofPred_eq, hft, hν]
          by_cases hpr : p.run xy.1 xy.2 = true <;> simp [hpr]
        · intro xy _ hnot
          have hν : ν xy = 0 := by simp [ν, PMF.uniformOfFinset_apply, hnot]
          simp [hν]
      · rw [← Finset.mul_sum, Finset.sum_boole]
        ring
    rw [herr_eq] at hp_err
    have hMpos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hM_ne
    have hfail : 2 * (M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card ≤ M.card := by
      rw [div_le_iff₀ hMpos] at hp_err
      have h2 : (2 : ℝ) * ((M.filter fun xy => ¬ p.run xy.1 xy.2 = true).card : ℝ) ≤
          (M.card : ℝ) := by linarith
      exact_mod_cast h2
    have hpart := Finset.card_filter_add_card_filter_not (s := M) (fun xy => p.run xy.1 xy.2 = true)
    omega
  -- Markov across columns `y ∈ R`: at least `R.card / 4` columns have `≥ u / 4` accepted entries.
  set u' := u / 4
  set v' := v / 4
  have hu' : 1 ≤ u' := by omega
  have hv' : 1 ≤ v' := by omega
  set G : Finset Y := R.filter fun y => u' ≤ (univ.filter fun x => p.run x y = true).card
  have hG_ge : v' ≤ G.card := by
    have hacc_upper : (M.filter fun xy => p.run xy.1 xy.2 = true).card ≤
        G.card * u + R.card * u' := by
      have hby_col : (M.filter fun xy => p.run xy.1 xy.2 = true).card ≤
          ∑ y ∈ R.attach, ((Sy y.val y.property).filter fun x => p.run x y.val = true).card := by
        have hsub : (M.filter fun xy => p.run xy.1 xy.2 = true) ⊆
            R.attach.biUnion fun y => ((Sy y.val y.property).filter fun x =>
                p.run x y.val = true).map
              ⟨fun x => (x, y.val), fun _ _ h => (Prod.mk.inj h).1⟩ := by
          intro xy hxy
          have hxy' := mem_filter.mp hxy
          rcases mem_biUnion.mp hxy'.1 with ⟨y, hy, hmap⟩
          rcases mem_map.mp hmap with ⟨x, hx, rfl⟩
          exact mem_biUnion.mpr ⟨y, hy, mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, hxy'.2⟩, rfl⟩⟩
        exact (card_le_card hsub).trans
          (card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => by simp))
      have hterm (y : {y // y ∈ R}) :
          ((Sy y.val y.property).filter fun x => p.run x y.val = true).card ≤
            (if y.val ∈ G then u else 0) + u' := by
        by_cases hyG : y.val ∈ G
        · rw [ite_eq_left hyG]
          exact ((card_filter_le _ _).trans (hSy_card y.val y.property).le).trans (Nat.le_add_right
              _ _)
        · rw [ite_eq_right hyG, zero_add]
          have hlt : (univ.filter fun x => p.run x y.val = true).card < u' := by
            have hnot : ¬ u' ≤ (univ.filter fun x => p.run x y.val = true).card := fun h =>
              hyG (mem_filter.mpr ⟨y.property, h⟩)
            omega
          have hle : ((Sy y.val y.property).filter fun x => p.run x y.val = true).card ≤
              (univ.filter fun x => p.run x y.val = true).card :=
            card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
          omega
      calc (M.filter fun xy => p.run xy.1 xy.2 = true).card
          ≤ ∑ y ∈ R.attach,
              ((Sy y.val y.property).filter fun x => p.run x y.val = true).card := hby_col
        _ ≤ ∑ y ∈ R.attach, ((if y.val ∈ G then u else 0) + u') :=
            Finset.sum_le_sum fun y _ => hterm y
        _ = (∑ y ∈ R.attach, if y.val ∈ G then u else 0) + ∑ _y ∈ R.attach, u' :=
            Finset.sum_add_distrib
        _ = (∑ y ∈ R, if y ∈ G then u else 0) + R.card * u' := by
            rw [Finset.sum_attach R (fun y => if y ∈ G then u else 0)]
            simp [card_attach]
        _ = G.card * u + R.card * u' := by
            have hGs : G ⊆ R := filter_subset _ _
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hGs,
              Finset.sum_const, smul_eq_mul]
    rw [hM_card] at hacc_count
    have h4u' : 4 * u' ≤ u := Nat.mul_div_le u 4
    have h2 : R.card * u ≤ 2 * (G.card * u) + 2 * (R.card * u') := by omega
    have h3 : 2 * (R.card * u') ≤ R.card * u / 2 + 1 := by
      have : 4 * (R.card * u') ≤ R.card * u := by
        calc 4 * (R.card * u') = R.card * (4 * u') := by ring
          _ ≤ R.card * u := Nat.mul_le_mul_left _ h4u'
      omega
    have h4 : R.card * u ≤ 4 * G.card * u := by
      have hru : 4 * (R.card * u') ≤ R.card * u := by
        calc 4 * (R.card * u') = R.card * (4 * u') := by ring
          _ ≤ R.card * u := Nat.mul_le_mul_left _ h4u'
      have h4g : 4 * G.card * u = 4 * (G.card * u) := by ring
      omega
    have hRG : R.card ≤ 4 * G.card := Nat.le_of_mul_le_mul_right h4 (by omega)
    have hvg : v ≤ 4 * G.card := hR_ge.trans hRG
    exact Nat.div_le_of_le_mul (by omega)
  have hrich_p :
      v' ≤ (univ.filter fun y => u' ≤ (univ.filter fun x => p.run x y = true).card).card :=
    hG_ge.trans (card_le_card fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2⟩)
  obtain ⟨A, B, -, -, hacc, hA, hB⟩ := richness_lemma_aux p univ univ u' v' hu' hv' hrich_p
  obtain ⟨hpa, hpb⟩ := hbits p hp_supp
  refine ⟨A, B, fun x hx y hy => hzero p hp_supp x y (hacc x hx y hy), ?_, ?_⟩
  · have hu8 : u ≤ 8 * u' := by
      have hdiv := Nat.div_add_mod u 4
      have hmod : u % 4 < 4 := Nat.mod_lt u (by omega)
      change 4 * u' + u % 4 = u at hdiv
      omega
    calc u ≤ 8 * u' := hu8
      _ ≤ 8 * (2 ^ p.aliceBits * A.card) := Nat.mul_le_mul_left 8 hA
      _ ≤ 8 * (2 ^ a * A.card) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpa))
      _ = 8 * 2 ^ a * A.card := by ring
  · have hv8 : v ≤ 8 * v' := by
      have hdiv := Nat.div_add_mod v 4
      have hmod : v % 4 < 4 := Nat.mod_lt v (by omega)
      change 4 * v' + v % 4 = v at hdiv
      omega
    calc v ≤ 8 * v' := hv8
      _ ≤ 8 * (2 ^ (p.aliceBits + p.bobBits) * B.card) := Nat.mul_le_mul_left 8 hB
      _ ≤ 8 * (2 ^ (a + b) * B.card) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega) (Nat.add_le_add hpa hpb)))
      _ = 8 * 2 ^ (a + b) * B.card := by ring

/-! #### Richness Lemma applications: Index, Asymmetric Set Disjointness, and Partial Match -/

/-- The **Index** function on `n` bits: Alice holds `i : Fin n`, Bob holds `y : BitString n`,
output is `y i`. -/
@[expose]
def indexFun (n : ℕ) (i : Fin n) (y : BitString n) : Bool :=
  y i

/-- At least `2 ^ (n - 1)` strings in `BitString n` (`1 ≤ n`) have at least `(n + 1) / 2` `true`
bits (by the bit-flip involution `y ↦ (! ·) ∘ y`). -/
theorem indexFun_isRich {n : ℕ} (hn : 1 ≤ n) :
    IsRich (indexFun n) ((n + 1) / 2) (2 ^ (n - 1)) := by
  set H : Finset (BitString n) := univ.filter fun y => (n + 1) / 2 ≤ #{i : Fin n | y i = true}
  let flip : BitString n → BitString n := fun y i => !y i
  have hflip_invol : ∀ y, flip (flip y) = y := fun y => funext fun i => Bool.not_not (y i)
  have hflip_inj : Function.Injective flip := Function.LeftInverse.injective hflip_invol
  have hcov : (univ : Finset (BitString n)) ⊆ H ∪ H.image flip := by
    intro y _
    by_cases hy : y ∈ H
    · exact mem_union_left _ hy
    · refine mem_union_right _ (mem_image.mpr ⟨flip y, ?_, hflip_invol y⟩)
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnot : ¬ (n + 1) / 2 ≤ #{i : Fin n | y i = true} := fun h =>
        hy (mem_filter.mpr ⟨mem_univ y, h⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => y i = true)
      have hcard_flip : #{i : Fin n | flip y i = true} = #{i : Fin n | ¬ y i = true} :=
        congrArg Finset.card (Finset.filter_congr fun i _ => by simp [flip])
      rw [card_univ, Fintype.card_fin] at hpart
      omega
  have h2H : 2 ^ n ≤ 2 * H.card := by
    calc 2 ^ n = (univ : Finset (BitString n)).card := by simp [BitString]
      _ ≤ (H ∪ H.image flip).card := card_le_card hcov
      _ ≤ H.card + (H.image flip).card := card_union_le _ _
      _ = H.card + H.card := by rw [card_image_of_injective _ hflip_inj]
      _ = 2 * H.card := by omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hpow] at h2H
  exact Nat.le_of_mul_le_mul_left h2H (by omega)

private theorem card_le_of_bitString_fixed_on {n c : ℕ} {B : Finset (BitString n)}
    {U : Finset (Fin n)} {b₀ : Bool}
    (hB : 2 ^ (n - 1) ≤ 2 ^ c * B.card)
    (hfix : ∀ y ∈ B, ∀ i ∈ U, y i = b₀) :
    U.card ≤ c + 1 := by
  classical
  have hB_le : B.card ≤ 2 ^ (n - U.card) := by
    have hinj : Function.Injective (fun y : B => fun i : ↥Uᶜ => y.val i.val) := by
      intro y₁ y₂ heq
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i ∈ U
      · rw [hfix y₁.val y₁.property i hi, hfix y₂.val y₂.property i hi]
      · exact congrFun heq ⟨i, mem_compl.mpr hi⟩
    have hcard_le : Fintype.card B ≤ Fintype.card (↥Uᶜ → Bool) :=
      Fintype.card_le_of_injective _ hinj
    have hcU : Uᶜ.card = n - U.card := by
      have := card_compl_add_card U; rw [Fintype.card_fin] at this; omega
    simpa [Fintype.card_pi, hcU] using hcard_le
  have h1 : 2 ^ (n - 1) ≤ 2 ^ c * 2 ^ (n - U.card) := hB.trans (Nat.mul_le_mul_left _ hB_le)
  rw [← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  have hUn : U.card ≤ n := by simpa using card_le_univ U
  omega

/-- **Asymmetric communication lower bound for Index**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.2,
Theorem 7][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem indexFun_asym_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (p : Protocol (Fin n) (BitString n) Bool) (hp : ∀ i y, p.run i y = indexFun n i y) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  have hrich := indexFun_isRich hn
  obtain ⟨A, B, hacc, hA, hB⟩ :=
    p.richness_lemma (by omega) (Nat.one_le_pow _ 2 (by omega)) hrich hp
  have hA_le_ab : A.card ≤ p.aliceBits + p.bobBits + 1 :=
    card_le_of_bitString_fixed_on hB fun y hy i hi => hacc i hi y hy
  calc n ≤ 2 * ((n + 1) / 2) := by omega
    _ ≤ 2 * (2 ^ p.aliceBits * A.card) := Nat.mul_le_mul_left 2 hA
    _ = 2 ^ (p.aliceBits + 1) * A.card := by rw [pow_succ']; ring
    _ ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := Nat.mul_le_mul_left _ hA_le_ab

/-- **Static cell-probe lower bound for Index**: every `t`-probe `StaticCellProbe` (`0 < S`)
answering `indexFun n` (`1 ≤ n`) satisfies
`n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2)`. -/
theorem indexFun_staticCellProbe_lower_bound {n S w t : ℕ} (hn : 1 ≤ n) (hS : 0 < S)
    (ds : StaticCellProbe (Fin n) (BitString n) Bool S w) (hrun : ds.RunsInProbes t)
    (hds : ∀ i y, ds.eval i y = indexFun n i y) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have hlb := indexFun_asym_lower_bound hn (ds.toProtocol hS t) fun i y =>
    (ds.run_toProtocol hS hrun i y).trans (hds i y)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))

/-- **Asymmetric Set Disjointness**: Alice holds a `k`-element subset `x ⊆ Fin n`, Bob holds a
characteristic vector `y : BitString n`, output is `true` iff `∀ i ∈ x, y i = false`. -/
@[expose]
def asymDisj (n k : ℕ) (x : {s : Finset (Fin n) // s.card = k}) (y : BitString n) : Bool :=
  decide (∀ i ∈ x.val, y i = false)

/-- `asymDisj n k` is `(Nat.choose (n / 2) k, 2 ^ (n - 1))`-rich (`1 ≤ n`). -/
theorem asymDisj_isRich {n k : ℕ} (hn : 1 ≤ n) :
    IsRich (asymDisj n k) (Nat.choose (n / 2) k) (2 ^ (n - 1)) := by
  classical
  -- At least `2 ^ (n - 1)` strings `y` have at least `(n + 1) / 2 ≥ n / 2` zeros.
  have hzeros : 2 ^ (n - 1) ≤ #{y : BitString n | n / 2 ≤ #{i : Fin n | y i = false}} := by
    have hrich := indexFun_isRich hn
    let flip : BitString n → BitString n := fun y i => !y i
    have hbij : #{y : BitString n | (n + 1) / 2 ≤ #{i : Fin n | y i = true}} ≤
        #{y : BitString n | n / 2 ≤ #{i : Fin n | y i = false}} := by
      refine Finset.card_le_card_of_injOn flip ?_ ?_
      · intro y hy
        rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨mem_univ _, ?_⟩
        have hcnt : #{i : Fin n | flip y i = false} = #{i : Fin n | y i = true} := by
          congr 1; ext i; simp [flip]
        rw [hcnt]; omega
      · intro y₁ _ y₂ _ h
        exact funext fun i => by
          have := congrFun h i
          simpa [flip] using this
    exact hrich.trans hbij
  refine hzeros.trans (card_le_card fun y hy => ?_)
  rw [mem_filter] at hy ⊢
  refine ⟨mem_univ y, ?_⟩
  set Z : Finset (Fin n) := univ.filter fun i => y i = false
  have hZ_ge : n / 2 ≤ Z.card := hy.2
  have hbij : (Z.powersetCard k).card ≤
      #{x : {s : Finset (Fin n) // s.card = k} | asymDisj n k x y = true} := by
    have hattach : (Z.powersetCard k).attach.card ≤
        #{x : {s : Finset (Fin n) // s.card = k} | asymDisj n k x y = true} := by
      refine Finset.card_le_card_of_injOn
        (fun s : {t // t ∈ Z.powersetCard k} =>
          (⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩ : {t : Finset (Fin n) // t.card = k}))
        ?_ ?_
      · intro s _
        rw [mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only [asymDisj, decide_eq_true_eq]
        intro i hi
        exact (mem_filter.mp ((Finset.mem_powersetCard.mp s.property).1 hi)).2
      · intro s₁ _ s₂ _ h
        exact Subtype.ext (Subtype.mk.inj h)
    rwa [card_attach] at hattach
  calc Nat.choose (n / 2) k ≤ Nat.choose Z.card k := Nat.choose_le_choose k hZ_ge
    _ = (Z.powersetCard k).card := (Finset.card_powersetCard k Z).symm
    _ ≤ _ := hbij

/-- **Exponential asymmetric communication lower bound for Asymmetric Set Disjointness**
(cf. [Miltersen, Nisan, Safra and Wigderson, Section 3.3,
Theorem 9][MiltersenNisanSafraWigderson1998]):
every deterministic `Protocol` computing `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem asymDisj_asym_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (p : Protocol {s : Finset (Fin n) // s.card = k} (BitString n) Bool)
    (hp : ∀ x y, p.run x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  classical
  have hchoose_pos : 1 ≤ Nat.choose (n / 2) k := Nat.choose_pos hk
  obtain ⟨A, B, hacc, hA, hB⟩ := p.richness_lemma hchoose_pos (Nat.one_le_pow _ 2 (by omega))
    (asymDisj_isRich hn) hp
  set U : Finset (Fin n) := A.biUnion Subtype.val
  -- Every `x ∈ A` is a `k`-subset of `U`, so `A.card ≤ Nat.choose U.card k`.
  have hA_le_choose : A.card ≤ Nat.choose U.card k := by
    rw [← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ ?_
    · intro x hx
      rw [mem_coe, Finset.mem_powersetCard]
      exact ⟨fun i hi => mem_biUnion.mpr ⟨x, hx, hi⟩, x.property⟩
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
  -- Every `y ∈ B` is `false` on all of `U`, so `U.card ≤ p.aliceBits + p.bobBits + 1`.
  have hU_le_ab : U.card ≤ p.aliceBits + p.bobBits + 1 :=
    card_le_of_bitString_fixed_on hB fun y hy i hi => by
      rcases mem_biUnion.mp hi with ⟨x, hxA, hix⟩
      have := hacc x hxA y hy
      simp only [asymDisj, decide_eq_true_eq] at this
      exact this i hix
  -- Convert `Nat.choose (n / 2) k ≤ 2 ^ a * Nat.choose U.card k` to powers via `descFactorial`.
  have hdesc : (n / 2).descFactorial k ≤ 2 ^ p.aliceBits * U.card.descFactorial k := by
    have hmul : k.factorial * Nat.choose (n / 2) k ≤
        k.factorial * (2 ^ p.aliceBits * Nat.choose U.card k) :=
      Nat.mul_le_mul_left _ (hA.trans (Nat.mul_le_mul_left _ hA_le_choose))
    rw [← Nat.descFactorial_eq_factorial_mul_choose,
      show k.factorial * (2 ^ p.aliceBits * Nat.choose U.card k) =
        2 ^ p.aliceBits * (k.factorial * Nat.choose U.card k) by ring,
      ← Nat.descFactorial_eq_factorial_mul_choose] at hmul
    exact hmul
  calc (n / 2 - k) ^ k
      ≤ (n / 2 + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (n / 2).descFactorial k := Nat.pow_sub_le_descFactorial (n / 2) k
    _ ≤ 2 ^ p.aliceBits * U.card.descFactorial k := hdesc
    _ ≤ 2 ^ p.aliceBits * U.card ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow U.card k)
    _ ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le_ab k)

/-- **Static cell-probe lower bound for Asymmetric Set Disjointness**: every `t`-probe
`StaticCellProbe` (`0 < S`) answering `asymDisj n k` (`1 ≤ n`, `k ≤ n / 2`) satisfies
`(n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k`. -/
theorem asymDisj_staticCellProbe_lower_bound {n k S w t : ℕ} (hn : 1 ≤ n) (hk : k ≤ n / 2)
    (hS : 0 < S) (ds : StaticCellProbe {s : Finset (Fin n) // s.card = k} (BitString n) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ x y, ds.eval x y = asymDisj n k x y) :
    (n / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have hlb := asymDisj_asym_lower_bound hn hk (ds.toProtocol hS t) fun x y =>
    (ds.run_toProtocol hS hrun x y).trans (hds x y)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) ha)
    (Nat.pow_le_pow_left (by omega) k))

/-- **Partial Match** on `d` strings of length `m`: Alice holds a query `q : Fin m → Option Bool`
(`none` = wildcard `*`, `some b` = required bit `b`), Bob holds `D : Fin d → BitString m`,
output is `true` iff some string `D j` matches `q` on all non-wildcard coordinates
[Miltersen, Nisan, Safra and Wigderson, Section 2][MiltersenNisanSafraWigderson1998]. -/
@[expose]
def partialMatch (m d : ℕ) (q : Fin m → Option Bool) (D : Fin d → BitString m) : Bool :=
  decide (∃ j : Fin d, ∀ i : Fin m, ∀ b : Bool, q i = some b → D j i = b)

/-- **Asymmetric communication lower bound for Partial Match (disjointness regime)**: for every
`1 ≤ d`, `1 ≤ m`, `k ≤ m / 2`, every `Protocol` computing `partialMatch m d` satisfies
`(m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k`. -/
theorem partialMatch_asym_lower_bound_of_disj {m d k : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2)
    (p : Protocol (Fin m → Option Bool) (Fin d → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ p.aliceBits * (p.aliceBits + p.bobBits + 1) ^ k := by
  let φ : {s : Finset (Fin m) // s.card = k} → (Fin m → Option Bool) :=
    fun x i => if i ∈ x.val then some false else none
  let ψ : BitString m → (Fin d → BitString m) := fun y _ => y
  have hcomp : ∀ x y, (p.comap φ ψ).run x y = asymDisj m k x y := by
    intro x y
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, asymDisj, φ, ψ, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hj⟩ i hi
      exact hj i false (by simp [hi])
    · intro h
      refine ⟨⟨0, hd⟩, fun i b hb => ?_⟩
      by_cases hi : i ∈ x.val
      · simp only [hi, ite_true, Option.some.injEq] at hb
        subst hb
        exact h i hi
      · simp [hi] at hb
  have hlb := asymDisj_asym_lower_bound hm hk (p.comap φ ψ) hcomp
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Asymmetric communication lower bound for Partial Match (index regime)**: for every `1 ≤ n`
and `Nat.clog 2 n + 1 ≤ m`, every `Protocol` computing `partialMatch m n` satisfies
`n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1)`. -/
theorem partialMatch_asym_lower_bound_of_index {m n : ℕ} (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m)
    (p : Protocol (Fin m → Option Bool) (Fin n → BitString m) Bool)
    (hp : ∀ q D, p.run q D = partialMatch m n q D) :
    n ≤ 2 ^ (p.aliceBits + 1) * (p.aliceBits + p.bobBits + 1) := by
  let enc : Fin n → BitString (Nat.clog 2 n) := BitString.indexBits
  have henc_inj : Function.Injective enc := BitString.indexBits_injective
  let φ : Fin n → (Fin m → Option Bool) := fun i k =>
    if h : k.val < Nat.clog 2 n then some (enc i ⟨k.val, h⟩)
    else if k.val = Nat.clog 2 n then some true else none
  let ψ : BitString n → (Fin n → BitString m) := fun y j k =>
    if h : k.val < Nat.clog 2 n then enc j ⟨k.val, h⟩
    else if k.val = Nat.clog 2 n then y j else false
  have hcomp : ∀ i y, (p.comap φ ψ).run i y = indexFun n i y := by
    intro i y
    rw [Protocol.run_comap, hp, Bool.eq_iff_iff]
    simp only [partialMatch, indexFun, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj⟩
      have heq_enc : enc j = enc i := funext fun r => by
        have hr : r.val < m := lt_of_lt_of_le r.isLt (by omega)
        have hstep := hj ⟨r.val, hr⟩ (enc i r) (by simp [φ, r.isLt])
        simpa [ψ, r.isLt] using hstep
      have hji : j = i := henc_inj heq_enc
      subst hji
      have hstep := hj ⟨Nat.clog 2 n, by omega⟩ true (by simp [φ])
      simpa [ψ] using hstep
    · intro hyi
      refine ⟨i, fun k b hb => ?_⟩
      by_cases hlt : k.val < Nat.clog 2 n
      · simp only [φ, hlt, dite_true, Option.some.injEq] at hb
        subst hb; simp [ψ, hlt]
      · by_cases heq : k.val = Nat.clog 2 n
        · simp only [φ, hlt, dite_false] at hb
          simp only [heq, ite_true, Option.some.injEq] at hb
          subst hb; simp [ψ, heq, hyi]
        · simp [φ, hlt, heq] at hb
  have hlb := indexFun_asym_lower_bound hn (p.comap φ ψ) hcomp
  simpa only [Protocol.aliceBits_comap, Protocol.bobBits_comap] using hlb

/-- **Static cell-probe lower bound for Partial Match (disjointness regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_disj {m d k S w t : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ m / 2) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin d → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m d q D) :
    (m / 2 - k) ^ k ≤ 2 ^ (t * Nat.clog 2 S + 1) * (t * Nat.clog 2 S + t * w + 2) ^ k := by
  have hlb := partialMatch_asym_lower_bound_of_disj hm hd hk (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)
  have ha := ds.aliceBits_toProtocol_le hS t
  have hb := ds.bobBits_toProtocol_le hS t
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) ha)
    (Nat.pow_le_pow_left (by omega) k))

/-- **Static cell-probe lower bound for Partial Match (index regime)**. -/
theorem partialMatch_staticCellProbe_lower_bound_of_index {m n S w t : ℕ}
    (hn : 1 ≤ n) (hm : Nat.clog 2 n + 1 ≤ m) (hS : 0 < S)
    (ds : StaticCellProbe (Fin m → Option Bool) (Fin n → BitString m) Bool S w)
    (hrun : ds.RunsInProbes t) (hds : ∀ q D, ds.eval q D = partialMatch m n q D) :
    n ≤ 2 ^ (t * Nat.clog 2 S + 2) * (t * Nat.clog 2 S + t * w + 2) := by
  have hlb := partialMatch_asym_lower_bound_of_index hn hm (ds.toProtocol hS t) fun q D =>
    (ds.run_toProtocol hS hrun q D).trans (hds q D)
  exact hlb.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (by have := ds.aliceBits_toProtocol_le hS t; omega))
    (by have := ds.aliceBits_toProtocol_le hS t; have := ds.bobBits_toProtocol_le hS t; omega))

/-! ### Section 4: MNSW98 Round Elimination Lemma and Predecessor lower bounds -/

/-- Bob's input type in the `k`-fold Alice-prefix selection problem `aliceElimPrefix k f`:
an index `i : Fin k`, a prefix `prev : (j : Fin k) → j < i → X`, and an input `y : Y`. -/
abbrev PrefixBobInput (k : ℕ) (X Y : Type*) : Type _ :=
  (i : Fin k) × ((j : Fin k) → j < i → X) × Y

/-- The `k`-fold Alice-prefix selection problem `f^(k, A)`
[Miltersen, Nisan, Safra and Wigderson, Section 4.1][MiltersenNisanSafraWigderson1998]: Alice holds
`x : Fin k → X`, Bob holds `⟨i, prev, y⟩`, output is `f (x i) y`. -/
@[expose]
def aliceElimPrefix {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (x : Fin k → X) : PrefixBobInput k X Y → Z
  | ⟨i, _, y⟩ => f (x i) y

/-- The `k`-fold Bob-selection problem `f^(k, B)`: Alice holds `(i, x) : Fin k × X`, Bob holds
`y : Fin k → Y`, output is `f x (y i)`. -/
@[expose]
def bobElim {X Y Z : Type*} (k : ℕ) (f : X → Y → Z)
    (axIn : Fin k × X) (y : Fin k → Y) : Z :=
  f axIn.2 (y axIn.1)

/-! #### 4A. Exact deterministic Round Elimination -/

/-- Core pigeonhole lemma for exact deterministic round elimination: any coloring
`send : (Fin k → X) → M` with `Fintype.card M ≤ k` admits a coordinate `i : Fin k`, a prefix
`prev : (j : Fin k) → j < i → X`, a message `m₀ : M`, and a completion `ext : X → (Fin k → X)`
extending `prev` and placing `x` at index `i` such that `∀ x, send (ext x) = m₀`. -/
private theorem exists_universal_prefix {X M : Type*} [Nonempty X] [Fintype M]
    {k : ℕ} (hk : Fintype.card M ≤ k) (send : (Fin k → X) → M) :
    ∃ (i : Fin k) (prev : (j : Fin k) → j < i → X) (m₀ : M) (ext : X → (Fin k → X)),
      (∀ x j (hj : j < i), ext x j = prev j hj) ∧
      (∀ x, ext x i = x) ∧
      (∀ x, send (ext x) = m₀) := by
  classical
  -- Set of messages reachable by extending a length-`r` prefix `p : Fin r → X`.
  let reach (r : ℕ) (hr : r ≤ k) (p : Fin r → X) : Finset M :=
    univ.filter fun m => ∃ full : Fin k → X,
      (∀ j : Fin r, full ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = p j) ∧ send full = m
  by_contra hno
  -- If no universal prefix exists, we build by induction on `r ≤ k` a prefix `p : Fin r → X`
  -- with `(reach r hr p).card + r ≤ Fintype.card M`.
  have hbuild : ∀ (r : ℕ) (hr : r ≤ k), ∃ p : Fin r → X,
      (reach r hr p).card + r ≤ Fintype.card M := by
    intro r
    induction r with
    | zero =>
        intro hr
        refine ⟨Fin.elim0, ?_⟩
        simpa using card_le_univ (reach 0 hr Fin.elim0)
    | succ r ih =>
        intro hr
        obtain ⟨p, hp⟩ := ih (by omega)
        -- Since `reach r` is nonempty (any completion of `p` yields a message), pick `m₀`.
        obtain ⟨x₀⟩ := ‹Nonempty X›
        let full0 : Fin k → X := fun j => if hj : j.val < r then p ⟨j.val, hj⟩ else x₀
        have hm₀_mem : send full0 ∈ reach r (by omega) p := by
          rw [mem_filter]
          exact ⟨mem_univ _, full0, fun j => by simp [full0, j.isLt], rfl⟩
        set m₀ := send full0
        -- By `hno`, `(⟨r, hr⟩, p)` cannot be `m₀`-universal, so some `xBad : X` kills `m₀`.
        have hex_bad : ∃ xBad : X, ∀ full : Fin k → X,
            (∀ j : Fin r, full ⟨j.val, by omega⟩ = p j) →
            full ⟨r, hr⟩ = xBad → send full ≠ m₀ := by
          by_contra hall
          push Not at hall
          choose ext hext using hall
          apply hno
          refine ⟨⟨r, hr⟩, fun j hj => p ⟨j.val, hj⟩, m₀, ext,
            fun x j hj => (hext x).1 ⟨j.val, hj⟩, fun x => (hext x).2.1, fun x => (hext x).2.2⟩
        obtain ⟨xBad, hxBad⟩ := hex_bad
        let p' : Fin (r + 1) → X := fun j => if hj : j.val < r then p ⟨j.val, hj⟩ else xBad
        have hsub : reach (r + 1) hr p' ⊆ (reach r (by omega) p).erase m₀ := by
          intro m hm
          rw [mem_erase]
          rcases (mem_filter.mp hm).2 with ⟨full, hfull, rfl⟩
          have hpref : ∀ j : Fin r, full ⟨j.val, by omega⟩ = p j := fun j => by
            have := hfull ⟨j.val, by omega⟩
            simpa [p', j.isLt] using this
          have hcur : full ⟨r, hr⟩ = xBad := by
            have := hfull ⟨r, Nat.lt_succ_self r⟩
            simpa [p'] using this
          exact ⟨hxBad full hpref hcur, mem_filter.mpr ⟨mem_univ _, full, hpref, rfl⟩⟩
        have hcard_lt : (reach (r + 1) hr p').card < (reach r (by omega) p).card :=
          lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hm₀_mem)
        exact ⟨p', by omega⟩
  obtain ⟨p, hp⟩ := hbuild k le_rfl
  have hnonempty : 1 ≤ (reach k le_rfl p).card :=
    Finset.card_pos.mpr ⟨send p, mem_filter.mpr ⟨mem_univ _, p, fun _ => rfl, rfl⟩⟩
  omega

/-- **Exact deterministic Alice-first Round Elimination**: if `2 ^ a ≤ k` and a `(t + 1)`-round
Alice-first `AsymProto` computes `aliceElimPrefix k f` on every consistent input pair, then there
is a `t`-round Bob-first `AsymProto` computing `f` with zero error. -/
theorem det_round_elim_alice_prefix {X Y Z : Type*} [Nonempty X] {a b t k : ℕ}
    (hk : 2 ^ a ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true)
    (hP : ∀ (x : Fin k → X) (i : Fin k) (y : Y),
      P.run x ⟨i, fun j _ => x j, y⟩ = f (x i) y) :
    ∃ P' : AsymProto X Y Z a b t false, ∀ x y, P'.run x y = f x y := by
  cases P with
  | output z =>
      obtain ⟨x₀⟩ := ‹Nonempty X›
      refine ⟨.output z, fun x y => ?_⟩
      have h0 := hP (fun _ => x) ⟨0, by have := Nat.two_pow_pos a; omega⟩ y
      simpa using h0
  | alice send next =>
      have hcard : Fintype.card (BitString a) ≤ k := by simpa [BitString] using hk
      obtain ⟨i, prev, m₀, ext, hprev, hi, hsend⟩ := exists_universal_prefix hcard send
      refine ⟨(next m₀).comap ext (fun y => ⟨i, prev, y⟩), fun x y => ?_⟩
      rw [AsymProto.run_comap]
      have hfull := hP (ext x) i y
      have hpref_eq : (fun j (_ : j < i) => ext x j) = prev :=
        funext fun j => funext fun hj => hprev x j hj
      rw [AsymProto.run_alice, hsend x, hpref_eq, hi x] at hfull
      exact hfull

/-- **Exact deterministic Bob-first Round Elimination**: if `2 ^ b ≤ k` and a `(t + 1)`-round
Bob-first `AsymProto` computes `bobElim k f`, then there is a `t`-round Alice-first `AsymProto`
computing `f` with zero error. -/
theorem det_round_elim_bob {X Y Z : Type*} [Nonempty Y] {a b t k : ℕ}
    (hk : 2 ^ b ≤ k) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false)
    (hP : ∀ (i : Fin k) (x : X) (y : Fin k → Y), P.run (i, x) y = f x (y i)) :
    ∃ P' : AsymProto X Y Z a b t true, ∀ x y, P'.run x y = f x y := by
  cases P with
  | output z =>
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      refine ⟨.output z, fun x y => ?_⟩
      have h0 := hP ⟨0, by have := Nat.two_pow_pos b; omega⟩ x (fun _ => y)
      simpa using h0
  | bob send next =>
      have hcard : Fintype.card (BitString b) ≤ k := by simpa [BitString] using hk
      obtain ⟨i, -, m₀, ext, -, hi, hsend⟩ := exists_universal_prefix hcard send
      refine ⟨(next m₀).comap (fun x => (i, x)) ext, fun x y => ?_⟩
      rw [AsymProto.run_comap]
      have hfull := hP i x (ext y)
      rw [AsymProto.run_bob, hsend y, hi y] at hfull
      exact hfull

/-! #### 4B. Information-theoretic distributional Round Elimination -/

/-- Conditional distribution of `Y` given `X = x` for a joint distribution `ν : PMF (X × Y)`,
defaulting to `ν.map Prod.snd` when `x` has zero marginal probability. -/
private noncomputable def condSnd {X Y : Type*} (ν : PMF (X × Y)) (x : X) : PMF Y :=
  open Classical in
  if hx : x ∈ (ν.map Prod.fst).support then
    (ν.filter {xy | xy.1 = x} (by
      rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨xy, hsupp, rfl⟩
      exact ⟨xy, rfl, hsupp⟩)).map Prod.snd
  else
    ν.map Prod.snd

private theorem bind_condSnd {X Y : Type*} (ν : PMF (X × Y)) :
    (ν.map Prod.fst).bind (fun x => (condSnd ν x).map (x, ·)) = ν := by
  classical
  ext ⟨x, y⟩
  rw [PMF.bind_apply]
  have hterm : ∀ x' : X, (ν.map Prod.fst) x' * ((condSnd ν x').map (x', ·)) (x, y) =
      if x' = x then ν (x, y) else 0 := by
    intro x'
    by_cases hxx : x' = x
    · subst hxx
      rw [ite_eq_left rfl]
      by_cases hx : x' ∈ (ν.map Prod.fst).support
      · have hfilt_ne : ∃ xy ∈ {xy : X × Y | xy.1 = x'}, xy ∈ ν.support := by
          rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨xy, hsupp, rfl⟩
          exact ⟨xy, rfl, hsupp⟩
        have hcond : condSnd ν x' = (ν.filter {xy | xy.1 = x'} hfilt_ne).map Prod.snd := by
          dsimp only [condSnd]
          rw [dite_eq_left hx]
        rw [hcond, PMF.map_comp]
        have hmap_val : ((ν.filter {xy | xy.1 = x'} hfilt_ne).map
            ((x', ·) ∘ Prod.snd)) (x', y) =
            (ν.filter {xy | xy.1 = x'} hfilt_ne) (x', y) := by
          rw [PMF.map_apply, tsum_eq_single (x', y)]
          · simp
          · rintro ⟨a, b⟩ hne
            by_cases h1 : (x', y) = (x', b)
            · have hb : b = y := (Prod.mk.inj h1).2.symm
              have ha : a ≠ x' := fun ha => hne (Prod.ext ha hb)
              have h0 : (ν.filter {xy | xy.1 = x'} hfilt_ne) (a, b) = 0 := by
                rw [PMF.filter_apply]; simp [ha]
              simp [h0]
            · simp [h1]
        have hmeas : (∑' a' : X × Y, ({xy : X × Y | xy.1 = x'}.indicator ⇑ν) a') =
            (ν.map Prod.fst) x' := by
          rw [PMF.map_apply]
          exact tsum_congr fun xy => by by_cases h : xy.1 = x' <;> simp [h, Ne.symm]
        rw [hmap_val, PMF.filter_apply, Set.indicator_of_mem (rfl : (x', y).1 = x'), hmeas]
        have hne0 : (ν.map Prod.fst) x' ≠ 0 := (PMF.mem_support_iff _ _).mp hx
        rw [mul_comm (ν (x', y)), ← mul_assoc, ENNReal.mul_inv_cancel hne0 (PMF.apply_ne_top _ _),
          one_mul]
      · have h0 : (ν.map Prod.fst) x' = 0 := by
          by_contra hne
          exact hx ((PMF.mem_support_iff _ _).mpr hne)
        have hν0 : ν (x', y) = 0 := by
          by_contra hne
          have hmem : x' ∈ (ν.map Prod.fst).support :=
            (PMF.mem_support_map_iff _ _ _).mpr ⟨(x', y), (PMF.mem_support_iff _ _).mpr hne, rfl⟩
          exact hx hmem
        simp [h0, hν0]
    · rw [ite_eq_right hxx]
      have h0 : ((condSnd ν x').map (x', ·)) (x, y) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro y'
        have hne : (x, y) ≠ (x', y') := fun h => hxx (Prod.mk.inj h).1.symm
        simp [hne]
      simp [h0]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- The `k`-fold Alice-prefix selection distribution `aliceElimDist k ν`: draw `x ~ (ν.map fst)^k`
independently, draw `i ~ Unif(Fin k)`, draw `y ~ condSnd ν (x i)`, and output
`(x, ⟨i, fun j _ => x j, y⟩)`. -/
noncomputable def aliceElimDist {X Y : Type*} [Fintype X]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k → X) × PrefixBobInput k X Y) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.fst).bind fun x =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (condSnd ν (x i)).map fun y => (x, ⟨i, fun j _ => x j, y⟩)

/-- The `k`-fold Bob-selection distribution `bobElimDist k ν`: draw `y ~ (ν.map snd)^k`
independently, draw `i ~ Unif(Fin k)`, draw `x ~ condSnd (ν.map Prod.swap) (y i)`, and output
`((i, x), y)`. -/
noncomputable def bobElimDist {X Y : Type*} [Fintype Y]
    (k : ℕ) (hk : 0 < k) (ν : PMF (X × Y)) :
    PMF ((Fin k × X) × (Fin k → Y)) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (PMF.pi fun _ : Fin k => ν.map Prod.snd).bind fun y =>
    (PMF.uniformOfFintype (Fin k)).bind fun i =>
      (condSnd (ν.map Prod.swap) (y i)).map fun x => ((i, x), y)

/-- Strict prefix `(x_0, ..., x_{i-1})` of a `k`-tuple `x : Fin k → X`. -/
private def prefOf {X : Type*} {k : ℕ} (i : Fin k) (x : Fin k → X) :
    (j : Fin k) → j < i → X := fun j _ => x j

/-- Conditional distribution of coordinate `i` under `P0 = μ^k` given
`(send x = m, prefOf i x = prev)` (defaulting to `μ` on zero-probability fibers). -/
private noncomputable def condCoord {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a)
    (m : BitString a) (i : Fin k) (prev : (j : Fin k) → j < i → X) : PMF X :=
  open Classical in
  let P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  if h : ∃ x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev}, x ∈ P0.support then
    (P0.filter {x | send x = m ∧ prefOf i x = prev} h).map fun x => x i
  else μ

/-- Fiberwise sum collapse over `(send x, prefOf i x)`. -/
private theorem sum_filter_send_prefOf {X : Type*} [Fintype X] {k a : ℕ}
    (send : (Fin k → X) → BitString a) (i : Fin k)
    [∀ m prev, DecidablePred fun x : Fin k → X => send x = m ∧ prefOf i x = prev]
    (g : BitString a → ((j : Fin k) → j < i → X) → (Fin k → X) → ℝ) :
    ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
      ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev), g m prev x =
    ∑ x : Fin k → X, g (send x) (prefOf i x) x := by
  classical
  rw [← Fintype.sum_prod_type']
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → X)))
    (t := (univ : Finset (BitString a × ((j : Fin k) → j < i → X))))
    (g := fun x => (send x, prefOf i x))
    (f := fun x => g (send x) (prefOf i x) x) (fun _ _ => mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun mp _ => ?_
  refine Finset.sum_congr (by ext x; simp [Prod.ext_iff]) fun x hx => ?_
  have hpair := Prod.mk.inj (mem_filter.mp hx).2
  rw [hpair.1, hpair.2]

/-- Pointwise KL chain-rule telescoping along coordinates `0, ..., k - 1` for
`x ∈ (μ^k).support`. -/
private theorem kl_chain_rule_telescope {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a) (x : Fin k → X)
    (hx : x ∈ (PMF.pi fun _ : Fin k => μ).support) :
    ∑ i : Fin k, Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal /
        (μ (x i)).toReal) =
      Real.log (1 /
        ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x' | send x' = send x}).toReal) := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  set m := send x
  let pMass (r : ℕ) (hr : r ≤ k) : ℝ :=
    (P0.toOuterMeasure {x' : Fin k → X | send x' = m ∧
      ∀ j : Fin r,
        x' ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = x ⟨j.val, lt_of_lt_of_le j.isLt hr⟩}).toReal
  have hpMass_pos : ∀ (r : ℕ) (hr : r ≤ k), 0 < pMass r hr := fun r hr =>
    (PMF.toOuterMeasure_toReal_pos_iff P0 _).mpr ⟨x, ⟨rfl, fun _ => rfl⟩, hx⟩
  have hcond_ratio (i : Fin k) :
      (condCoord μ send m i (prefOf i x) (x i)).toReal =
        pMass (i.val + 1) i.isLt / pMass i.val i.isLt.le := by
    have hex : ∃ x' ∈ {x' : Fin k → X | send x' = m ∧ prefOf i x' = prefOf i x},
        x' ∈ P0.support := ⟨x, ⟨rfl, rfl⟩, hx⟩
    have hcond : condCoord μ send m i (prefOf i x) =
        (P0.filter {x' | send x' = m ∧ prefOf i x' = prefOf i x} hex).map (fun x' => x' i) := by
      simp only [condCoord, P0]
      exact dite_eq_left hex
    have hset_eq : {x' : Fin k → X | send x' = m ∧ prefOf i x' = prefOf i x} =
        {x' : Fin k → X | send x' = m ∧
          ∀ j : Fin i.val, x' ⟨j.val, lt_of_lt_of_le j.isLt i.isLt.le⟩ =
            x ⟨j.val, lt_of_lt_of_le j.isLt i.isLt.le⟩} := by
      ext x'
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hm', hpre⟩
        exact ⟨hm', fun j =>
          congrFun (congrFun hpre ⟨j.val, lt_of_lt_of_le j.isLt i.isLt.le⟩) j.isLt⟩
      · rintro ⟨hm', hpre⟩
        exact ⟨hm', funext fun j => funext fun hj => hpre ⟨j.val, hj⟩⟩
    have hnum_eq :
        (P0.toOuterMeasure
          {x' : Fin k → X | (send x' = m ∧ prefOf i x' = prefOf i x) ∧ x' i = x i}).toReal =
        pMass (i.val + 1) i.isLt := by
      congr 2
      ext x'
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hm', hpre⟩, hxi⟩
        refine ⟨hm', fun j => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp j.isLt with hlt | heq
        · exact congrFun (congrFun hpre ⟨j.val, lt_trans hlt i.isLt⟩) hlt
        · have hfin : (⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩ : Fin k) = i := Fin.ext heq
          rw [hfin]; exact hxi
      · rintro ⟨hm', hpre⟩
        refine ⟨⟨hm', funext fun j => funext fun hj => hpre ⟨j.val, Nat.lt_succ_of_lt hj⟩⟩, ?_⟩
        exact hpre ⟨i.val, Nat.lt_succ_self i.val⟩
    rw [hcond, PMF.map_apply_toReal]
    have hsum_filt :
        (∑ x' : Fin k → X, if x i = x' i then
          ((P0.filter {x' | send x' = m ∧ prefOf i x' = prefOf i x} hex) x').toReal else 0) =
        (P0.toOuterMeasure {x' | (send x' = m ∧ prefOf i x' = prefOf i x) ∧ x' i = x i}).toReal /
          (P0.toOuterMeasure {x' | send x' = m ∧ prefOf i x' = prefOf i x}).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [PMF.filter_apply_toReal]
      by_cases hxi : x' i = x i
      · by_cases h1 : send x' = m ∧ prefOf i x' = prefOf i x <;> simp [hxi, h1]
      · simp [hxi, Ne.symm hxi]
    rw [hsum_filt, hnum_eq, hset_eq]
  have hμ_pos (i : Fin k) : 0 < (μ (x i)).toReal := by
    have hmem : x i ∈ μ.support := (PMF.mem_support_pi_iff (fun _ : Fin k => μ) x).mp hx i
    exact ENNReal.toReal_pos ((PMF.mem_support_iff μ _).mp hmem) (PMF.apply_ne_top μ _)
  have hterm_log (i : Fin k) :
      Real.log ((condCoord μ send m i (prefOf i x) (x i)).toReal / (μ (x i)).toReal) =
        (Real.log (pMass (i.val + 1) i.isLt) - Real.log (pMass i.val i.isLt.le)) -
          Real.log (μ (x i)).toReal := by
    rw [hcond_ratio i,
      Real.log_div (div_pos (hpMass_pos (i.val + 1) i.isLt) (hpMass_pos i.val i.isLt.le)).ne'
        (hμ_pos i).ne',
      Real.log_div (hpMass_pos (i.val + 1) i.isLt).ne' (hpMass_pos i.val i.isLt.le).ne']
  simp_rw [hterm_log]
  rw [Finset.sum_sub_distrib]
  have htele : ∀ (r : ℕ) (hr : r ≤ k),
      ∑ i : Fin r, (Real.log (pMass (i.val + 1) (lt_of_lt_of_le i.isLt hr)) -
        Real.log (pMass i.val (le_trans i.isLt.le hr))) =
      Real.log (pMass r hr) - Real.log (pMass 0 (Nat.zero_le k)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
  have hprod_μ : ∑ i : Fin k, Real.log (μ (x i)).toReal = Real.log (P0 x).toReal := by
    rw [show (P0 x).toReal = ∏ i : Fin k, (μ (x i)).toReal by
          simp [P0, PMF.pi_apply, ENNReal.toReal_prod]]
    exact (Real.log_prod fun i _ => (hμ_pos i).ne').symm
  have hpMass_k : pMass k le_rfl = (P0 x).toReal := by
    have hset : {x' : Fin k → X | send x' = m ∧ ∀ j : Fin k, x' j = x j} = {x} := by
      ext x'
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => funext h, fun h => by subst h; exact ⟨rfl, fun _ => rfl⟩⟩
    simp [pMass, hset]
  have hpMass_0 : pMass 0 (Nat.zero_le k) = (P0.toOuterMeasure {x' | send x' = m}).toReal := by
    dsimp only [pMass]; congr 2; ext x'; simp
  rw [htele k le_rfl, hprod_μ, hpMass_k, hpMass_0, Real.log_div one_ne_zero
    (hpMass_0 ▸ hpMass_pos 0 (Nat.zero_le k)).ne', Real.log_one]
  ring

/-- The Shannon entropy (in nats) of any `a`-bit message distribution is at most `a * log 2`. -/
private theorem entropy_map_bitString_le {α : Type*} [Finite α] {a : ℕ}
    (P0 : PMF α) (send : α → BitString a) :
    ∑ m : BitString a,
      (P0.toOuterMeasure {x' | send x' = m}).toReal *
        Real.log (1 / (P0.toOuterMeasure {x' | send x' = m}).toReal) ≤
      (a : ℝ) * Real.log 2 := by
  classical
  let _ := Fintype.ofFinite α
  let Q : PMF (BitString a) := P0.map send
  have hQm (m : BitString a) : (Q m).toReal = (P0.toOuterMeasure {x' | send x' = m}).toReal := by
    rw [PMF.map_apply_toReal, PMF.toOuterMeasure_apply_toReal]
    exact Finset.sum_congr rfl fun x _ => by simp [eq_comm]
  let U : PMF (BitString a) := PMF.uniformOfFintype (BitString a)
  have hgibbs := PMF.sum_mul_log_div_nonneg (p := Q) (q := U) fun m _ => by simp [U]
  have hUval (m : BitString a) : (U m).toReal = 1 / ((2 : ℝ) ^ a) := by
    simp [U, PMF.uniformOfFintype_apply, BitString]
  have hpt (m : BitString a) :
      (Q m).toReal * Real.log ((Q m).toReal / (U m).toReal) =
        (Q m).toReal * ((a : ℝ) * Real.log 2) - (Q m).toReal * Real.log (1 / (Q m).toReal) := by
    by_cases h0 : (Q m).toReal = 0
    · simp [h0]
    · have hpos : 0 < (Q m).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hdiv_eq : (Q m).toReal / (1 / (2 : ℝ) ^ a) = (Q m).toReal * (2 : ℝ) ^ a := by field_simp
      rw [hUval m, hdiv_eq, Real.log_mul hpos.ne' (by positivity), Real.log_pow,
        Real.log_div one_ne_zero hpos.ne', Real.log_one]
      ring
  have hsum_gibbs :
      0 ≤ (a : ℝ) * Real.log 2 - ∑ m : BitString a, (Q m).toReal * Real.log (1 / (Q m).toReal) := by
    calc 0 ≤ ∑ m : BitString a, (Q m).toReal * Real.log ((Q m).toReal / (U m).toReal) := hgibbs
      _ = ∑ m : BitString a, ((Q m).toReal * ((a : ℝ) * Real.log 2) -
            (Q m).toReal * Real.log (1 / (Q m).toReal)) := Finset.sum_congr rfl fun m _ => hpt m
      _ = (∑ m : BitString a, (Q m).toReal) * ((a : ℝ) * Real.log 2) -
            ∑ m : BitString a, (Q m).toReal * Real.log (1 / (Q m).toReal) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (a : ℝ) * Real.log 2 -
            ∑ m : BitString a, (Q m).toReal * Real.log (1 / (Q m).toReal) := by
          rw [PMF.sum_toReal, one_mul]
  simp_rw [← hQm]
  linarith

/-- **KL chain rule for conditioning an i.i.d. law `pi (fun _ : Fin k => μ)` on a single message
`send : (Fin k → X) → M` (`|M| ≤ 2 ^ a`)**: for every message `m` with `q_m = Pr[send x = m] > 0`,
letting `Q_m` be `(pi μ).filter {send x = m}` and `Q_m(X_i | x_{< i})` be the conditional law of
coordinate `i` given prefix `x_{< i}`, the average squared statistical distance from `μ` satisfies
`∑ i, ∑ m, q_m * ∑ prev, Q_m(prev) * dist (Q_m(X_i | prev)) μ ^ 2 ≤ a * Real.log 2 / 2`. -/
private theorem kl_chain_rule_dist_sq_le {X : Type*} [Fintype X] {k a : ℕ}
    (μ : PMF X) (send : (Fin k → X) → BitString a) :
    ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ ^ 2 ≤
      (a : ℝ) * Real.log 2 / 2 := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  have hpinsker (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
      2 * (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ ^ 2 ≤
      ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
        (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) := by
    by_cases h : ∃ x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev}, x ∈ P0.support
    · have hcond : condCoord μ send m i prev =
          (P0.filter {x | send x = m ∧ prefOf i x = prev} h).map (fun x => x i) := by
        simp only [condCoord, P0]; exact dite_eq_left h
      set w := (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal
      have hw : 0 < w := (PMF.toOuterMeasure_toReal_pos_iff P0 _).mpr h
      have hsupp : (condCoord μ send m i prev).support ⊆ μ.support := by
        rw [hcond]
        intro u hu
        rcases (PMF.mem_support_map_iff _ _ _).mp hu with ⟨x, hx, rfl⟩
        exact (PMF.mem_support_pi_iff (fun _ : Fin k => μ) x).mp
          ((PMF.mem_support_filter_iff h).mp hx).2 i
      have hmul := mul_le_mul_of_nonneg_left (PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp) hw.le
      have hrhs_eq :
          w * ∑ u : X, (condCoord μ send m i prev u).toReal *
            Real.log ((condCoord μ send m i prev u).toReal / (μ u).toReal) =
          ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
            (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal /
              (μ (x i)).toReal) := by
        have hmap_sum :
            ∑ u : X, (condCoord μ send m i prev u).toReal *
              Real.log ((condCoord μ send m i prev u).toReal / (μ u).toReal) =
            ∑ x : Fin k → X, ((P0.filter {x | send x = m ∧ prefOf i x = prev} h) x).toReal *
              Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) := by
          simpa only [← hcond] using PMF.sum_map_mul
            (P0.filter {x | send x = m ∧ prefOf i x = prev} h) (fun x => x i)
            (fun u => Real.log ((condCoord μ send m i prev u).toReal / (μ u).toReal))
        rw [hmap_sum, Finset.mul_sum, ← Finset.sum_subset (subset_univ
          (univ.filter fun x : Fin k → X => send x = m ∧ prefOf i x = prev))]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev} := (mem_filter.mp hx).2
          rw [PMF.filter_apply_toReal, ite_eq_left hx', ← mul_assoc, mul_div_cancel₀ _ hw.ne']
        · intro x _ hnot
          have hx' : x ∉ {x : Fin k → X | send x = m ∧ prefOf i x = prev} := fun hmem =>
            hnot (mem_filter.mpr ⟨mem_univ x, hmem⟩)
          simp [hx']
      change 2 * w * dist (condCoord μ send m i prev) μ ^ 2 ≤ _
      linarith
    · have hw0 : (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal = 0 := by
        by_contra hne
        exact h ((PMF.toOuterMeasure_toReal_pos_iff P0 _).mp
          (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))
      have hsum0 : ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal /
            (μ (x i)).toReal) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx0 : P0 x = 0 := by
            by_contra hne
            exact h ⟨x, (mem_filter.mp hx).2, (PMF.mem_support_iff P0 x).mpr hne⟩
          simp [hx0]
      rw [hw0, hsum0]; norm_num
  have h1 :
      2 * (∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
          dist (condCoord μ send m i prev) μ ^ 2) ≤
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal /
            (μ (x i)).toReal) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ =>
      Finset.sum_le_sum fun prev _ => by simpa [mul_assoc] using hpinsker i m prev
  have h2 :
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
          (P0 x).toReal * Real.log ((condCoord μ send m i prev (x i)).toReal / (μ (x i)).toReal) =
      ∑ x : Fin k → X, (P0 x).toReal *
        ∑ i : Fin k, Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal /
          (μ (x i)).toReal) := by
    simp_rw [sum_filter_send_prefOf]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
  have h3 :
      ∑ x : Fin k → X, (P0 x).toReal *
        ∑ i : Fin k, Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal /
          (μ (x i)).toReal) =
      ∑ m : BitString a, (P0.toOuterMeasure {x' | send x' = m}).toReal *
        Real.log (1 / (P0.toOuterMeasure {x' | send x' = m}).toReal) := by
    have hpt : ∀ x : Fin k → X, (P0 x).toReal *
        ∑ i : Fin k, Real.log ((condCoord μ send (send x) i (prefOf i x) (x i)).toReal /
          (μ (x i)).toReal) =
        (P0 x).toReal * Real.log (1 / (P0.toOuterMeasure {x' | send x' = send x}).toReal) := by
      intro x
      by_cases hx : x ∈ P0.support
      · rw [kl_chain_rule_telescope μ send x hx]
      · have h0 : P0 x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [h0]
    simp_rw [hpt]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → X)))
      (t := (univ : Finset (BitString a))) (g := send)
      (f := fun x => (P0 x).toReal *
        Real.log (1 / (P0.toOuterMeasure {x' | send x' = send x}).toReal)) (fun _ _ => mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∑ x ∈ univ.filter (fun x => send x = m),
        (P0 x).toReal * Real.log (1 / (P0.toOuterMeasure {x' | send x' = send x}).toReal) =
        (∑ x ∈ univ.filter (fun x => send x = m), (P0 x).toReal) *
          Real.log (1 / (P0.toOuterMeasure {x' | send x' = m}).toReal) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [hcongr, PMF.toOuterMeasure_apply_toReal]
    congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by simp
  have hent := entropy_map_bitString_le P0 send
  linarith

/-- Under `aliceElimDist k hk ν`, the marginal distribution of the target pair `(x i, y)` is `ν`. -/
private theorem aliceElimDist_map_target_eq {X Y : Type*} [Fintype X]
    {k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) :
    (aliceElimDist k hk ν).map (fun p => (p.1 p.2.1, p.2.2.2)) = ν := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  unfold aliceElimDist
  rw [PMF.map_bind]
  have h1 : (PMF.pi fun _ : Fin k => ν.map Prod.fst).bind
      (fun x => ((PMF.uniformOfFintype (Fin k)).bind fun i =>
        (condSnd ν (x i)).map fun y =>
          (x, (⟨i, fun j _ => x j, y⟩ : PrefixBobInput k X Y))).map
          fun p : (Fin k → X) × PrefixBobInput k X Y => (p.1 p.2.1, p.2.2.2)) =
      (PMF.uniformOfFintype (Fin k)).bind fun i =>
        ((PMF.pi fun _ : Fin k => ν.map Prod.fst).map fun x => x i).bind fun u =>
          (condSnd ν u).map (u, ·) := by
    simp_rw [PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun i => ?_)
    rw [PMF.bind_map]; rfl
  rw [h1]
  have hmarg (i : Fin k) :
      (PMF.pi fun _ : Fin k => ν.map Prod.fst).map (fun x => x i) = ν.map Prod.fst :=
    PMF.pi_map_eval (fun _ : Fin k => ν.map Prod.fst) i
  simp_rw [hmarg, bind_condSnd]
  exact PMF.bind_const _ _

/-- Total weight over `(i, m, prev)` equals `k` and weighted TV distance sum is at most
`k * √(a * log 2 / (2 * k))` by Cauchy–Schwarz and `kl_chain_rule_dist_sq_le`. -/
private theorem dist_round_elim_tv_sum_le {X : Type*} [Fintype X] {k a : ℕ} (hk : 0 < k)
    (μ : PMF X) (send : (Fin k → X) → BitString a) :
    (∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal =
      (k : ℝ)) ∧
    (∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
      ((PMF.pi fun _ : Fin k => μ).toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
        dist (condCoord μ send m i prev) μ ≤
      (k : ℝ) * Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) := by
  classical
  set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
  have htotal_w :
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal = (k : ℝ) := by
    have hinner (i : Fin k) :
        ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
          (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal = 1 := by
      have hterm (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal =
            ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
              (P0 x).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by simp
      simp_rw [hterm]
      rw [sum_filter_send_prefOf send i fun _ _ x => (P0 x).toReal, PMF.sum_toReal]
    rw [Finset.sum_congr rfl fun i _ => hinner i]; simp
  refine ⟨htotal_w, ?_⟩
  let idx := Σ i : Fin k, BitString a × ((j : Fin k) → j < i → X)
  let wF (q : idx) : ℝ :=
    (P0.toOuterMeasure {x | send x = q.2.1 ∧ prefOf q.1 x = q.2.2}).toReal
  let dF (q : idx) : ℝ := dist (condCoord μ send q.2.1 q.1 q.2.2) μ
  have hsum_w : ∑ q : idx, wF q = (k : ℝ) := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]; exact htotal_w
  have hsum_sq : ∑ q : idx, wF q * dF q ^ 2 ≤ (a : ℝ) * Real.log 2 / 2 := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
    exact kl_chain_rule_dist_sq_le (k := k) μ send
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset idx)
    (r := fun q => wF q * dF q) (f := wF) (g := fun q => wF q * dF q ^ 2)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    (fun _ _ => by ring_nf; rfl)
  rw [hsum_w] at hcs
  have hsq_le : (∑ q : idx, wF q * dF q) ^ 2 ≤
      ((k : ℝ) * Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have harg_nn : 0 ≤ (a : ℝ) * Real.log 2 / (2 * (k : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg a) (Real.log_nonneg (by norm_num))) (by positivity)
    rw [mul_pow, Real.sq_sqrt harg_nn]
    calc (∑ q : idx, wF q * dF q) ^ 2
        ≤ (k : ℝ) * ∑ q : idx, wF q * dF q ^ 2 := hcs
      _ ≤ (k : ℝ) * ((a : ℝ) * Real.log 2 / 2) := mul_le_mul_of_nonneg_left hsum_sq hk_pos.le
      _ = (k : ℝ) ^ 2 * ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by field_simp [hk_pos.ne']
  have hflat :
      ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
        (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
          dist (condCoord μ send m i prev) μ =
      ∑ q : idx, wF q * dF q := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]; rfl
  rw [hflat]
  nlinarith [Finset.sum_nonneg (s := (univ : Finset idx)) (f := fun q => wF q * dF q)
      fun q _ => mul_nonneg ENNReal.toReal_nonneg dist_nonneg,
    mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))))]

/-- **Distributional Round Elimination Lemma (Alice speaks first)**
([Sen and Venkatesh, Section 4.1, Lemma 4][SenVenkatesh2008], strengthening
[Miltersen, Nisan, Safra and Wigderson, Section 4.1, Lemma 11][MiltersenNisanSafraWigderson1998]):
if a `(t + 1)`-round Alice-first `[a, b]`-bit protocol `P` solves `aliceElimPrefix k f` with
distributional error at most `ε` under `aliceElimDist k hk ν`, then there exists a deterministic
`t`-round Bob-first `[a, b]`-bit protocol `P'` solving `f` with distributional error at most
`ε + √(a * Real.log 2 / (2 * k))` under `ν`. -/
theorem dist_round_elim_alice_prefix {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true) {ε : ℝ}
    (hP : P.distError (aliceElimDist k hk ν) (aliceElimPrefix k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t false,
      P'.distError ν f ≤ ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  cases P with
  | output z =>
      refine ⟨.output z, ?_⟩
      have heq : (AsymProto.output z : AsymProto X Y Z a b t false).distError ν f =
          (AsymProto.output z :
            AsymProto (Fin k → X) (PrefixBobInput k X Y) Z a b (t + 1) true).distError
            (aliceElimDist k hk ν) (aliceElimPrefix k f) := by
        simp only [AsymProto.distError, AsymProto.run_output, aliceElimPrefix]
        have h := PMF.sum_map_mul (aliceElimDist k hk ν) (fun p => (p.1 p.2.1, p.2.2.2))
          (fun xy => if z = f xy.1 xy.2 then (0 : ℝ) else 1)
        rwa [aliceElimDist_map_target_eq hk ν] at h
      rw [heq]
      exact hP.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  | alice send next =>
      set μ : PMF X := ν.map Prod.fst
      set P0 : PMF (Fin k → X) := PMF.pi fun _ : Fin k => μ
      let errOf (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X)
          (full : Fin k → X) (u : X) : ℝ :=
        ∑ y : Y, (condSnd ν u y).toReal *
          if (next m).run full ⟨i, prev, y⟩ = f u y then 0 else 1
      have hbest_full (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) (u : X) :
          ∃ full : Fin k → X, ∀ full' : Fin k → X,
            errOf i m prev full u ≤ errOf i m prev full' u := by
        obtain ⟨u₀, _⟩ := μ.support_nonempty
        obtain ⟨full, _, hmin⟩ := Finset.exists_min_image univ
          (fun full => errOf i m prev full u) ⟨fun _ => u₀, mem_univ _⟩
        exact ⟨full, fun full' => hmin full' (mem_univ full')⟩
      choose bestFull hbestFull using hbest_full
      let P' (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          AsymProto X Y Z a b t false :=
        (next m).comap (bestFull i m prev) (fun y => ⟨i, prev, y⟩)
      have hP'_err (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          (P' i m prev).distError ν f =
            ∑ u : X, (μ u).toReal * errOf i m prev (bestFull i m prev u) u := by
        rw [AsymProto.distError, ← bind_condSnd ν, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hrow (y : Y) :
            ((μ.bind fun x => (condSnd ν x).map (x, ·)) (u, y)).toReal =
              (μ u).toReal * (condSnd ν u y).toReal := by
          rw [PMF.bind_apply, tsum_eq_single u]
          · have hmap_val : ((condSnd ν u).map (u, ·)) (u, y) = condSnd ν u y := by
              rw [PMF.map_apply, tsum_eq_single y]
              · simp
              · intro y' hy'; simp [hy'.symm]
            rw [hmap_val, ENNReal.toReal_mul]
          · intro u' hu'
            have h0 : ((condSnd ν u').map (u', ·)) (u, y) = 0 := by
              rw [PMF.map_apply, tsum_fintype]
              exact Finset.sum_eq_zero fun y' _ => by simp [hu'.symm]
            simp [h0]
        simp only [errOf, Finset.mul_sum, P', AsymProto.run_comap]
        refine Finset.sum_congr rfl fun y _ => ?_
        change ((μ.bind fun x => (condSnd ν x).map (x, ·)) (u, y)).toReal * _ = _
        rw [hrow y, mul_assoc]
      have hshift_err (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          (P' i m prev).distError ν f ≤
            (∑ u : X, (condCoord μ send m i prev u).toReal *
              errOf i m prev (bestFull i m prev u) u) +
            dist (condCoord μ send m i prev) μ := by
        rw [hP'_err]
        let sc : X → ℝ := fun u => errOf i m prev (bestFull i m prev u) u - 1 / 2
        have hsc : ∀ u, |sc u| ≤ 1 / 2 := fun u => by
          have h0 : 0 ≤ errOf i m prev (bestFull i m prev u) u :=
            Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
          have h1 : errOf i m prev (bestFull i m prev u) u ≤ 1 := by
            calc errOf i m prev (bestFull i m prev u) u
                ≤ ∑ y : Y, (condSnd ν u y).toReal * 1 := Finset.sum_le_sum fun _ _ =>
                  mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
              _ = 1 := by simp [PMF.sum_toReal]
          dsimp only [sc]; rw [abs_le]; constructor <;> linarith
        have htv := PMF.abs_sum_mul_sub_le μ (condCoord μ send m i prev) sc hsc
        have hsum_sc (q : PMF X) : ∑ u : X, (q u).toReal * sc u =
            (∑ u : X, (q u).toReal * errOf i m prev (bestFull i m prev u) u) - 1 / 2 := by
          simp only [sc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
        rw [hsum_sc μ, hsum_sc (condCoord μ send m i prev), dist_comm] at htv
        linarith [le_of_abs_le htv]
      have hweighted (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :
          (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
              (P' i m prev).distError ν f ≤
            (∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
              (P0 x).toReal * errOf i m prev x (x i)) +
            (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
              dist (condCoord μ send m i prev) μ := by
        have hstep1 := mul_le_mul_of_nonneg_left (hshift_err i m prev)
          (ENNReal.toReal_nonneg (a := P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}))
        rw [mul_add] at hstep1
        refine hstep1.trans (add_le_add ?_ le_rfl)
        by_cases h : ∃ x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev}, x ∈ P0.support
        · have hw_pos : 0 < (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal :=
            (PMF.toOuterMeasure_toReal_pos_iff P0 _).mpr h
          have hcond : condCoord μ send m i prev =
              (P0.filter {x | send x = m ∧ prefOf i x = prev} h).map (fun x => x i) := by
            simp only [condCoord, P0]; exact dite_eq_left h
          rw [hcond, PMF.sum_map_mul (P0.filter _ h) (fun x => x i)
            (fun u => errOf i m prev (bestFull i m prev u) u), Finset.mul_sum,
            ← Finset.sum_subset (subset_univ (univ.filter fun x => send x = m ∧ prefOf i x = prev))]
          · refine Finset.sum_le_sum fun x hx => ?_
            have hx' : x ∈ {x : Fin k → X | send x = m ∧ prefOf i x = prev} := (mem_filter.mp hx).2
            rw [PMF.filter_apply_toReal, ite_eq_left hx', ← mul_assoc, mul_div_cancel₀ _ hw_pos.ne']
            exact mul_le_mul_of_nonneg_left (hbestFull i m prev (x i) x) ENNReal.toReal_nonneg
          · intro x _ hnot
            have hx' : x ∉ {x : Fin k → X | send x = m ∧ prefOf i x = prev} := fun hmem =>
              hnot (mem_filter.mpr ⟨mem_univ x, hmem⟩)
            simp [hx']
        · have hw0 : (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal = 0 := by
            by_contra hne
            exact h ((PMF.toOuterMeasure_toReal_pos_iff P0 _).mp
              (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))
          rw [hw0, zero_mul]
          exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      have ⟨htotal_w, htv_sum⟩ := dist_round_elim_tv_sum_le hk μ send
      have herr_sum :
          ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
            ∑ x ∈ univ.filter (fun x : Fin k → X => send x = m ∧ prefOf i x = prev),
              (P0 x).toReal * errOf i m prev x (x i) =
          (k : ℝ) * (AsymProto.alice send next).distError
            (aliceElimDist k hk ν) (aliceElimPrefix k f) := by
        simp_rw [sum_filter_send_prefOf]
        have hdist_expand :
            (AsymProto.alice send next).distError (aliceElimDist k hk ν) (aliceElimPrefix k f) =
              ∑ x : Fin k → X, (P0 x).toReal *
                ∑ i : Fin k, (1 / (k : ℝ)) * errOf i (send x) (prefOf i x) x (x i) := by
          rw [AsymProto.distError, aliceElimDist, PMF.sum_bind_mul]
          refine Finset.sum_congr rfl fun x _ => congrArg ((P0 x).toReal * ·) ?_
          rw [PMF.sum_bind_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hunif : ((PMF.uniformOfFintype (Fin k)) i).toReal = 1 / (k : ℝ) := by
            simp [PMF.uniformOfFintype_apply, one_div]
          rw [hunif, PMF.sum_map_mul]; rfl
        rw [hdist_expand, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, mul_comm (k : ℝ) (P0 x).toReal, mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [Nat.cast_ne_zero.mpr hk.ne']
      have havg :
          ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
            (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
              (P' i m prev).distError ν f ≤
          (k : ℝ) * (ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) := by
        have hsum_w := Finset.sum_le_sum (s := (univ : Finset (Fin k))) fun i _ =>
          Finset.sum_le_sum (s := (univ : Finset (BitString a))) fun m _ =>
            Finset.sum_le_sum (s := (univ : Finset ((j : Fin k) → j < i → X))) fun prev _ =>
              hweighted i m prev
        simp only [Finset.sum_add_distrib] at hsum_w
        rw [herr_sum] at hsum_w
        have hP_scaled := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg k)
        linarith
      by_contra hall
      push Not at hall
      set target := ε + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))
      obtain ⟨x₀, hx₀⟩ := P0.support_nonempty
      let i₀ : Fin k := ⟨0, hk⟩
      let m₀ : BitString a := send x₀
      let prev₀ : (j : Fin k) → j < i₀ → X := prefOf i₀ x₀
      have hw₀ : 0 < (P0.toOuterMeasure {x | send x = m₀ ∧ prefOf i₀ x = prev₀}).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff P0 _).mpr ⟨x₀, ⟨rfl, rfl⟩, hx₀⟩
      have hge_all (i : Fin k) (m : BitString a) (prev : (j : Fin k) → j < i → X) :=
        mul_le_mul_of_nonneg_left (hall (P' i m prev)).le
          (ENNReal.toReal_nonneg (a := P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}))
      have hstrict : (k : ℝ) * target <
          ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
            (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal *
              (P' i m prev).distError ν f := by
        have hsum_target : (k : ℝ) * target =
            ∑ i : Fin k, ∑ m : BitString a, ∑ prev : (j : Fin k) → j < i → X,
              (P0.toOuterMeasure {x | send x = m ∧ prefOf i x = prev}).toReal * target := by
          rw [← htotal_w]; simp_rw [Finset.sum_mul]; rfl
        rw [hsum_target]
        exact Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun m _ =>
            Finset.sum_le_sum fun prev _ => hge_all i m prev)
          ⟨i₀, mem_univ i₀, Finset.sum_lt_sum (fun m _ => Finset.sum_le_sum fun prev _ =>
              hge_all i₀ m prev)
            ⟨m₀, mem_univ m₀, Finset.sum_lt_sum (fun prev _ => hge_all i₀ m₀ prev)
              ⟨prev₀, mem_univ prev₀, mul_lt_mul_of_pos_left (hall (P' i₀ m₀ prev₀)) hw₀⟩⟩⟩
      linarith

/-- **MNSW98 Distributional Round Elimination Lemma (Bob speaks first)**: obtained directly by
applying `dist_round_elim_alice_prefix` to `P.swapPlayers` (ignoring Bob's prefix). -/
theorem dist_round_elim_bob {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    {a b t k : ℕ} (hk : 0 < k) (ν : PMF (X × Y)) (f : X → Y → Z)
    (P : AsymProto (Fin k × X) (Fin k → Y) Z a b (t + 1) false) {ε : ℝ}
    (hP : P.distError (bobElimDist k hk ν) (bobElim k f) ≤ ε) :
    ∃ P' : AsymProto X Y Z a b t true,
      P'.distError ν f ≤ ε + Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ))) := by
  let Pswap : AsymProto (Fin k → Y) (PrefixBobInput k Y X) Z b a (t + 1) true :=
    P.swapPlayers.comap id (fun p => (p.1, p.2.2))
  have hPswap : Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
      (aliceElimPrefix k fun y x => f x y) ≤ ε := by
    have hmap : (aliceElimDist k hk (ν.map Prod.swap)).map (fun q => (q.1, (q.2.1, q.2.2.2))) =
        (bobElimDist k hk ν).map Prod.swap := by
      unfold aliceElimDist bobElimDist
      rw [PMF.map_bind, PMF.map_bind]
      have hfst : (ν.map Prod.swap).map Prod.fst = ν.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [hfst]
      refine congrArg _ (funext fun y => ?_)
      simp_rw [PMF.map_bind, PMF.map_comp]
      rfl
    have heq : Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
        (aliceElimPrefix k fun y x => f x y) = P.distError (bobElimDist k hk ν) (bobElim k f) := by
      have h1 := AsymProto.distError_comap id (fun p : PrefixBobInput k Y X => (p.1, p.2.2))
        P.swapPlayers (aliceElimDist k hk (ν.map Prod.swap)) (fun y ax => bobElim k f ax y)
      change Pswap.distError (aliceElimDist k hk (ν.map Prod.swap))
          (fun y p => bobElim k f (p.1, p.2.2) (id y)) = _
      rw [h1]
      simp only [id_eq]
      rw [hmap, AsymProto.distError_swapPlayers]
    rw [heq]
    exact hP
  obtain ⟨Q, hQ⟩ :=
    dist_round_elim_alice_prefix hk (ν.map Prod.swap) (fun y x => f x y) Pswap hPswap
  refine ⟨Q.swapPlayers, ?_⟩
  have hswap2 : (ν.map Prod.swap).map Prod.swap = ν := by
    rw [PMF.map_comp]
    have hcomp : Prod.swap ∘ Prod.swap = (id : X × Y → X × Y) := funext fun ⟨_, _⟩ => rfl
    rw [hcomp, PMF.map_id]
  have hQswap := AsymProto.distError_swapPlayers Q (ν.map Prod.swap) (fun y x => f x y)
  rw [hswap2] at hQswap
  simpa only [hQswap] using hQ

/-! #### 4C. Unconditional asymmetric communication & static cell-probe Predecessor lower bounds -/

/-- **Colored Predecessor** on `m`-bit integers (`Fin (2 ^ m)`) with a table `S` of `n` colored
elements `(key, color)`: returns `true` iff among all entries of `S` with `key ≤ x`, the maximum
key occurs with color `true`. (Returns `false` when no key is `≤ x`.) -/
@[expose]
def colorPred (m n : ℕ) (x : Fin (2 ^ m)) (S : Fin n → Fin (2 ^ m) × Bool) : Bool :=
  let cands := univ.filter fun idx : Fin n => (S idx).1 ≤ x
  let kmax := cands.sup fun idx => (S idx).1
  decide (∃ idx ∈ cands, (S idx).1 = kmax ∧ (S idx).2 = true)

/-- A table `S : Fin n → Fin (2 ^ m) × Bool` has a **`0`-sentinel** when some entry has key `0`. -/
private def HasZeroSentinel {m n : ℕ} (S : Fin n → Fin (2 ^ m) × Bool) : Prop :=
  ∃ idx : Fin n, (S idx).1.val = 0

/-- Embed `bobElim kB (colorPred m' n')` into `colorPred (m' + rB) (kB * n')` (`kB ≤ 2 ^ rB`)
on tables with a `0`-sentinel, by placing bucket `j` at `j * 2 ^ m' + key`. -/
private def predBobEmbedX {m' rB kB : ℕ} (hkB : kB ≤ 2 ^ rB)
    (ax : Fin kB × Fin (2 ^ m')) : Fin (2 ^ (m' + rB)) :=
  ⟨ax.1.val * 2 ^ m' + ax.2.val, by
    rw [pow_add, mul_comm (2 ^ m') (2 ^ rB)]
    have h1 : (ax.1.val + 1) * 2 ^ m' ≤ kB * 2 ^ m' := Nat.mul_le_mul_right _ ax.1.isLt
    have h2 : kB * 2 ^ m' ≤ 2 ^ rB * 2 ^ m' := Nat.mul_le_mul_right _ hkB
    have h3 := ax.2.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega⟩

private def predBobEmbedY {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hn' : 0 < n')
    (S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)) : Fin (kB * n') → Fin (2 ^ (m' + rB)) × Bool :=
  fun idx =>
    let j : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
    let r : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
    (predBobEmbedX hkB (j, (S j r).1), (S j r).2)

private theorem predBobEmbed_hasZero {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hkB_pos : 0 < kB)
    (hn' : 0 < n') {S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)}
    (hsent : ∀ j, HasZeroSentinel (S j)) :
    HasZeroSentinel (predBobEmbedY hkB hn' S) := by
  obtain ⟨r0, hr0⟩ := hsent ⟨0, hkB_pos⟩
  refine ⟨⟨r0.val, lt_of_lt_of_le r0.isLt (Nat.le_mul_of_pos_left n' hkB_pos)⟩, ?_⟩
  have hdiv : r0.val / n' = 0 := Nat.div_eq_of_lt r0.isLt
  have hmod : r0.val % n' = r0.val := Nat.mod_eq_of_lt r0.isLt
  simp [predBobEmbedY, predBobEmbedX, hdiv, hmod, hr0]

private theorem colorPred_bobEmbed {m' rB kB n' : ℕ} (hkB : kB ≤ 2 ^ rB) (hn' : 0 < n')
    (j : Fin kB) (x' : Fin (2 ^ m')) {S : Fin kB → (Fin n' → Fin (2 ^ m') × Bool)}
    (hsent : HasZeroSentinel (S j)) :
    colorPred (m' + rB) (kB * n') (predBobEmbedX hkB (j, x')) (predBobEmbedY hkB hn' S) =
      colorPred m' n' x' (S j) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [colorPred, decide_eq_true_eq]
  set candsBig := univ.filter fun idx : Fin (kB * n') =>
    (predBobEmbedY hkB hn' S idx).1 ≤ predBobEmbedX hkB (j, x')
  set candsSmall := univ.filter fun r : Fin n' => (S j r).1 ≤ x'
  set kmaxBig := candsBig.sup fun idx => (predBobEmbedY hkB hn' S idx).1
  set kmaxSmall := candsSmall.sup fun r => (S j r).1
  -- Map each `r ∈ candsSmall` into `candsBig` at `j * n' + r`.
  let mkIdx (r : Fin n') : Fin (kB * n') :=
    ⟨j.val * n' + r.val, by
      have h1 : (j.val + 1) * n' ≤ kB * n' := Nat.mul_le_mul_right n' j.isLt
      rw [Nat.add_mul, one_mul] at h1; omega⟩
  have hmkIdx_div (r : Fin n') : (mkIdx r).val / n' = j.val := by
    simp only [mkIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn', Nat.div_eq_of_lt r.isLt, zero_add]
  have hmkIdx_mod (r : Fin n') : (mkIdx r).val % n' = r.val := by
    simp only [mkIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hmkIdx_val (r : Fin n') :
      predBobEmbedY hkB hn' S (mkIdx r) = (predBobEmbedX hkB (j, (S j r).1), (S j r).2) := by
    simp only [predBobEmbedY, hmkIdx_div, hmkIdx_mod, Fin.eta]
  obtain ⟨r0, hr0⟩ := hsent
  have hr0_mem : r0 ∈ candsSmall := mem_filter.mpr ⟨mem_univ r0, by
    change (S j r0).1.val ≤ x'.val; omega⟩
  have hmk_mem (r : Fin n') (hr : r ∈ candsSmall) : mkIdx r ∈ candsBig := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [hmkIdx_val]
    have hle : (S j r).1.val ≤ x'.val := (mem_filter.mp hr).2
    change j.val * 2 ^ m' + (S j r).1.val ≤ j.val * 2 ^ m' + x'.val
    omega
  -- Prove `kmaxBig = predBobEmbedX hkB (j, kmaxSmall)`.
  have hkmax_eq : kmaxBig = predBobEmbedX hkB (j, kmaxSmall) := by
    apply le_antisymm
    · refine Finset.sup_le fun idx hidx => ?_
      have hle_x : (predBobEmbedY hkB hn' S idx).1.val ≤ j.val * 2 ^ m' + x'.val :=
        (mem_filter.mp hidx).2
      set j' : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
      set r' : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
      change j'.val * 2 ^ m' + (S j' r').1.val ≤ j.val * 2 ^ m' + kmaxSmall.val
      by_cases hjj : j'.val < j.val
      · have hmul : (j'.val + 1) * 2 ^ m' ≤ j.val * 2 ^ m' := Nat.mul_le_mul_right _ hjj
        have hlt := (S j' r').1.isLt
        rw [Nat.add_mul, one_mul] at hmul; omega
      · have hjj_eq : j' = j := by
          apply Fin.ext
          by_contra hne
          have hgt : j.val + 1 ≤ j'.val := by omega
          have hmul : (j.val + 1) * 2 ^ m' ≤ j'.val * 2 ^ m' := Nat.mul_le_mul_right _ hgt
          have hlt := x'.isLt
          rw [Nat.add_mul, one_mul] at hmul
          change j'.val * 2 ^ m' + (S j' r').1.val ≤ j.val * 2 ^ m' + x'.val at hle_x
          omega
        subst hjj_eq
        have hr'_mem : r' ∈ candsSmall := mem_filter.mpr ⟨mem_univ r', by
          change (S j' r').1.val ≤ x'.val
          change j'.val * 2 ^ m' + (S j' r').1.val ≤ j'.val * 2 ^ m' + x'.val at hle_x
          omega⟩
        have hle_sup : (S j' r').1 ≤ kmaxSmall := Finset.le_sup (f := fun r => (S j' r).1) hr'_mem
        change j'.val * 2 ^ m' + (S j' r').1.val ≤ j'.val * 2 ^ m' + kmaxSmall.val
        have : (S j' r').1.val ≤ kmaxSmall.val := hle_sup
        omega
    · have hkmaxSmall_mem : ∃ r ∈ candsSmall, (S j r).1 = kmaxSmall := by
        obtain ⟨r, hr, hrmax⟩ :=
          Finset.exists_max_image candsSmall (fun r => (S j r).1) ⟨r0, hr0_mem⟩
        refine ⟨r, hr, le_antisymm (Finset.le_sup (f := fun r => (S j r).1) hr)
          (Finset.sup_le fun r' hr' => hrmax r' hr')⟩
      obtain ⟨r, hr, hr_eq⟩ := hkmaxSmall_mem
      rw [← hr_eq]
      have hle := Finset.le_sup (f := fun idx => (predBobEmbedY hkB hn' S idx).1) (hmk_mem r hr)
      rwa [hmkIdx_val] at hle
  constructor
  · rintro ⟨idx, hidx, hkey, hcol⟩
    rw [hkmax_eq] at hkey
    set j' : Fin kB := ⟨idx.val / n', Nat.div_lt_of_lt_mul (mul_comm kB n' ▸ idx.isLt)⟩
    set r' : Fin n' := ⟨idx.val % n', Nat.mod_lt idx.val hn'⟩
    have hval : j'.val * 2 ^ m' + (S j' r').1.val = j.val * 2 ^ m' + kmaxSmall.val :=
      congrArg Fin.val hkey
    have hlt1 := (S j' r').1.isLt
    have hlt2 := kmaxSmall.isLt
    have hjj : j' = j := Fin.ext (by
      have hdiv1 := Nat.div_eq_of_lt hlt1
      have hdiv2 := Nat.div_eq_of_lt hlt2
      have hpos : 0 < 2 ^ m' := Nat.two_pow_pos m'
      have h1 : (j'.val * 2 ^ m' + (S j' r').1.val) / 2 ^ m' = j'.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, hdiv1, zero_add]
      have h2 : (j.val * 2 ^ m' + kmaxSmall.val) / 2 ^ m' = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, hdiv2, zero_add]
      rw [← h1, ← h2, hval])
    subst hjj
    have hkeq : (S j' r').1 = kmaxSmall := Fin.ext (by omega)
    have hle_x : (S j' r').1 ≤ x' := by
      have h1 : (predBobEmbedY hkB hn' S idx).1.val ≤ j'.val * 2 ^ m' + x'.val :=
        (mem_filter.mp hidx).2
      change j'.val * 2 ^ m' + (S j' r').1.val ≤ j'.val * 2 ^ m' + x'.val at h1
      change (S j' r').1.val ≤ x'.val; omega
    exact ⟨r', mem_filter.mpr ⟨mem_univ r', hle_x⟩, hkeq, hcol⟩
  · rintro ⟨r, hr, hkey, hcol⟩
    refine ⟨mkIdx r, hmk_mem r hr, ?_, ?_⟩
    · rw [hmkIdx_val, hkmax_eq, hkey]
    · rw [hmkIdx_val]; exact hcol

/-- Base-`2 ^ m'` big-endian block encoding of `x : Fin kA → Fin (2 ^ m')`
into `Fin (2 ^ (kA * m'))`. -/
private def encodeBlocks {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) : Fin (2 ^ (kA * m')) :=
  ⟨∑ j : Fin kA, (x j).val * (2 ^ m') ^ (kA - 1 - j.val), by
    have hlt : ∀ (r : ℕ) (f : Fin r → Fin (2 ^ m')),
        ∑ j : Fin r, (f j).val * (2 ^ m') ^ (r - 1 - j.val) < (2 ^ m') ^ r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
          intro f
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.succ_sub_one, Nat.sub_zero, Fin.val_succ]
          have hsub : ∀ j : Fin r, r - (j.val + 1) = r - 1 - j.val := fun _ => by omega
          simp_rw [hsub]
          have htail := ih (fun j => f j.succ)
          have hhead : (f 0).val + 1 ≤ 2 ^ m' := (f 0).isLt
          have hmul : ((f 0).val + 1) * (2 ^ m') ^ r ≤ (2 ^ m') ^ (r + 1) := by
            rw [pow_succ']; exact Nat.mul_le_mul_right _ hhead
          rw [Nat.add_mul, one_mul] at hmul
          omega
    rw [mul_comm, pow_mul]
    exact hlt kA x⟩

/-- Embed Bob's input `⟨i, prev, S'⟩` of `aliceElimPrefix kA (colorPred m' n')` into
`Fin (n' + 1) → Fin (2 ^ (kA * m')) × Bool`, placing `prev` in blocks `< i`, `S'` in block `i`,
`0` in blocks `> i`, plus a `(0, false)` sentinel at the extra slot `Fin.last n'`. -/
private def predAliceEmbedY {kA m' n' : ℕ}
    (byIn : PrefixBobInput kA (Fin (2 ^ m')) (Fin n' → Fin (2 ^ m') × Bool)) :
    Fin (n' + 1) → Fin (2 ^ (kA * m')) × Bool :=
  Fin.lastCases (⟨0, Nat.two_pow_pos _⟩, false) fun r =>
    (encodeBlocks fun j : Fin kA =>
      if hlt : j < byIn.1 then byIn.2.1 j hlt
      else if j = byIn.1 then (byIn.2.2 r).1
      else ⟨0, Nat.two_pow_pos m'⟩,
      (byIn.2.2 r).2)

private theorem predAliceEmbedY_hasZero {kA m' n' : ℕ}
    (byIn : PrefixBobInput kA (Fin (2 ^ m')) (Fin n' → Fin (2 ^ m') × Bool)) :
    HasZeroSentinel (predAliceEmbedY byIn) :=
  ⟨Fin.last n', by simp [predAliceEmbedY]⟩

/-- Lexicographic comparison of big-endian block encodings agreeing on all blocks `< i` and with
zeros after `i` on the left-hand side. -/
private theorem encodeBlocks_le_iff {kA m' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    (v : Fin (2 ^ m')) :
    encodeBlocks (fun j : Fin kA =>
        if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩) ≤
      encodeBlocks x ↔ v ≤ x i := by
  let y : Fin kA → Fin (2 ^ m') :=
    fun j => if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩
  -- Split the big-endian sum at `i`: prefix `< i`, block `i`, suffix `> i`.
  have hsplit (f : Fin kA → Fin (2 ^ m')) :
      (encodeBlocks f).val =
        (∑ j ∈ univ.filter (· < i), (f j).val * (2 ^ m') ^ (kA - 1 - j.val)) +
        (f i).val * (2 ^ m') ^ (kA - 1 - i.val) +
        (∑ j ∈ univ.filter (i < ·), (f j).val * (2 ^ m') ^ (kA - 1 - j.val)) := by
    change ∑ j : Fin kA, (f j).val * (2 ^ m') ^ (kA - 1 - j.val) = _
    have hdisj1 : Disjoint (univ.filter (· < i)) {i} :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hdisj2 : Disjoint (univ.filter (· < i) ∪ {i}) (univ.filter (i < ·)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hgt : i < j := (mem_filter.mp hj2).2
      rcases mem_union.mp hj1 with hlt | heq
      · exact lt_asymm (mem_filter.mp hlt).2 hgt
      · exact lt_irrefl i (mem_singleton.mp heq ▸ hgt)
    have hunion : (univ.filter (· < i) ∪ {i}) ∪ univ.filter (i < ·) = univ := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hpref :
      ∑ j ∈ univ.filter (· < i), (y j).val * (2 ^ m') ^ (kA - 1 - j.val) =
      ∑ j ∈ univ.filter (· < i), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) :=
    Finset.sum_congr rfl fun j hj => by simp [y, (mem_filter.mp hj).2]
  have hyi : (y i).val = v.val := by simp [y]
  have hsuf_y : ∑ j ∈ univ.filter (i < ·), (y j).val * (2 ^ m') ^ (kA - 1 - j.val) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hgt : i < j := (mem_filter.mp hj).2
    have h1 : ¬ j < i := not_lt.mpr hgt.le
    have h2 : j ≠ i := hgt.ne'
    simp [y, h1, h2]
  have hsuf_x_lt :
      ∑ j ∈ univ.filter (i < ·), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) <
        (2 ^ m') ^ (kA - 1 - i.val) := by
    set rem := kA - 1 - i.val
    let tailX : Fin rem → Fin (2 ^ m') := fun r => x ⟨i.val + 1 + r.val, by omega⟩
    have hsum_eq :
        ∑ j ∈ univ.filter (i < ·), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) =
          (encodeBlocks tailX).val := by
      change _ = ∑ r : Fin rem, (tailX r).val * (2 ^ m') ^ (rem - 1 - r.val)
      refine Finset.sum_bij (fun j hj => ⟨j.val - (i.val + 1), by
          have : i.val < j.val := (mem_filter.mp hj).2; omega⟩)
        (fun _ _ => mem_univ _)
        (fun a ha b hb h => by
          have ha' : i.val < a.val := (mem_filter.mp ha).2
          have hb' : i.val < b.val := (mem_filter.mp hb).2
          have hv : a.val - (i.val + 1) = b.val - (i.val + 1) := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun r _ => ⟨⟨i.val + 1 + r.val, by omega⟩,
          mem_filter.mpr ⟨mem_univ _, by change i.val < i.val + 1 + r.val; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun j hj => by
          have hj' : i.val < j.val := (mem_filter.mp hj).2
          have h1 : (⟨i.val + 1 + (j.val - (i.val + 1)), by omega⟩ : Fin kA) = j :=
            Fin.ext (by dsimp only; omega)
          have h2 : rem - 1 - (j.val - (i.val + 1)) = kA - 1 - j.val := by omega
          simp only [tailX, h1, h2])
    rw [hsum_eq]
    calc (encodeBlocks tailX).val < 2 ^ (rem * m') := (encodeBlocks tailX).isLt
      _ = (2 ^ m') ^ rem := by rw [mul_comm, pow_mul]
  change (encodeBlocks y).val ≤ (encodeBlocks x).val ↔ v.val ≤ (x i).val
  rw [hsplit y, hsplit x, hpref, hyi, hsuf_y, add_zero]
  set B := (2 ^ m') ^ (kA - 1 - i.val)
  have hB : 0 < B := pow_pos (Nat.two_pow_pos m') _
  constructor
  · intro hle
    by_contra hgt
    have h1 : (x i).val + 1 ≤ v.val := by omega
    have h2 : ((x i).val + 1) * B ≤ v.val * B := Nat.mul_le_mul_right B h1
    rw [Nat.add_mul, one_mul] at h2
    omega
  · intro hle
    have h2 : v.val * B ≤ (x i).val * B := Nat.mul_le_mul_right B hle
    omega

private theorem colorPred_aliceEmbed {kA m' n' : ℕ} (x : Fin kA → Fin (2 ^ m')) (i : Fin kA)
    {S' : Fin n' → Fin (2 ^ m') × Bool} (hsent : HasZeroSentinel S') :
    colorPred (kA * m') (n' + 1) (encodeBlocks x) (predAliceEmbedY ⟨i, fun j _ => x j, S'⟩) =
      colorPred m' n' (x i) S' := by
  classical
  let byIn : PrefixBobInput kA (Fin (2 ^ m')) (Fin n' → Fin (2 ^ m') × Bool) :=
    ⟨i, fun j _ => x j, S'⟩
  let liftKey (v : Fin (2 ^ m')) : Fin (2 ^ (kA * m')) :=
    encodeBlocks fun j : Fin kA =>
      if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩
  have hlift_mono : ∀ {v₁ v₂ : Fin (2 ^ m')}, liftKey v₁ ≤ liftKey v₂ ↔ v₁ ≤ v₂ := by
    intro v₁ v₂
    have hsplit (v : Fin (2 ^ m')) :
        (liftKey v).val =
          (∑ j ∈ univ.filter (· < i), (x j).val * (2 ^ m') ^ (kA - 1 - j.val)) +
          v.val * (2 ^ m') ^ (kA - 1 - i.val) := by
      change ∑ j : Fin kA, _ = _
      have hdisj1 : Disjoint (univ.filter (· < i)) {i} :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have hdisj2 : Disjoint (univ.filter (· < i) ∪ {i}) (univ.filter (i < ·)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have hgt : i < j := (mem_filter.mp hj2).2
        rcases mem_union.mp hj1 with hlt | heq
        · exact lt_asymm (mem_filter.mp hlt).2 hgt
        · exact lt_irrefl i (mem_singleton.mp heq ▸ hgt)
      have hunion : (univ.filter (· < i) ∪ {i}) ∪ univ.filter (i < ·) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
      have h1 : ∑ j ∈ univ.filter (· < i),
          ((if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩).val *
            (2 ^ m') ^ (kA - 1 - j.val)) =
          ∑ j ∈ univ.filter (· < i), (x j).val * (2 ^ m') ^ (kA - 1 - j.val) :=
        Finset.sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
      have h3 : ∑ j ∈ univ.filter (i < ·),
          ((if j < i then x j else if j = i then v else ⟨0, Nat.two_pow_pos m'⟩).val *
            (2 ^ m') ^ (kA - 1 - j.val)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hgt : i < j := (mem_filter.mp hj).2
          simp [not_lt.mpr hgt.le, hgt.ne']
      rw [h1, h3, add_zero]; simp
    change (liftKey v₁).val ≤ (liftKey v₂).val ↔ v₁.val ≤ v₂.val
    rw [hsplit v₁, hsplit v₂]
    have hB : 0 < (2 ^ m') ^ (kA - 1 - i.val) := pow_pos (Nat.two_pow_pos m') _
    constructor
    · intro h; exact Nat.le_of_mul_le_mul_right (by omega) hB
    · intro h; have := Nat.mul_le_mul_right ((2 ^ m') ^ (kA - 1 - i.val)) h; omega
  have hcast_apply (r : Fin n') :
      predAliceEmbedY byIn r.castSucc = (liftKey (S' r).1, (S' r).2) := by
    simp only [predAliceEmbedY, Fin.lastCases_castSucc, liftKey, byIn]
    congr 2
  rw [Bool.eq_iff_iff]
  simp only [colorPred, decide_eq_true_eq]
  set candsBig :=
    univ.filter fun idx : Fin (n' + 1) => (predAliceEmbedY byIn idx).1 ≤ encodeBlocks x
  set candsSmall := univ.filter fun r : Fin n' => (S' r).1 ≤ x i
  set kmaxBig := candsBig.sup fun idx => (predAliceEmbedY byIn idx).1
  set kmaxSmall := candsSmall.sup fun r => (S' r).1
  obtain ⟨r0, hr0⟩ := hsent
  have hr0_mem : r0 ∈ candsSmall := mem_filter.mpr ⟨mem_univ r0, by
    change (S' r0).1.val ≤ (x i).val; omega⟩
  have hcast_mem (r : Fin n') : r.castSucc ∈ candsBig ↔ r ∈ candsSmall := by
    simp only [candsBig, candsSmall, mem_filter, mem_univ, true_and, hcast_apply]
    exact encodeBlocks_le_iff x i (S' r).1
  have hkmax_eq : kmaxBig = liftKey kmaxSmall := by
    apply le_antisymm
    · refine Finset.sup_le fun idx hidx => ?_
      induction idx using Fin.lastCases with
      | last =>
          simp only [predAliceEmbedY, Fin.lastCases_last]
          exact Fin.zero_le _
      | cast r =>
          rw [hcast_apply]
          have hr : r ∈ candsSmall := (hcast_mem r).mp hidx
          exact hlift_mono.mpr (Finset.le_sup (f := fun r => (S' r).1) hr)
    · obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image candsSmall (fun r => (S' r).1) ⟨r0, hr0_mem⟩
      have heq : (S' r).1 = kmaxSmall :=
        le_antisymm (Finset.le_sup (f := fun r => (S' r).1) hr)
          (Finset.sup_le fun r' hr' => hrmax r' hr')
      rw [← heq]
      have hle :=
        Finset.le_sup (f := fun idx => (predAliceEmbedY byIn idx).1) ((hcast_mem r).mpr hr)
      rwa [hcast_apply] at hle
  constructor
  · rintro ⟨idx, hidx, hkey, hcol⟩
    induction idx using Fin.lastCases with
    | last => simp [predAliceEmbedY] at hcol
    | cast r =>
        rw [hcast_apply, hkmax_eq] at hkey
        rw [hcast_apply] at hcol
        have hkeq : (S' r).1 = kmaxSmall :=
          le_antisymm (hlift_mono.mp hkey.le) (hlift_mono.mp hkey.ge)
        exact ⟨r, (hcast_mem r).mp hidx, hkeq, hcol⟩
  · rintro ⟨r, hr, hkey, hcol⟩
    refine ⟨r.castSucc, (hcast_mem r).mpr hr, ?_, ?_⟩
    · rw [hcast_apply, hkmax_eq, hkey]
    · rw [hcast_apply]; exact hcol

/-- Inductive hard-instance dimensions `(m_r, n_r)` for `r` probe pairs with fanouts `(kA, kB)`
(`rB = Nat.clog 2 kB`):
* Base `r = 0`: `(1, 1)`
* Step `r + 1`: `m_{r+1} = kA * (m_r + rB)`, `n_{r+1} = kB * n_r + 1`. -/
private def predHardM (kA rB : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => kA * (predHardM kA rB r + rB)

private def predHardN (kB : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => kB * predHardN kB r + 1

private theorem predHardN_pos {kB : ℕ} : ∀ r, 1 ≤ predHardN kB r
  | 0 => le_rfl
  | r + 1 => by simp [predHardN]

private theorem predHardM_le {kA rB : ℕ} (hkA : 2 ≤ kA) :
    ∀ r, predHardM kA rB r + 2 * rB ≤ (2 * rB + 1) * kA ^ r
  | 0 => by simp [predHardM]; omega
  | r + 1 => by
      have ih := predHardM_le (rB := rB) hkA r
      simp only [predHardM, pow_succ]
      have h1 : 2 * rB ≤ kA * rB := Nat.mul_le_mul_right rB hkA
      nlinarith

private theorem predHardN_add_one_le {kB : ℕ} (hkB : 2 ≤ kB) :
    ∀ r, predHardN kB r + 1 ≤ 2 * kB ^ r
  | 0 => by simp [predHardN]
  | r + 1 => by
      have ih := predHardN_add_one_le hkB r
      simp only [predHardN, pow_succ]
      nlinarith

private theorem predHardN_le {kB : ℕ} (hkB : 2 ≤ kB) (r : ℕ) :
    predHardN kB r ≤ 2 * kB ^ r :=
  Nat.le_of_succ_le (predHardN_add_one_le hkB r)

/-- Inductive hard distribution on `Fin (2 ^ predHardM kA rB r) × (Fin (predHardN kB r) → ...)`
matching the exact Alice-prefix and Bob-bucket self-reductions of `colorPred`, supported strictly
on tables with a `0`-sentinel. -/
private noncomputable def predHardDist (kA kB : ℕ) (hkA : 0 < kA) (hkB : 0 < kB) :
    (r : ℕ) → PMF (Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) ×
      (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool))
  | 0 =>
      (PMF.uniformOfFintype Bool).map fun b =>
        (⟨0, Nat.two_pow_pos 1⟩, fun _ => (⟨0, Nat.two_pow_pos 1⟩, b))
  | r + 1 =>
      let νr := predHardDist kA kB hkA hkB r
      let hkBle : kB ≤ 2 ^ Nat.clog 2 kB := Nat.le_pow_clog (by omega : 1 < 2) kB
      let νBob := (bobElimDist kB hkB νr).map fun q =>
        (predBobEmbedX hkBle q.1, predBobEmbedY hkBle (predHardN_pos r) q.2)
      (aliceElimDist kA hkA νBob).map fun q =>
        (encodeBlocks q.1, predAliceEmbedY q.2)

private theorem predHardDist_hasZero (kA kB : ℕ) (hkA : 0 < kA) (hkB : 0 < kB) :
    ∀ (r : ℕ) (xy : Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) ×
      (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool)),
      xy ∈ (predHardDist kA kB hkA hkB r).support → HasZeroSentinel xy.2
  | 0, xy, hxy => by
      rcases (PMF.mem_support_map_iff _ _ _).mp hxy with ⟨b, _, rfl⟩
      exact ⟨⟨0, by simp [predHardN]⟩, rfl⟩
  | r + 1, xy, hxy => by
      rcases (PMF.mem_support_map_iff _ _ _).mp hxy with ⟨q, _, rfl⟩
      exact predAliceEmbedY_hasZero q.2

/-- Core inductive distributional lower bound for `colorPred` via alternating Alice-first and
Bob-first MNSW98 Round Elimination. -/
private theorem colorPred_hardDist_error_ge {a b kA kB : ℕ} (hkA : 0 < kA) (hkB : 0 < kB) :
    ∀ (r : ℕ) (P : AsymProto (Fin (2 ^ predHardM kA (Nat.clog 2 kB) r))
        (Fin (predHardN kB r) → Fin (2 ^ predHardM kA (Nat.clog 2 kB) r) × Bool)
        Bool a b (2 * r) true),
      (1 / 2 : ℝ) ≤
        P.distError (predHardDist kA kB hkA hkB r)
          (colorPred (predHardM kA (Nat.clog 2 kB) r) (predHardN kB r)) +
        (r : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
          Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ))))
  | 0, P => by
      cases P with
      | output z =>
          simp only [Nat.cast_zero, zero_mul, add_zero, AsymProto.distError, AsymProto.run_output,
            predHardDist]
          rw [PMF.sum_map_mul]
          have hval (c : Bool) :
              colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩ (fun _ => (⟨0, Nat.two_pow_pos 1⟩, c)) = c := by
            cases c <;> decide
          have hunif (c : Bool) : ((PMF.uniformOfFintype Bool) c).toReal = 1 / 2 := by
            simp [PMF.uniformOfFintype_apply]
          simp only [predHardM, predHardN, hval, hunif, Fintype.sum_bool]
          cases z <;> norm_num
  | r + 1, P => by
      dsimp only [predHardM, predHardN] at P ⊢
      let rB := Nat.clog 2 kB
      have hkBle : kB ≤ 2 ^ rB := Nat.le_pow_clog (by omega : 1 < 2) kB
      let νr := predHardDist kA kB hkA hkB r
      let νBob := (bobElimDist kB hkB νr).map fun q =>
        (predBobEmbedX hkBle q.1, predBobEmbedY hkBle (predHardN_pos r) q.2)
      -- Step 1: Pull `P` back along Alice-prefix embedding to `aliceElimPrefix kA`.
      let P_alice : AsymProto (Fin kA → Fin (2 ^ (predHardM kA rB r + rB)))
          (PrefixBobInput kA (Fin (2 ^ (predHardM kA rB r + rB)))
            (Fin (kB * predHardN kB r) → Fin (2 ^ (predHardM kA rB r + rB)) × Bool))
          Bool a b (2 * r + 1 + 1) true :=
        P.comap encodeBlocks predAliceEmbedY
      have hP_alice_err :
          P_alice.distError (aliceElimDist kA hkA νBob)
            (aliceElimPrefix kA (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r))) =
          P.distError (predHardDist kA kB hkA hkB (r + 1))
            (colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1)) := by
        have hsm := PMF.sum_map_mul (aliceElimDist kA hkA νBob)
          (fun q => (encodeBlocks q.1, predAliceEmbedY q.2))
          (fun xy => if P.run xy.1 xy.2 =
            colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1) xy.1 xy.2
            then (0 : ℝ) else 1)
        refine Eq.trans ?_ hsm.symm
        dsimp only [AsymProto.distError]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q ∈ (aliceElimDist kA hkA νBob).support
        · -- Every `q` in the support has consistent prefix and `0`-sentinel.
          rcases (PMF.mem_support_bind_iff _ _ _).mp hq with ⟨x, _, hq1⟩
          rcases (PMF.mem_support_bind_iff _ _ _).mp hq1 with ⟨i, _, hq2⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hq2 with ⟨S, hS_supp, rfl⟩
          have hS_bob : S ∈ (νBob.map Prod.snd).support := by
            by_cases hxi : x i ∈ (νBob.map Prod.fst).support
            · have hfilt_ne : ∃ xy ∈ {xy | xy.1 = x i}, xy ∈ νBob.support := by
                rcases (PMF.mem_support_map_iff _ _ _).mp hxi with ⟨xy, hsupp, hxy_eq⟩
                exact ⟨xy, hxy_eq, hsupp⟩
              have hcond :
                  condSnd νBob (x i) = (νBob.filter {xy | xy.1 = x i} hfilt_ne).map Prod.snd := by
                dsimp only [condSnd]
                rw [dite_eq_left hxi]
              rw [hcond] at hS_supp
              rcases (PMF.mem_support_map_iff _ _ _).mp hS_supp with ⟨xy, hxy, rfl⟩
              exact (PMF.mem_support_map_iff _ _ _).mpr
                ⟨xy, ((PMF.mem_support_filter_iff hfilt_ne).mp hxy).2, rfl⟩
            · dsimp only [condSnd] at hS_supp
              rw [dite_eq_right hxi] at hS_supp
              exact hS_supp
          rcases (PMF.mem_support_map_iff _ _ _).mp hS_bob with ⟨xy, hxy_bob, rfl⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hxy_bob with ⟨qb, hqb_supp, rfl⟩
          rcases (PMF.mem_support_bind_iff _ _ _).mp hqb_supp with ⟨Svec, hSvec_supp, hqb1⟩
          rcases (PMF.mem_support_bind_iff _ _ _).mp hqb1 with ⟨j, _, hqb2⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hqb2 with ⟨x', _, rfl⟩
          have hsent_all : ∀ j' : Fin kB, HasZeroSentinel (Svec j') := fun j' => by
            have hj :=
              (PMF.mem_support_pi_iff (fun _ : Fin kB => νr.map Prod.snd) Svec).mp hSvec_supp j'
            rcases (PMF.mem_support_map_iff _ _ _).mp hj with ⟨xyr, hxyr, hxyr_eq⟩
            exact hxyr_eq ▸ predHardDist_hasZero kA kB hkA hkB r xyr hxyr
          have hsent_S : HasZeroSentinel (predBobEmbedY hkBle (predHardN_pos r) Svec) :=
            predBobEmbed_hasZero hkBle hkB (predHardN_pos r) hsent_all
          have hpred := colorPred_aliceEmbed x i hsent_S
          simp only [P_alice, AsymProto.run_comap, aliceElimPrefix] at hpred ⊢
          rw [hpred]
        · have h0 : aliceElimDist kA hkA νBob q = 0 := by simpa [PMF.mem_support_iff] using hq
          change (aliceElimDist kA hkA νBob q).toReal * _ = (aliceElimDist kA hkA νBob q).toReal * _
          simp [h0]
      -- Step 2: Eliminate Alice's first `a`-bit message!
      obtain ⟨P_bob, hP_bob⟩ := dist_round_elim_alice_prefix hkA νBob
        (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r)) P_alice hP_alice_err.le
      -- Step 3: Pull `P_bob` back along Bob-bucket embedding to `bobElim kB`.
      let P_bob' : AsymProto (Fin kB × Fin (2 ^ predHardM kA rB r))
          (Fin kB → Fin (predHardN kB r) → Fin (2 ^ predHardM kA rB r) × Bool)
          Bool a b (2 * r + 1) false :=
        P_bob.comap (predBobEmbedX hkBle) (predBobEmbedY hkBle (predHardN_pos r))
      have hP_bob'_err :
          P_bob'.distError (bobElimDist kB hkB νr)
            (bobElim kB (colorPred (predHardM kA rB r) (predHardN kB r))) =
          P_bob.distError νBob (colorPred (predHardM kA rB r + rB) (kB * predHardN kB r)) := by
        rw [AsymProto.distError, AsymProto.distError, PMF.sum_map_mul]
        refine Finset.sum_congr rfl fun qb _ => ?_
        by_cases hqb : qb ∈ (bobElimDist kB hkB νr).support
        · rcases (PMF.mem_support_bind_iff _ _ _).mp hqb with ⟨Svec, hSvec_supp, hqb1⟩
          rcases (PMF.mem_support_bind_iff _ _ _).mp hqb1 with ⟨j, _, hqb2⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp hqb2 with ⟨x', _, rfl⟩
          have hj :=
            (PMF.mem_support_pi_iff (fun _ : Fin kB => νr.map Prod.snd) Svec).mp hSvec_supp j
          rcases (PMF.mem_support_map_iff _ _ _).mp hj with ⟨xyr, hxyr, hxyr_eq⟩
          have hsent_j : HasZeroSentinel (Svec j) :=
            hxyr_eq ▸ predHardDist_hasZero kA kB hkA hkB r xyr hxyr
          have hpred := colorPred_bobEmbed hkBle (predHardN_pos r) j x' hsent_j
          simp only [P_bob', AsymProto.run_comap, bobElim]
          rw [hpred]
        · have h0 : bobElimDist kB hkB νr qb = 0 := by simpa [PMF.mem_support_iff] using hqb
          simp [h0]
      -- Step 4: Eliminate Bob's `b`-bit message!
      obtain ⟨P_next, hP_next⟩ := dist_round_elim_bob hkB νr
        (colorPred (predHardM kA rB r) (predHardN kB r)) P_bob' (hP_bob'_err.le.trans hP_bob)
      have ih := colorPred_hardDist_error_ge hkA hkB r P_next
      let e := P.distError (predHardDist kA kB hkA hkB (r + 1))
        (colorPred (kA * (predHardM kA rB r + rB)) (kB * predHardN kB r + 1))
      have hfinal :
          e + Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ))) +
            (r : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
              Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ)))) =
          e + ((r + 1 : ℕ) : ℝ) * (Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (kA : ℝ))) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (kB : ℝ)))) := by
        push_cast; ring
      exact ih.trans ((add_le_add hP_next le_rfl).trans (le_of_eq hfinal))

/-- Embedding `colorPred m₀ n₀` into `colorPred m n` whenever `m₀ ≤ m` and `n₀ ≤ n` (`1 ≤ n₀`)
by zero-extending keys and repeating slot `0` in extra slots. -/
private theorem colorPred_mono_embed {m₀ n₀ m n : ℕ} (hm : m₀ ≤ m) (hn₀ : 0 < n₀) (hn : n₀ ≤ n)
    (x : Fin (2 ^ m₀)) (S : Fin n₀ → Fin (2 ^ m₀) × Bool) :
    colorPred m n ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm)⟩
      (fun idx : Fin n =>
        let r : Fin n₀ := if h : idx.val < n₀ then ⟨idx.val, h⟩ else ⟨0, hn₀⟩
        (⟨(S r).1.val,
          lt_of_lt_of_le (S r).1.isLt (Nat.pow_le_pow_right (by omega) hm)⟩, (S r).2)) =
      colorPred m₀ n₀ x S := by
  classical
  let φ (u : Fin (2 ^ m₀)) : Fin (2 ^ m) :=
    ⟨u.val, lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega) hm)⟩
  let idxOf (idx : Fin n) : Fin n₀ := if h : idx.val < n₀ then ⟨idx.val, h⟩ else ⟨0, hn₀⟩
  rw [Bool.eq_iff_iff]
  simp only [colorPred, decide_eq_true_eq]
  set candsBig := univ.filter fun idx : Fin n => φ (S (idxOf idx)).1 ≤ φ x
  set candsSmall := univ.filter fun r : Fin n₀ => (S r).1 ≤ x
  have hmem_iff (idx : Fin n) : idx ∈ candsBig ↔ idxOf idx ∈ candsSmall := by
    simp only [candsBig, candsSmall, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hcast_idx (r : Fin n₀) : idxOf ⟨r.val, lt_of_lt_of_le r.isLt hn⟩ = r := by
    simp [idxOf, r.isLt]
  have hkmax_eq : (candsBig.sup fun idx => φ (S (idxOf idx)).1) =
      φ (candsSmall.sup fun r => (S r).1) := by
    by_cases hne : candsSmall.Nonempty
    · apply le_antisymm
      · refine Finset.sup_le fun idx hidx => ?_
        exact Finset.le_sup (f := fun r => (S r).1) ((hmem_iff idx).mp hidx)
      · obtain ⟨r, hr, hrmax⟩ := Finset.exists_max_image candsSmall (fun r => (S r).1) hne
        have heq : (S r).1 = candsSmall.sup fun r => (S r).1 :=
          le_antisymm (Finset.le_sup (f := fun r => (S r).1) hr)
            (Finset.sup_le fun r' hr' => hrmax r' hr')
        rw [← heq]
        have hbig : (⟨r.val, lt_of_lt_of_le r.isLt hn⟩ : Fin n) ∈ candsBig :=
          (hmem_iff _).mpr (by rwa [hcast_idx])
        have hle := Finset.le_sup (f := fun idx => φ (S (idxOf idx)).1) hbig
        simpa [hcast_idx] using hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hbig0 : candsBig = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun idx hidx => by
        have := (hmem_iff idx).mp hidx; simp [hne] at this
      simp [hne, hbig0, φ]; rfl
  rw [hkmax_eq]
  constructor
  · rintro ⟨idx, hidx, hkey, hcol⟩
    change φ (S (idxOf idx)).1 = φ (candsSmall.sup fun r => (S r).1) at hkey
    exact ⟨idxOf idx, (hmem_iff idx).mp hidx, Fin.ext (congrArg (Fin.val (n := 2 ^ m)) hkey), hcol⟩
  · rintro ⟨r, hr, hkey, hcol⟩
    refine ⟨⟨r.val, lt_of_lt_of_le r.isLt hn⟩, (hmem_iff _).mpr (by rwa [hcast_idx]), ?_, ?_⟩
    · change φ (S (idxOf ⟨r.val, lt_of_lt_of_le r.isLt hn⟩)).1 = φ (candsSmall.sup fun r => (S r).1)
      rw [hcast_idx, hkey]
    · change (S (idxOf ⟨r.val, lt_of_lt_of_le r.isLt hn⟩)).2 = true
      rw [hcast_idx]; exact hcol

/-- **Unconditional randomized asymmetric communication lower bound for Predecessor**
([Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008]; cf.
[Miltersen, Nisan, Safra and Wigderson, Section 4.2, Theorem 13][MiltersenNisanSafraWigderson1998]):
for any `1 ≤ r`, `1 ≤ a`, `1 ≤ b`, if a `2 * r`-round public-coin `[a, b]`-bit Alice-first protocol
solves `colorPred m n` with worst-case error at most `1 / 6`, then letting
`kA = 72 * a * r ^ 2` and `kB = 72 * b * r ^ 2`:
`m < (2 * Nat.clog 2 kB + 1) * kA ^ r ∨ n < 2 * kB ^ r`. -/
theorem colorPred_publicCoin_lower_bound {m n a b r : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (μ : PublicCoinAsym (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool a b (2 * r) true)
    (hsol : μ.Solves (1 / 6) (colorPred m n)) :
    let kA := 72 * a * r ^ 2
    let kB := 72 * b * r ^ 2
    m < (2 * Nat.clog 2 kB + 1) * kA ^ r ∨ n < 2 * kB ^ r := by
  dsimp only
  set kA := 72 * a * r ^ 2
  set kB := 72 * b * r ^ 2
  set rB := Nat.clog 2 kB
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r (by omega)
  have hkA_ge2 : 2 ≤ kA := by
    have h1 : 1 ≤ a * r ^ 2 := Nat.mul_pos ha hr2
    calc 2 ≤ 72 * 1 := by omega
      _ ≤ 72 * (a * r ^ 2) := Nat.mul_le_mul_left 72 h1
      _ = kA := by dsimp only [kA]; ring
  have hkB_ge2 : 2 ≤ kB := by
    have h1 : 1 ≤ b * r ^ 2 := Nat.mul_pos hb hr2
    calc 2 ≤ 72 * 1 := by omega
      _ ≤ 72 * (b * r ^ 2) := Nat.mul_le_mul_left 72 h1
      _ = kB := by dsimp only [kB]; ring
  by_contra hnot
  push Not at hnot
  obtain ⟨hm_ge, hn_ge⟩ := hnot
  have hm0_le : predHardM kA rB r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le hkA_ge2 r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n := (predHardN_le hkB_ge2 r).trans hn_ge
  -- Embed `(predHardM kA rB r, predHardN kB r)` into `(m, n)` via `colorPred_mono_embed`.
  let ν0 := predHardDist kA kB (by omega) (by omega) r
  let embX (x : Fin (2 ^ predHardM kA rB r)) : Fin (2 ^ m) :=
    ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm0_le)⟩
  let embY (S : Fin (predHardN kB r) → Fin (2 ^ predHardM kA rB r) × Bool) :
      Fin n → Fin (2 ^ m) × Bool :=
    fun idx =>
      let idx' : Fin (predHardN kB r) :=
        if h : idx.val < predHardN kB r then ⟨idx.val, h⟩ else ⟨0, predHardN_pos r⟩
      (embX (S idx').1, (S idx').2)
  obtain ⟨P, hP⟩ := hsol.exists_distError_le (ν0.map fun xy => (embX xy.1, embY xy.2))
  let P0 := P.comap embX embY
  have hP0_err : P0.distError ν0 (colorPred (predHardM kA rB r) (predHardN kB r)) ≤ 1 / 6 := by
    have hcomp := AsymProto.distError_comap embX embY P ν0 (colorPred m n)
    have hfn : (fun x S => colorPred m n (embX x) (embY S)) =
        colorPred (predHardM kA rB r) (predHardN kB r) :=
      funext₂ fun x S => colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le x S
    rw [hfn] at hcomp
    rw [hcomp]
    exact hP
  have hlb :=
    colorPred_hardDist_error_ge (a := a) (b := b) (by omega : 0 < kA) (by omega : 0 < kB) r P0
  -- Bound `r * √(a * log 2 / (2 * kA)) < 1 / 12` and `r * √(b * log 2 / (2 * kB)) < 1 / 12`!
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hsqrt (c : ℕ) (hc : 1 ≤ c) :
      (r : ℝ) * Real.sqrt ((c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ))) < 1 / 12 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have harg :
        (c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ)) < (1 / (12 * (r : ℝ))) ^ 2 := by
      have hcast : ((72 * c * r ^ 2 : ℕ) : ℝ) = 72 * (c : ℝ) * (r : ℝ) ^ 2 := by push_cast; ring
      rw [hcast, div_pow, one_pow, mul_pow]
      have hden : 2 * (72 * (c : ℝ) * (r : ℝ) ^ 2) = (c : ℝ) * (12 ^ 2 * (r : ℝ) ^ 2) := by ring
      rw [hden, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc_pos (pow_pos hr_pos 2)]
    have hsq : Real.sqrt ((c : ℝ) * Real.log 2 / (2 * ((72 * c * r ^ 2 : ℕ) : ℝ))) <
        1 / (12 * (r : ℝ)) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact harg
    have hmul := mul_lt_mul_of_pos_left hsq hr_pos
    have hcancel : (r : ℝ) * (1 / (12 * (r : ℝ))) = 1 / 12 := by field_simp [hr_pos.ne']
    linarith
  have hsqrt_a := hsqrt a ha
  have hsqrt_b := hsqrt b hb
  rw [mul_add] at hlb
  linarith

private def padAsymRound {X Y Z : Type*} {a b : ℕ} :
    ∀ {t : ℕ} {turn : Bool}, AsymProto X Y Z a b t turn → AsymProto X Y Z a b (t + 1) turn
  | _, _, .output z => .output z
  | _, _, .alice send next => .alice send fun m => padAsymRound (next m)
  | _, _, .bob send next => .bob send fun m => padAsymRound (next m)

private theorem run_padAsymRound {X Y Z : Type*} {a b : ℕ} :
    ∀ {t : ℕ} {turn : Bool} (P : AsymProto X Y Z a b t turn) (x : X) (y : Y),
      (padAsymRound P).run x y = P.run x y
  | _, _, .output _, _, _ => rfl
  | _, _, .alice send next, x, y => run_padAsymRound (next (send x)) x y
  | _, _, .bob send next, x, y => run_padAsymRound (next (send y)) x y

/-- **Unconditional static cell-probe lower bound for Predecessor**
([Sen and Venkatesh, Section 5, Theorem 1][SenVenkatesh2008]; cf.
[Miltersen, Nisan, Safra and Wigderson, Section 4.2, Theorem 13][MiltersenNisanSafraWigderson1998]):
for any `1 ≤ S`, `1 ≤ w`, if a `StaticCellProbe` with `S` cells of `w`-bit words answers
`colorPred m n` in `r` probes, then letting `a = max (Nat.clog 2 S) 1`,
`kA = 72 * a * (r + 1) ^ 2`, `kB = 72 * w * (r + 1) ^ 2`:
`m < (2 * Nat.clog 2 kB + 1) * kA ^ (r + 1) ∨ n < 2 * kB ^ (r + 1)`. -/
theorem colorPred_staticCellProbe_lower_bound {m n S w r : ℕ}
    (hS : 1 ≤ S) (hw : 1 ≤ w)
    (ds : StaticCellProbe (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool S w)
    (hrun : ds.RunsInProbes r)
    (hds : ∀ x T, ds.eval x T = colorPred m n x T) :
    let a := max (Nat.clog 2 S) 1
    let kA := 72 * a * (r + 1) ^ 2
    let kB := 72 * w * (r + 1) ^ 2
    m < (2 * Nat.clog 2 kB + 1) * kA ^ (r + 1) ∨ n < 2 * kB ^ (r + 1) := by
  dsimp only
  let P : AsymProto (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool
      (max (Nat.clog 2 S) 1) w (2 * (r + 1)) true :=
    padAsymRound (ds.toAsymProto hS r)
  let μP : PublicCoinAsym (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool
      (max (Nat.clog 2 S) 1) w (2 * (r + 1)) true := PMF.pure P
  have hsol : μP.Solves (1 / 6) (colorPred m n) := by
    intro x T
    have hrunP : P.run x T = colorPred m n x T := by
      rw [run_padAsymRound, ds.run_toAsymProto hS hrun x T, hds x T]
    change PMF.errorProb _ (PMF.pure P) (x, T) ≤ 1 / 6
    rw [PMF.errorProb_pure]
    simp [hrunP]
  exact colorPred_publicCoin_lower_bound (r := r + 1) (by omega) (le_max_right _ _) hw μP hsol

/-- **Exact zero-error deterministic round-elimination lower bound for Predecessor**:
for any `1 ≤ a`, `1 ≤ b`, `r : ℕ`, if a deterministic `2 * r`-round `[a, b]`-bit Alice-first
protocol solves `colorPred m n` with zero error, then
`m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r`. -/
theorem colorPred_det_lower_bound {m n a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (P : AsymProto (Fin (2 ^ m)) (Fin n → Fin (2 ^ m) × Bool) Bool a b (2 * r) true)
    (hP : ∀ x S, P.run x S = colorPred m n x S) :
    m < (2 * b + 1) * (2 ^ a) ^ r ∨ n < 2 * (2 ^ b) ^ r := by
  classical
  set kA := 2 ^ a
  set kB := 2 ^ b
  have hkA_ge2 : 2 ≤ kA := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hkB_ge2 : 2 ≤ kB := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  by_contra hnot
  push Not at hnot
  obtain ⟨hm_ge, hn_ge⟩ := hnot
  have hm0_le : predHardM kA b r ≤ m :=
    (Nat.le_add_right _ _).trans ((predHardM_le hkA_ge2 r).trans hm_ge)
  have hn0_le : predHardN kB r ≤ n := (predHardN_le hkB_ge2 r).trans hn_ge
  let embX (x : Fin (2 ^ predHardM kA b r)) : Fin (2 ^ m) :=
    ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hm0_le)⟩
  let embY (S : Fin (predHardN kB r) → Fin (2 ^ predHardM kA b r) × Bool) :
      Fin n → Fin (2 ^ m) × Bool :=
    fun idx =>
      let idx' : Fin (predHardN kB r) :=
        if h : idx.val < predHardN kB r then ⟨idx.val, h⟩ else ⟨0, predHardN_pos r⟩
      (embX (S idx').1, (S idx').2)
  have himp : ∀ (r' : ℕ)
      (Q : AsymProto (Fin (2 ^ predHardM kA b r'))
        (Fin (predHardN kB r') → Fin (2 ^ predHardM kA b r') × Bool) Bool a b (2 * r') true),
      (∀ x S, HasZeroSentinel S → Q.run x S = colorPred (predHardM kA b r') (predHardN kB r') x S) →
      False := by
    intro r'
    induction r' with
    | zero =>
        intro Q hQ
        cases Q with
        | output z =>
            have hf := hQ ⟨0, Nat.two_pow_pos 1⟩ (fun _ => (⟨0, Nat.two_pow_pos 1⟩, false))
              ⟨⟨0, by simp [predHardN]⟩, rfl⟩
            have ht := hQ ⟨0, Nat.two_pow_pos 1⟩ (fun _ => (⟨0, Nat.two_pow_pos 1⟩, true))
              ⟨⟨0, by simp [predHardN]⟩, rfl⟩
            simp only [AsymProto.run_output, predHardM, predHardN] at hf ht
            have h0 : colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩
                (fun _ => (⟨0, Nat.two_pow_pos 1⟩, false)) = false := by decide
            have h1 : colorPred 1 1 ⟨0, Nat.two_pow_pos 1⟩
                (fun _ => (⟨0, Nat.two_pow_pos 1⟩, true)) = true := by decide
            rw [h0] at hf; rw [h1] at ht; cases hf.symm.trans ht
    | succ r' ih =>
        intro Q hQ
        dsimp only [predHardM, predHardN] at Q hQ
        -- Restrict to `0`-sentinel tables `SentinelTable`.
        let SentinelTable :=
          {S : Fin (kB * predHardN kB r') → Fin (2 ^ (predHardM kA b r' + b)) × Bool //
            HasZeroSentinel S}
        let Q_alice : AsymProto (Fin kA → Fin (2 ^ (predHardM kA b r' + b)))
            (PrefixBobInput kA (Fin (2 ^ (predHardM kA b r' + b))) SentinelTable)
            Bool a b (2 * r' + 1 + 1) true :=
          Q.comap encodeBlocks (fun p => predAliceEmbedY ⟨p.1, p.2.1, p.2.2.val⟩)
        obtain ⟨Q_bob, hQ_bob⟩ := det_round_elim_alice_prefix (le_rfl : 2 ^ a ≤ kA)
          (fun x (S : SentinelTable) =>
            colorPred (predHardM kA b r' + b) (kB * predHardN kB r') x S.val)
          Q_alice (fun x i S => by
            dsimp only [Q_alice]
            rw [AsymProto.run_comap, hQ _ _ (predAliceEmbedY_hasZero _)]
            exact colorPred_aliceEmbed x i S.property)
        let SentinelSub := {S : Fin (predHardN kB r') → Fin (2 ^ predHardM kA b r') × Bool //
          HasZeroSentinel S}
        have : Nonempty SentinelSub :=
          ⟨⟨fun _ => (⟨0, Nat.two_pow_pos _⟩, false), ⟨⟨0, predHardN_pos r'⟩, rfl⟩⟩⟩
        let Q_bob' : AsymProto (Fin kB × Fin (2 ^ predHardM kA b r'))
            (Fin kB → SentinelSub) Bool a b (2 * r' + 1) false :=
          Q_bob.comap (predBobEmbedX le_rfl) (fun Svec =>
            ⟨predBobEmbedY le_rfl (predHardN_pos r') (fun j => (Svec j).val),
              predBobEmbed_hasZero le_rfl (by omega) (predHardN_pos r') (fun j =>
                  (Svec j).property)⟩)
        obtain ⟨Q_next, hQ_next⟩ := det_round_elim_bob (le_rfl : 2 ^ b ≤ kB)
          (fun x (S : SentinelSub) => colorPred (predHardM kA b r') (predHardN kB r') x S.val)
          Q_bob' (fun j x Svec => by
            dsimp only [Q_bob']
            rw [AsymProto.run_comap, hQ_bob]
            exact colorPred_bobEmbed le_rfl (predHardN_pos r') j x (Svec j).property)
        -- Lift `Q_next` back to all tables (defaulting to a `0`-sentinel table when not sentinel).
        let toSent (S : Fin (predHardN kB r') → Fin (2 ^ predHardM kA b r') × Bool) : SentinelSub :=
          if h : HasZeroSentinel S then ⟨S, h⟩
          else ⟨fun _ => (⟨0, Nat.two_pow_pos _⟩, false), ⟨⟨0, predHardN_pos r'⟩, rfl⟩⟩
        exact ih (Q_next.comap id toSent) fun x S hS => by
          rw [AsymProto.run_comap, hQ_next]
          simp [toSent, hS]
  exact himp r (P.comap embX embY) fun x S _ => by
    rw [AsymProto.run_comap, hP]
    exact colorPred_mono_embed hm0_le (predHardN_pos r) hn0_le x S

end Cslib.Communication

