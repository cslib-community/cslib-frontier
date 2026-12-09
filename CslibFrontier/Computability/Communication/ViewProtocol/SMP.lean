/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Simultaneous message passing (SMP) protocols over arbitrary view models

In the *simultaneous message passing* (SMP) model of multiparty communication over an observation
map `view : ∀ i : ι, Ω → V i`, each player `i : ι` independently computes a `msgLen i`-bit message
`send i (view i ω)` from their view and sends it to a referee, who computes the final output
`referee (fun i => send i (view i ω))` solely from the received messages (`SMPProtocol`)
[Kushilevitz and Nisan, Chapter 1][KushilevitzNisan1997],
[Babai and Kimmel][BabaiKimmel1997].

This module builds the model-independent deterministic, public-coin (`PubRandSMP`), and
private-coin (`SMPProtocol.PrivateCoin`) SMP infrastructure directly on top of `ViewProtocol` and
`Cslib.RandomizedCost`:

* **Deterministic SMP and cylinder structure:** execution (`SMPProtocol.run`), message tuples
  (`SMPProtocol.messages`), total and max per-player bit costs (`SMPProtocol.cost`,
  `SMPProtocol.maxMsgLen`), combinators (`SMPProtocol.const`, `SMPProtocol.map`,
  `SMPProtocol.comapView`, `SMPProtocol.runAll`, `SMPProtocol.liftView`), message-fiber view
  cylinders (`SMPProtocol.isViewCylinder_messages_fiber`), and the trivial NIH upper bound
  (`SMPProtocol.ecomplexityFun_nih_le_sum`).
* **Exact embedding into interactive `ViewProtocol`:** `SMPProtocol.toViewProtocolFin` (computable
  on `Fin k`), `SMPProtocol.toViewProtocolEquiv` (computable given an ordering `Fin k ≃ ι`), and
  `SMPProtocol.toViewProtocol` (for any `[Fintype ι]`), preserving execution exactly
  (`run_toViewProtocol`), total communication cost (`depth_toViewProtocol : depth = cost`), and
  leaf count (`leafCount_toViewProtocol : leafCount = 2 ^ cost`), yielding deterministic,
  public-coin, and private-coin interactive-vs-SMP inequalities and the SMP discrepancy lower
  bound (`PubRandSMP.two_mul_le_two_pow_mul_discrepancy`).
* **Public-coin and private-coin SMP:** `PubRandSMP` instantiates `Cslib.RandomizedCost`, giving
  Yao averaging and minimax duality (`PubRandSMP.ecomplexity_eq_iSup_distributionalComplexity`),
  majority error amplification (`PubRandSMP.Solves.amplify`,
  `PubRandSMP.ecomplexity_le_two_mul_mul`), refinement monotonicity, and multiparty private-coin
  SMP (`SMPProtocol.PrivateCoin`) with `PubRandSMP.ecomplexity_le_privateCoin`.

## Main definitions

* `Cslib.Communication.SMPProtocol`: deterministic view-indexed SMP protocols.
* `Cslib.Communication.SMPProtocol.messages`, `Cslib.Communication.SMPProtocol.run`,
  `Cslib.Communication.SMPProtocol.cost`, `Cslib.Communication.SMPProtocol.maxMsgLen`,
  `Cslib.Communication.SMPProtocol.const`, `Cslib.Communication.SMPProtocol.map`,
  `Cslib.Communication.SMPProtocol.comapView`, `Cslib.Communication.SMPProtocol.runAll`,
  `Cslib.Communication.SMPProtocol.liftView`.
* `Cslib.Communication.SMPProtocol.toViewProtocolFin`,
  `Cslib.Communication.SMPProtocol.toViewProtocolEquiv`,
  `Cslib.Communication.SMPProtocol.toViewProtocol`: exact embeddings into `ViewProtocol`.
* `Cslib.Communication.SMPProtocol.randomizedCost`, `Cslib.Communication.SMPProtocol.Solves`,
  `Cslib.Communication.SMPProtocol.ecomplexity`, `Cslib.Communication.SMPProtocol.ecomplexityFun`,
  `Cslib.Communication.SMPProtocol.distributionalError`,
  `Cslib.Communication.SMPProtocol.distributionalComplexity`.
* `Cslib.Communication.PubRandSMP`: public-coin SMP protocols (`PMF (SMPProtocol V Z)`), with
  `PubRandSMP.cost`, `PubRandSMP.errorProb`, `PubRandSMP.Solves`, `PubRandSMP.ecomplexity`,
  `PubRandSMP.ecomplexityFun`, and `PubRandSMP.amplify`.
* `Cslib.Communication.SMPProtocol.PrivateCoin`: private-coin multiparty SMP protocols.

## Main results

* `Cslib.Communication.SMPProtocol.isViewCylinder_messages_fiber`: every SMP message fiber is a
  view cylinder.
* `Cslib.Communication.SMPProtocol.run_toViewProtocol`,
  `Cslib.Communication.SMPProtocol.depth_toViewProtocol`,
  `Cslib.Communication.SMPProtocol.leafCount_toViewProtocol`: exact semantics, depth, and leaf
  count of the SMP-to-interactive embedding.
* `Cslib.Communication.SMPProtocol.viewComplexity_le`,
  `Cslib.Communication.PubRandSMP.viewComplexity_le`,
  `Cslib.Communication.SMPProtocol.PrivateCoin.viewComplexity_le`: interactive complexity is at
  most SMP complexity in deterministic, public-coin, and private-coin models.
* `Cslib.Communication.PubRandSMP.ecomplexity_eq_iSup_distributionalComplexity`,
  `Cslib.Communication.PubRandSMP.ecomplexityFun_eq_iSup_distributionalComplexity`: Yao's minimax
  principle for SMP protocols.
* `Cslib.Communication.PubRandSMP.Solves.amplify`,
  `Cslib.Communication.PubRandSMP.ecomplexity_le_two_mul_mul`: majority error amplification.
* `Cslib.Communication.PubRandSMP.two_mul_le_two_pow_mul_discrepancy`: discrepancy lower bound
  for public-coin SMP protocols.
* `Cslib.Communication.SMPProtocol.ecomplexityFun_nih_le_sum`: trivial NIH SMP upper bound.

## References

* [L. Babai and P. G. Kimmel, *Randomized simultaneous messages: solution of a problem of Yao in
  communication complexity*][BabaiKimmel1997]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

namespace Cslib.Communication

open Finset Probability

universe u v v' w w' r

/-- A deterministic multiparty simultaneous message passing (SMP) protocol for players indexed by
`ι` with views `V : ι → Type v` and outputs in `Z`: each player `i` independently computes a
`msgLen i`-bit message from their view `V i` and sends it to a referee, who produces the output
solely from the received message tuple. -/
structure SMPProtocol {ι : Type u} (V : ι → Type v) (Z : Type w) : Type (max u v w) where
  /-- Number of bits sent by player `i` to the referee. -/
  msgLen : ι → ℕ
  /-- Player `i`'s message encoder as a function of their view. -/
  send : ∀ i : ι, V i → BitString (msgLen i)
  /-- Referee's output function applied to the tuple of received messages. -/
  referee : (∀ i : ι, BitString (msgLen i)) → Z

namespace SMPProtocol

/-! ### Execution, cost, combinators, and view cylinders -/

section Core

variable {ι : Type u} {V : ι → Type v} {V' : ι → Type v'} {Z : Type w} {Z' : Type w'} {Ω : Type r}

/-- Tuple of messages sent by all players on input `ω` under observation map `view`. -/
@[expose] def messages (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (ω : Ω) :
    ∀ i : ι, BitString (P.msgLen i) :=
  fun i => P.send i (view i ω)

/-- Output of an SMP protocol on input `ω` under observation map `view`. -/
@[expose] def run (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (ω : Ω) : Z :=
  P.referee (P.messages view ω)

/-- Constant zero-bit SMP protocol outputting `z`. -/
@[expose] def const (z : Z) : SMPProtocol V Z where
  msgLen _ := 0
  send _ _ := Fin.elim0
  referee _ := z

/-- Total number of bits communicated by all players to the referee. -/
@[expose] def cost [Fintype ι] (P : SMPProtocol V Z) : ℕ :=
  ∑ i : ι, P.msgLen i

/-- Maximum number of bits sent by any single player. -/
@[expose] def maxMsgLen [Fintype ι] (P : SMPProtocol V Z) : ℕ :=
  Finset.univ.sup P.msgLen

@[simp] theorem messages_apply (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (ω : Ω) (i : ι) :
    P.messages view ω i = P.send i (view i ω) :=
  rfl

@[simp] theorem run_const (view : ∀ i, Ω → V i) (z : Z) (ω : Ω) :
    (const z : SMPProtocol V Z).run view ω = z :=
  rfl

@[simp] theorem cost_const [Fintype ι] (z : Z) : (const z : SMPProtocol V Z).cost = 0 := by
  simp [cost, const]

@[simp] theorem maxMsgLen_const [Fintype ι] (z : Z) :
    (const z : SMPProtocol V Z).maxMsgLen = 0 := by
  simp [maxMsgLen, const]

theorem msgLen_le_maxMsgLen [Fintype ι] (P : SMPProtocol V Z) (i : ι) :
    P.msgLen i ≤ P.maxMsgLen :=
  Finset.le_sup (f := P.msgLen) (Finset.mem_univ i)

theorem cost_le_card_mul_maxMsgLen [Fintype ι] (P : SMPProtocol V Z) :
    P.cost ≤ Fintype.card ι * P.maxMsgLen :=
  calc P.cost = ∑ i : ι, P.msgLen i := rfl
    _ ≤ ∑ _ : ι, P.maxMsgLen := Finset.sum_le_sum fun i _ => P.msgLen_le_maxMsgLen i
    _ = Fintype.card ι * P.maxMsgLen := by simp

/-- Post-process the referee's output by `g : Z → Z'`. -/
@[expose] def map (g : Z → Z') (P : SMPProtocol V Z) : SMPProtocol V Z' where
  msgLen := P.msgLen
  send := P.send
  referee m := g (P.referee m)

@[simp] theorem run_map (view : ∀ i, Ω → V i) (g : Z → Z') (P : SMPProtocol V Z) (ω : Ω) :
    (P.map g).run view ω = g (P.run view ω) :=
  rfl

@[simp] theorem cost_map [Fintype ι] (g : Z → Z') (P : SMPProtocol V Z) :
    (P.map g).cost = P.cost :=
  rfl

@[simp] theorem maxMsgLen_map [Fintype ι] (g : Z → Z') (P : SMPProtocol V Z) :
    (P.map g).maxMsgLen = P.maxMsgLen :=
  rfl

/-- Pull back an SMP protocol along per-player view maps `g : ∀ i, V' i → V i`. -/
@[expose] def comapView (g : ∀ i, V' i → V i) (P : SMPProtocol V Z) : SMPProtocol V' Z where
  msgLen := P.msgLen
  send i v' := P.send i (g i v')
  referee := P.referee

@[simp] theorem run_comapView (view' : ∀ i, Ω → V' i) (g : ∀ i, V' i → V i)
    (P : SMPProtocol V Z) (ω : Ω) :
    (P.comapView g).run view' ω = P.run (fun i ω' => g i (view' i ω')) ω :=
  rfl

@[simp] theorem cost_comapView [Fintype ι] (g : ∀ i, V' i → V i) (P : SMPProtocol V Z) :
    (P.comapView g).cost = P.cost :=
  rfl

@[simp] theorem maxMsgLen_comapView [Fintype ι] (g : ∀ i, V' i → V i) (P : SMPProtocol V Z) :
    (P.comapView g).maxMsgLen = P.maxMsgLen :=
  rfl

/-- Run `k` SMP protocols simultaneously in parallel by concatenating each player's `k` messages
and combining the `k` referee outputs via `g`. -/
@[expose] def runAll {k : ℕ} (ps : Fin k → SMPProtocol V Z) (g : (Fin k → Z) → Z') :
    SMPProtocol V Z' where
  msgLen i := ∑ t : Fin k, (ps t).msgLen i
  send i v j :=
    let p := finSigmaFinEquiv.symm j
    (ps p.1).send i v p.2
  referee m := g fun t => (ps t).referee fun i idx => m i (finSigmaFinEquiv ⟨t, idx⟩)

@[simp] theorem run_runAll (view : ∀ i, Ω → V i) {k : ℕ} (ps : Fin k → SMPProtocol V Z)
    (g : (Fin k → Z) → Z') (ω : Ω) :
    (runAll ps g).run view ω = g fun t => (ps t).run view ω := by
  simp only [runAll, run, messages]
  refine congrArg g (funext fun t => congrArg (ps t).referee (funext fun i => funext fun idx => ?_))
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem cost_runAll [Fintype ι] {k : ℕ} (ps : Fin k → SMPProtocol V Z)
    (g : (Fin k → Z) → Z') :
    (runAll ps g).cost = ∑ t : Fin k, (ps t).cost := by
  simp only [cost, runAll]
  exact Finset.sum_comm

theorem cost_runAll_le [Fintype ι] {k : ℕ} {ps : Fin k → SMPProtocol V Z} {g : (Fin k → Z) → Z'}
    {d : ℕ} (hps : ∀ t, (ps t).cost ≤ d) : (runAll ps g).cost ≤ k * d := by
  rw [cost_runAll]
  exact (Finset.sum_le_sum fun t _ => hps t).trans_eq (by simp)

/-- Lift a message encoder along a refining view map without requiring nonemptiness of the coarser
view type. -/
private noncomputable def liftViewMsg {α β Ω₀ : Type*} {n : ℕ} (u : Ω₀ → α) (v : Ω₀ → β)
    (f : β → BitString n) (a : α) : BitString n :=
  open Classical in
  if h : ∃ ω, u ω = a then f (v h.choose) else fun _ => false

private theorem liftViewMsg_apply {α β Ω₀ : Type*} {n : ℕ} {u : Ω₀ → α} {v : Ω₀ → β}
    (href : ∀ ω₁ ω₂, u ω₁ = u ω₂ → v ω₁ = v ω₂) (f : β → BitString n) (ω : Ω₀) :
    liftViewMsg u v f (u ω) = f (v ω) := by
  classical
  have hex : ∃ ω', u ω' = u ω := ⟨ω, rfl⟩
  rw [liftViewMsg, dite_eq_left hex, href hex.choose ω hex.choose_spec]

/-- Translate an SMP protocol from observation map `view₂` to `view₁` by choosing a representative
input for each view of `view₁`. When `view₁` refines `view₂`, the translated protocol preserves
execution (`run_liftView`) as well as per-player message lengths and total cost. -/
noncomputable def liftView (view₁ : ∀ i, Ω → V' i) (view₂ : ∀ i, Ω → V i) (P : SMPProtocol V Z) :
    SMPProtocol V' Z where
  msgLen := P.msgLen
  send i := liftViewMsg (view₁ i) (view₂ i) (P.send i)
  referee := P.referee

@[simp] theorem msgLen_liftView (view₁ : ∀ i, Ω → V' i) (view₂ : ∀ i, Ω → V i)
    (P : SMPProtocol V Z) : (P.liftView view₁ view₂).msgLen = P.msgLen := by
  rfl

@[simp] theorem cost_liftView [Fintype ι] (view₁ : ∀ i, Ω → V' i) (view₂ : ∀ i, Ω → V i)
    (P : SMPProtocol V Z) : (P.liftView view₁ view₂).cost = P.cost := by
  rfl

@[simp] theorem maxMsgLen_liftView [Fintype ι] (view₁ : ∀ i, Ω → V' i) (view₂ : ∀ i, Ω → V i)
    (P : SMPProtocol V Z) : (P.liftView view₁ view₂).maxMsgLen = P.maxMsgLen := by
  rfl

/-- Executing `liftView` agrees with the original SMP protocol whenever `M₁` refines `M₂`. -/
theorem run_liftView {M₁ : ViewModel.{u, v', r} ι Ω} {M₂ : ViewModel.{u, v, r} ι Ω}
    (h : M₁.Refines M₂) (P : SMPProtocol M₂.View Z) (ω : Ω) :
    (P.liftView M₁.view M₂.view).run M₁.view ω = P.run M₂.view ω := by
  change P.referee (fun i => liftViewMsg (M₁.view i) (M₂.view i) (P.send i) (M₁.view i ω)) =
    P.referee (fun i => P.send i (M₂.view i ω))
  refine congrArg P.referee (funext fun i => ?_)
  exact liftViewMsg_apply (h i) (P.send i) ω

/-! ### Message fibers as view cylinders -/

theorem messages_eq_iff {view : ∀ i, Ω → V i} {P : SMPProtocol V Z} {ω : Ω}
    {m : ∀ i, BitString (P.msgLen i)} :
    P.messages view ω = m ↔ ∀ i, P.send i (view i ω) = m i :=
  funext_iff

/-- **SMP message fibers are view cylinders**: the set of inputs producing any fixed message tuple
`m` is a view cylinder for `view`. -/
theorem isViewCylinder_messages_fiber (view : ∀ i, Ω → V i) (P : SMPProtocol V Z)
    (m : ∀ i, BitString (P.msgLen i)) :
    ViewProtocol.IsViewCylinder view {ω | P.messages view ω = m} :=
  ⟨fun i => {v | P.send i v = m i}, Set.ext fun _ => messages_eq_iff⟩

/-- The SMP output is determined by the message tuple. -/
theorem run_eq_of_messages_eq {view : ∀ i, Ω → V i} (P : SMPProtocol V Z) {ω₁ ω₂ : Ω}
    (h : P.messages view ω₁ = P.messages view ω₂) : P.run view ω₁ = P.run view ω₂ :=
  congrArg P.referee h

/-- The message space of an SMP protocol has exact cardinality `2 ^ P.cost`. -/
theorem card_messageSpace [Fintype ι] [DecidableEq ι] (P : SMPProtocol V Z) :
    Fintype.card (∀ i : ι, BitString (P.msgLen i)) = 2 ^ P.cost := by
  rw [Fintype.card_pi, cost]
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum Finset.univ P.msgLen 2

/-! ### Exact embedding into interactive `ViewProtocol` -/

/-- Sequentially broadcast players `who 0, …, who (k - 1)`'s fixed-length messages via
`ViewProtocol.sendBits`, then run `cont` on the collected tuple. -/
private def collectOrder :
    ∀ {k : ℕ} (who : Fin k → ι) (len : Fin k → ℕ),
      (∀ t, V (who t) → BitString (len t)) →
      ((∀ t : Fin k, BitString (len t)) → ViewProtocol V Z) → ViewProtocol V Z
  | 0, _, _, _, cont => cont fun t => t.elim0
  | _ + 1, who, len, send, cont =>
      ViewProtocol.sendBits (who 0) (len 0) (send 0) fun m₀ =>
        collectOrder (fun t => who t.succ) (fun t => len t.succ) (fun t => send t.succ) fun ms =>
          cont (Fin.cons m₀ ms)

private theorem run_collectOrder (view : ∀ i, Ω → V i) :
    ∀ {k : ℕ} (who : Fin k → ι) (len : Fin k → ℕ)
      (send : ∀ t, V (who t) → BitString (len t))
      (cont : (∀ t : Fin k, BitString (len t)) → ViewProtocol V Z) (ω : Ω),
      (collectOrder who len send cont).run view ω =
        (cont fun t => send t (view (who t) ω)).run view ω
  | 0, _, _, _, cont, ω => by
    rw [collectOrder]
    exact congrArg (fun f => (cont f).run view ω) (funext fun t => t.elim0)
  | _ + 1, who, len, send, cont, ω => by
    simp only [collectOrder, ViewProtocol.run_sendBits, run_collectOrder]
    have hcons :
        Fin.cons (send 0 (view (who 0) ω)) (fun t => send t.succ (view (who t.succ) ω)) =
          fun t => send t (view (who t) ω) :=
      funext fun t => by induction t using Fin.cases <;> rfl
    rw [hcons]

private theorem depth_collectOrder :
    ∀ {k : ℕ} (who : Fin k → ι) (len : Fin k → ℕ)
      (send : ∀ t, V (who t) → BitString (len t))
      (cont : (∀ t : Fin k, BitString (len t)) → ViewProtocol V Z) {d : ℕ},
      (∀ ms, (cont ms).depth = d) →
      (collectOrder who len send cont).depth = (∑ t : Fin k, len t) + d
  | 0, _, _, _, _, _, h => by simpa [collectOrder] using h fun t => t.elim0
  | _ + 1, who, len, send, cont, d, h => by
    rw [collectOrder, Fin.sum_univ_succ, add_assoc]
    exact ViewProtocol.depth_sendBits_eq fun m₀ =>
      depth_collectOrder (fun t => who t.succ) (fun t => len t.succ) (fun t => send t.succ)
        (fun ms => cont (Fin.cons m₀ ms)) fun ms => h (Fin.cons m₀ ms)

private theorem leafCount_collectOrder :
    ∀ {k : ℕ} (who : Fin k → ι) (len : Fin k → ℕ)
      (send : ∀ t, V (who t) → BitString (len t))
      (cont : (∀ t : Fin k, BitString (len t)) → ViewProtocol V Z) {L : ℕ},
      (∀ ms, (cont ms).leafCount = L) →
      (collectOrder who len send cont).leafCount = 2 ^ (∑ t : Fin k, len t) * L
  | 0, _, _, _, _, _, h => by simpa [collectOrder] using h fun t => t.elim0
  | _ + 1, who, len, send, cont, L, h => by
    rw [collectOrder, Fin.sum_univ_succ, pow_add, mul_assoc]
    exact ViewProtocol.leafCount_sendBits_eq fun m₀ =>
      leafCount_collectOrder (fun t => who t.succ) (fun t => len t.succ) (fun t => send t.succ)
        (fun ms => cont (Fin.cons m₀ ms)) fun ms => h (Fin.cons m₀ ms)

/-- Computable embedding of a `Fin k`-player SMP protocol into an interactive `ViewProtocol`:
players `0, …, k - 1` broadcast their messages in order, and the leaf outputs the referee's
value. -/
def toViewProtocolFin {k : ℕ} {V : Fin k → Type v} (P : SMPProtocol V Z) :
    ViewProtocol V Z :=
  collectOrder id P.msgLen P.send fun ms => .output (P.referee ms)

@[simp] theorem run_toViewProtocolFin {k : ℕ} {V : Fin k → Type v} (view : ∀ i : Fin k, Ω → V i)
    (P : SMPProtocol V Z) (ω : Ω) :
    P.toViewProtocolFin.run view ω = P.run view ω := by
  simp only [toViewProtocolFin, run_collectOrder, ViewProtocol.run_output]
  rfl

@[simp] theorem depth_toViewProtocolFin {k : ℕ} {V : Fin k → Type v} (P : SMPProtocol V Z) :
    P.toViewProtocolFin.depth = P.cost := by
  simpa [toViewProtocolFin, cost] using
    depth_collectOrder (V := V) (Z := Z) id P.msgLen P.send (fun ms => .output (P.referee ms))
      (d := 0) fun _ => rfl

@[simp] theorem leafCount_toViewProtocolFin {k : ℕ} {V : Fin k → Type v} (P : SMPProtocol V Z) :
    P.toViewProtocolFin.leafCount = 2 ^ P.cost := by
  simpa [toViewProtocolFin, cost] using
    leafCount_collectOrder (V := V) (Z := Z) id P.msgLen P.send (fun ms => .output (P.referee ms))
      (L := 1) fun _ => rfl

/-- Computable embedding of an SMP protocol on players `ι` into an interactive `ViewProtocol`,
given an explicit player ordering `e : Fin k ≃ ι`. -/
def toViewProtocolEquiv {k : ℕ} (e : Fin k ≃ ι) (P : SMPProtocol V Z) :
    ViewProtocol V Z :=
  collectOrder e (fun t => P.msgLen (e t)) (fun t => P.send (e t)) fun ms =>
    .output (P.referee (Equiv.piCongrLeft (fun i => BitString (P.msgLen i)) e ms))

@[simp] theorem run_toViewProtocolEquiv {k : ℕ} (e : Fin k ≃ ι) (view : ∀ i, Ω → V i)
    (P : SMPProtocol V Z) (ω : Ω) :
    (P.toViewProtocolEquiv e).run view ω = P.run view ω := by
  rw [toViewProtocolEquiv, run_collectOrder, ViewProtocol.run_output, run]
  refine congrArg P.referee (funext fun i => ?_)
  obtain ⟨t, rfl⟩ := e.surjective i
  exact Equiv.piCongrLeft_apply_apply (fun i => BitString (P.msgLen i)) e
    (fun t => P.send (e t) (view (e t) ω)) t

@[simp] theorem depth_toViewProtocolEquiv [Fintype ι] {k : ℕ} (e : Fin k ≃ ι)
    (P : SMPProtocol V Z) : (P.toViewProtocolEquiv e).depth = P.cost := by
  rw [toViewProtocolEquiv, depth_collectOrder _ _ _ _ (d := 0) fun _ => rfl, add_zero, cost]
  exact Fintype.sum_equiv e _ P.msgLen fun _ => rfl

@[simp] theorem leafCount_toViewProtocolEquiv [Fintype ι] {k : ℕ} (e : Fin k ≃ ι)
    (P : SMPProtocol V Z) : (P.toViewProtocolEquiv e).leafCount = 2 ^ P.cost := by
  rw [toViewProtocolEquiv, leafCount_collectOrder _ _ _ _ (L := 1) fun _ => rfl, mul_one, cost,
    Fintype.sum_equiv e _ P.msgLen fun _ => rfl]

/-- Embed any finite-player SMP protocol into an interactive `ViewProtocol` of identical cost
(`depth = P.cost`) and exact leaf count `2 ^ P.cost`. -/
noncomputable def toViewProtocol [Fintype ι] (P : SMPProtocol V Z) : ViewProtocol V Z :=
  P.toViewProtocolEquiv (Fintype.equivFin ι).symm

@[simp] theorem run_toViewProtocol [Fintype ι] (view : ∀ i, Ω → V i) (P : SMPProtocol V Z)
    (ω : Ω) : P.toViewProtocol.run view ω = P.run view ω :=
  P.run_toViewProtocolEquiv (Fintype.equivFin ι).symm view ω

@[simp] theorem depth_toViewProtocol [Fintype ι] (P : SMPProtocol V Z) :
    P.toViewProtocol.depth = P.cost :=
  P.depth_toViewProtocolEquiv (Fintype.equivFin ι).symm

@[simp] theorem leafCount_toViewProtocol [Fintype ι] (P : SMPProtocol V Z) :
    P.toViewProtocol.leafCount = 2 ^ P.cost :=
  P.leafCount_toViewProtocolEquiv (Fintype.equivFin ι).symm

end Core

/-! ### Deterministic, distributional, public-coin, and private-coin SMP complexity -/

section Complexity

variable {ι : Type u} {V : ι → Type v} {Z : Type w} {Ω : Type r}

/-- A deterministic SMP protocol solves relation `R` on promise set `A` under `view`. -/
@[expose] def Solves (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (R : Ω → Z → Prop)
    (A : Set Ω) : Prop :=
  ∀ ω ∈ A, R ω (P.run view ω)

theorem Solves.mono {view : ∀ i, Ω → V i} {P : SMPProtocol V Z} {R : Ω → Z → Prop} {A A' : Set Ω}
    (h : P.Solves view R A) (hA : A' ⊆ A) : P.Solves view R A' :=
  fun ω hω => h ω (hA hω)

private theorem solves_univ_iff {view : ∀ i, Ω → V i} {P : SMPProtocol V Z} {f : Ω → Z} :
    P.Solves view (fun ω z => f ω = z) Set.univ ↔ P.run view = f :=
  ⟨fun h => funext fun ω => (h ω trivial).symm, fun h ω _ => by rw [h]⟩

variable [Fintype ι]

/-- Deterministic SMP protocols as a `Cslib.RandomizedCost` model with evaluation
`SMPProtocol.run view` and worst-case cost `SMPProtocol.cost`. -/
@[expose] def randomizedCost (view : ∀ i : ι, Ω → V i) (Z : Type w) :
    RandomizedCost (SMPProtocol V Z) Ω Z where
  eval := SMPProtocol.run view
  cost := SMPProtocol.cost

variable {view : ∀ i, Ω → V i} {P : SMPProtocol V Z} {R : Ω → Z → Prop} {A A' : Set Ω}

/-- Deterministic SMP communication complexity of relation `R` on `A` under `view`. -/
noncomputable def ecomplexity (view : ∀ i, Ω → V i) (R : Ω → Z → Prop) (A : Set Ω) : ℕ∞ :=
  (randomizedCost view Z).detComplexity R A

theorem ecomplexity_le_cost (hP : P.Solves view R A) : ecomplexity view R A ≤ P.cost :=
  ENat.iInf_subtype_natCast_le hP

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity view R A ≤ k ↔ ∃ P : SMPProtocol V Z, P.Solves view R A ∧ P.cost ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity view R A ↔ ∀ P : SMPProtocol V Z, P.Solves view R A → k ≤ P.cost :=
  ENat.le_iInf_subtype_natCast_iff

theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity view R A' ≤ ecomplexity view R A :=
  ENat.iInf_subtype_natCast_mono fun _ hP ω hω => hP ω (hA hω)

/-- Refining the observation model cannot increase deterministic SMP complexity. -/
theorem ecomplexity_le_of_refines {M₁ : ViewModel.{u, v, r} ι Ω} {M₂ : ViewModel.{u, v', r} ι Ω}
    (h : M₁.Refines M₂) : ecomplexity M₁.view R A ≤ ecomplexity M₂.view R A :=
  le_ecomplexity_iff.mpr fun P hP =>
    (ecomplexity_le_cost (P := P.liftView M₁.view M₂.view) fun ω hω => by
      simpa only [run_liftView h] using hP ω hω).trans_eq (by rw [cost_liftView])

/-- Interactive deterministic communication complexity is at most deterministic SMP complexity. -/
theorem viewComplexity_le : ViewProtocol.ecomplexity view R A ≤ ecomplexity view R A :=
  le_ecomplexity_iff.mpr fun P hP =>
    (ViewProtocol.ecomplexity_le_depth (p := P.toViewProtocol) fun ω hω => by
      simpa only [run_toViewProtocol] using hP ω hω).trans_eq (by rw [depth_toViewProtocol])

/-- Deterministic SMP complexity of computing a total function `f : Ω → Z` on all inputs. -/
noncomputable abbrev ecomplexityFun (view : ∀ i, Ω → V i) (f : Ω → Z) : ℕ∞ :=
  ecomplexity view (fun ω z => f ω = z) Set.univ

variable {f : Ω → Z}

theorem ecomplexityFun_le_cost (hP : P.run view = f) : ecomplexityFun view f ≤ P.cost :=
  ENat.iInf_subtype_natCast_le_of_iff (fun _ => solves_univ_iff) hP

theorem ecomplexityFun_le_iff {k : ℕ} :
    ecomplexityFun view f ≤ k ↔ ∃ P : SMPProtocol V Z, P.run view = f ∧ P.cost ≤ k :=
  ENat.iInf_subtype_natCast_le_natCast_iff_of_iff fun _ => solves_univ_iff

theorem le_ecomplexityFun_iff {k : ℕ∞} :
    k ≤ ecomplexityFun view f ↔ ∀ P : SMPProtocol V Z, P.run view = f → k ≤ P.cost :=
  ENat.le_iInf_subtype_natCast_iff_of_iff fun _ => solves_univ_iff

/-- **Trivial NIH SMP protocol**: every function on players holding `n i`-bit private inputs has a
deterministic NIH SMP protocol of total cost `∑ i, n i` (each player sends their full input to the
referee). -/
theorem ecomplexityFun_nih_le_sum (n : ι → ℕ) (f : (∀ i, BitString (n i)) → Z) :
    ecomplexityFun (ViewModel.nih fun i => BitString (n i)).view f ≤ ∑ i : ι, n i := by
  let P : SMPProtocol (fun i => BitString (n i)) Z :=
    { msgLen := n
      send _ x := x
      referee := f }
  exact (ecomplexityFun_le_cost (P := P) rfl).trans_eq rfl

/-- Distributional error of a deterministic SMP protocol against `R` under `ν : PMF Ω`. -/
noncomputable def distributionalError (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (ν : PMF Ω)
    (R : Ω → Z → Prop) : ℝ :=
  (randomizedCost view Z).distributionalError P ν R

theorem distributionalError_eq (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (ν : PMF Ω)
    (R : Ω → Z → Prop) :
    P.distributionalError view ν R =
      PMF.errorProb (fun ω (P : SMPProtocol V Z) => R ω (P.run view ω)) ν P := by
  rfl

/-- Distributional SMP complexity of `R` under `ν` with error budget `ε`. -/
noncomputable def distributionalComplexity (view : ∀ i, Ω → V i) (ε : ℝ) (R : Ω → Z → Prop)
    (ν : PMF Ω) : ℕ∞ :=
  (randomizedCost view Z).distributionalComplexity ε R ν

variable {ε ε' : ℝ} {ν : PMF Ω}

theorem distributionalComplexity_le_cost (hP : P.distributionalError view ν R ≤ ε) :
    distributionalComplexity view ε R ν ≤ P.cost :=
  RandomizedCost.distributionalComplexity_le_cost hP

theorem le_distributionalComplexity_iff {k : ℕ∞} :
    k ≤ distributionalComplexity view ε R ν ↔
      ∀ P : SMPProtocol V Z, P.distributionalError view ν R ≤ ε → k ≤ P.cost :=
  RandomizedCost.le_distributionalComplexity_iff

theorem distributionalComplexity_le_iff {k : ℕ} :
    distributionalComplexity view ε R ν ≤ k ↔
      ∃ P : SMPProtocol V Z, P.distributionalError view ν R ≤ ε ∧ P.cost ≤ k :=
  RandomizedCost.distributionalComplexity_le_iff

theorem distributionalComplexity_anti (hε : ε ≤ ε') :
    distributionalComplexity view ε' R ν ≤ distributionalComplexity view ε R ν :=
  RandomizedCost.distributionalComplexity_anti hε

end Complexity

end SMPProtocol

/-! ### Public-coin simultaneous message passing (`PubRandSMP`) -/

/-- A public-coin multiparty simultaneous message passing protocol: a probability distribution
over deterministic SMP protocols drawn from shared randomness. -/
abbrev PubRandSMP {ι : Type u} (V : ι → Type v) (Z : Type w) : Type (max u v w) :=
  PMF (SMPProtocol V Z)

namespace PubRandSMP

variable {ι : Type u} [Fintype ι] {V : ι → Type v} {Z : Type w} {Ω : Type r}

/-- Worst-case total communication cost across the support of a public-coin SMP protocol. -/
noncomputable def cost (μ : PubRandSMP V Z) : ℕ∞ :=
  PMF.maxCost SMPProtocol.cost μ

/-- Per-input error probability of a public-coin SMP protocol against `R` under `view`. -/
noncomputable def errorProb (view : ∀ i, Ω → V i) (μ : PubRandSMP V Z) (R : Ω → Z → Prop)
    (ω : Ω) : ℝ :=
  (SMPProtocol.randomizedCost view Z).errorProb μ R ω

/-- A public-coin SMP protocol solves `R` on `A` with error at most `ε` under `view`. -/
def Solves (view : ∀ i, Ω → V i) (μ : PubRandSMP V Z) (ε : ℝ) (R : Ω → Z → Prop)
    (A : Set Ω) : Prop :=
  (SMPProtocol.randomizedCost view Z).Solves μ ε R A

/-- Public-coin SMP communication complexity of `R` on `A` with error `ε` under `view`. -/
noncomputable def ecomplexity (view : ∀ i, Ω → V i) (ε : ℝ) (R : Ω → Z → Prop)
    (A : Set Ω) : ℕ∞ :=
  (SMPProtocol.randomizedCost view Z).ecomplexity ε R A

/-- Public-coin SMP communication complexity of computing `f : Ω → Z` with error `ε`. -/
noncomputable abbrev ecomplexityFun (view : ∀ i, Ω → V i) (ε : ℝ) (f : Ω → Z) : ℕ∞ :=
  ecomplexity view ε (fun ω z => f ω = z) Set.univ

variable {view : ∀ i, Ω → V i} {μ : PubRandSMP V Z} {P : SMPProtocol V Z} {R : Ω → Z → Prop}
  {A A' : Set Ω} {ε ε' : ℝ} {ω : Ω} {ν : PMF Ω}

theorem cost_le_iff {c : ℕ∞} : μ.cost ≤ c ↔ ∀ P ∈ μ.support, (P.cost : ℕ∞) ≤ c :=
  PMF.maxCost_le_iff

theorem cost_le_cost (hP : P ∈ μ.support) : (P.cost : ℕ∞) ≤ μ.cost :=
  PMF.le_maxCost hP

@[simp] theorem cost_pure (P : SMPProtocol V Z) : cost (PMF.pure P) = P.cost :=
  PMF.maxCost_pure SMPProtocol.cost P

theorem errorProb_eq (view : ∀ i, Ω → V i) (μ : PubRandSMP V Z) (R : Ω → Z → Prop) (ω : Ω) :
    μ.errorProb view R ω =
      PMF.errorProb (fun (P : SMPProtocol V Z) ω => R ω (P.run view ω)) μ ω := by
  rfl

theorem errorProb_nonneg : 0 ≤ μ.errorProb view R ω :=
  RandomizedCost.errorProb_nonneg (C := SMPProtocol.randomizedCost view Z)

theorem errorProb_le_one : μ.errorProb view R ω ≤ 1 :=
  RandomizedCost.errorProb_le_one (C := SMPProtocol.randomizedCost view Z)

open Classical in
theorem errorProb_pure (view : ∀ i, Ω → V i) (P : SMPProtocol V Z) (R : Ω → Z → Prop) (ω : Ω) :
    errorProb view (PMF.pure P) R ω = if R ω (P.run view ω) then 0 else 1 :=
  (SMPProtocol.randomizedCost view Z).errorProb_pure P R ω

theorem solves_iff : μ.Solves view ε R A ↔ ∀ ω ∈ A, μ.errorProb view R ω ≤ ε := by
  rfl

theorem Solves.mono (h : μ.Solves view ε R A) (hε : ε ≤ ε') (hA : A' ⊆ A) :
    μ.Solves view ε' R A' :=
  RandomizedCost.Solves.mono (C := SMPProtocol.randomizedCost view Z) h hε hA

theorem solves_pure (hP : P.Solves view R A) (hε : 0 ≤ ε) : Solves view (PMF.pure P) ε R A :=
  RandomizedCost.solves_pure (C := SMPProtocol.randomizedCost view Z) hP hε

/-- **Yao averaging for SMP**: if `μ` solves `R` on `A` with error `ε`, then for every input
distribution `ν` supported on `A` some deterministic SMP protocol in `μ.support` errs with
probability at most `ε` under `ν`. -/
theorem Solves.exists_distributionalError_le (h : μ.Solves view ε R A) (ν : PMF Ω)
    (hν : ∀ ω ∈ ν.support, ω ∈ A) :
    ∃ P ∈ μ.support, P.distributionalError view ν R ≤ ε :=
  RandomizedCost.Solves.exists_distributionalError_le
    (C := SMPProtocol.randomizedCost view Z) h ν hν

theorem ecomplexity_le_cost (h : μ.Solves view ε R A) : ecomplexity view ε R A ≤ μ.cost :=
  RandomizedCost.ecomplexity_le_maxCost h

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity view ε R A ↔ ∀ μ : PubRandSMP V Z, μ.Solves view ε R A → k ≤ μ.cost :=
  RandomizedCost.le_ecomplexity_iff

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity view ε R A ≤ k ↔ ∃ μ : PubRandSMP V Z, μ.Solves view ε R A ∧ μ.cost ≤ k :=
  RandomizedCost.ecomplexity_le_iff

theorem ecomplexity_anti (hε : ε ≤ ε') : ecomplexity view ε' R A ≤ ecomplexity view ε R A :=
  RandomizedCost.ecomplexity_anti hε

theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity view ε R A' ≤ ecomplexity view ε R A :=
  RandomizedCost.ecomplexity_mono hA

theorem ecomplexity_le_smp (hε : 0 ≤ ε) :
    ecomplexity view ε R A ≤ SMPProtocol.ecomplexity view R A :=
  RandomizedCost.ecomplexity_le_detComplexity hε

/-- Refining the observation model cannot increase public-coin SMP complexity. -/
theorem ecomplexity_le_of_refines {M₁ : ViewModel.{u, v, r} ι Ω} {M₂ : ViewModel.{u, v', r} ι Ω}
    (h : M₁.Refines M₂) : ecomplexity M₁.view ε R A ≤ ecomplexity M₂.view ε R A :=
  RandomizedCost.ecomplexity_comap_le (C := SMPProtocol.randomizedCost M₁.view Z)
    (C' := SMPProtocol.randomizedCost M₂.view Z) (SMPProtocol.liftView M₁.view M₂.view) id
    (fun P ω => SMPProtocol.run_liftView h P ω)
    (fun P => (SMPProtocol.cost_liftView M₁.view M₂.view P).le) (Set.mapsTo_id A)

/-- Interactive public-coin communication complexity is at most public-coin SMP complexity. -/
theorem viewComplexity_le :
    ViewProtocol.PublicCoin.ecomplexity view ε R A ≤ ecomplexity view ε R A := by
  refine le_ecomplexity_iff.mpr fun μ hμ => ?_
  have hsol : ViewProtocol.PublicCoin.Solves view (μ.map SMPProtocol.toViewProtocol) ε R A :=
    ViewProtocol.PublicCoin.solves_iff.mpr fun ω hω => by
      have hω' : μ.errorProb view R ω ≤ ε := solves_iff.mp hμ ω hω
      rw [errorProb_eq, PMF.errorProb] at hω'
      rw [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, PMF.toOuterMeasure_map_apply]
      simpa only [Set.preimage_ofPred_eq, SMPProtocol.run_toViewProtocol] using hω'
  have hdepth : ViewProtocol.PublicCoin.depth (μ.map SMPProtocol.toViewProtocol) ≤ μ.cost :=
    ViewProtocol.PublicCoin.depth_le_iff.mpr fun p hp => by
      obtain ⟨P, hP, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      rw [P.depth_toViewProtocol]
      exact cost_le_cost hP
  exact (ViewProtocol.PublicCoin.ecomplexity_le_depth hsol).trans hdepth

/-- **Discrepancy lower bound for public-coin SMP**: if a public-coin SMP protocol of total cost
at most `c` computes `f : Ω → Bool` with error at most `1 / 2 - γ`, then
`2 γ ≤ 2 ^ c · disc_ν(f)` for every input distribution `ν`. -/
theorem two_mul_le_two_pow_mul_discrepancy [Fintype Ω] {f : Ω → Bool} {γ : ℝ} {c : ℕ}
    (h : ecomplexityFun view (1 / 2 - γ) f ≤ c) (ν : PMF Ω) :
    2 * γ ≤ 2 ^ c * ViewProtocol.discrepancy view ν f :=
  ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy (viewComplexity_le.trans h) ν

theorem distributionalComplexity_le_ecomplexity (hν : ∀ ω ∈ ν.support, ω ∈ A) :
    SMPProtocol.distributionalComplexity view ε R ν ≤ ecomplexity view ε R A :=
  RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- Minimax converse for SMP on a finite promise set `A` with nonempty output type `Z`. -/
theorem ecomplexity_le_of_forall_distributionalComplexity_le [Finite A] [Nonempty Z] {c : ℕ}
    (h : ∀ ν : PMF Ω, (∀ ω ∈ ν.support, ω ∈ A) →
      SMPProtocol.distributionalComplexity view ε R ν ≤ c) :
    ecomplexity view ε R A ≤ c :=
  RandomizedCost.ecomplexity_le_of_forall_distributionalComplexity_le
    ⟨SMPProtocol.const (Classical.arbitrary Z),
      (SMPProtocol.cost_const (V := V) (Classical.arbitrary Z)).le.trans (Nat.zero_le c)⟩ h

/-- **Yao's minimax principle for SMP**: on a finite promise set `A` with nonempty output type `Z`,
public-coin SMP complexity equals the supremum of distributional SMP complexities over all input
distributions supported on `A`. -/
theorem ecomplexity_eq_iSup_distributionalComplexity [Finite A] [Nonempty Z] :
    ecomplexity view ε R A =
      ⨆ (ν : PMF Ω) (_ : ∀ ω ∈ ν.support, ω ∈ A),
        SMPProtocol.distributionalComplexity view ε R ν :=
  RandomizedCost.ecomplexity_eq_iSup_distributionalComplexity
    ⟨SMPProtocol.const (Classical.arbitrary Z), SMPProtocol.cost_const _⟩

/-- **Yao's minimax principle for SMP** computing a total function on a finite input space `Ω`. -/
theorem ecomplexityFun_eq_iSup_distributionalComplexity [Finite Ω] [Nonempty Z] (f : Ω → Z) :
    ecomplexityFun view ε f =
      ⨆ ν : PMF Ω, SMPProtocol.distributionalComplexity view ε (fun ω z => f ω = z) ν :=
  RandomizedCost.ecomplexityFun_eq_iSup_distributionalComplexity
    ⟨SMPProtocol.const (Classical.arbitrary Z), SMPProtocol.cost_const _⟩ f

/-! ### Majority error amplification for SMP -/

/-- Strict majority of `2 r` independent runs of a Boolean public-coin SMP protocol `μ`. -/
noncomputable def amplify (μ : PubRandSMP V Bool) (r : ℕ) : PubRandSMP V Bool :=
  (PMF.iid μ (2 * r)).map fun ps => SMPProtocol.runAll ps (BitString.strictMajorityOn Finset.univ)

theorem cost_amplify_le {μ : PubRandSMP V Bool} {c : ℕ} (hμ : μ.cost ≤ c) (r : ℕ) :
    (μ.amplify r).cost ≤ 2 * r * c :=
  (SMPProtocol.randomizedCost (Ω := PEmpty.{1}) (fun _ => PEmpty.elim) Bool).maxCost_amplify_le
    (runAll := @SMPProtocol.runAll ι V Bool Bool) SMPProtocol.cost_runAll_le hμ r

theorem Solves.amplify {μ : PubRandSMP V Bool} {f : Ω → Bool}
    (hμ : μ.Solves view ε (fun ω b => f ω = b) A) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (μ.amplify r).Solves view ((4 * ε * (1 - ε)) ^ r) (fun ω b => f ω = b) A :=
  RandomizedCost.Solves.amplify (C := SMPProtocol.randomizedCost view Bool)
    (runAll := @SMPProtocol.runAll ι V Bool Bool)
    (fun ps g ω => SMPProtocol.run_runAll view ps g ω) hμ hε r

theorem ecomplexity_le_two_mul_mul {f : Ω → Bool} (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity view ((4 * ε * (1 - ε)) ^ r) (fun ω b => f ω = b) A ≤
      2 * r * ecomplexity view ε (fun ω b => f ω = b) A :=
  RandomizedCost.ecomplexity_le_two_mul_mul (C := SMPProtocol.randomizedCost view Bool)
    (runAll := @SMPProtocol.runAll ι V Bool Bool)
    (fun ps g ω => SMPProtocol.run_runAll view ps g ω) SMPProtocol.cost_runAll_le
    ⟨SMPProtocol.const true, SMPProtocol.cost_const true⟩ hε r

end PubRandSMP

/-! ### Private-coin simultaneous message passing (`SMPProtocol.PrivateCoin`) -/

namespace SMPProtocol

/-- A multiparty private-coin SMP protocol in which player `i` holds `r i` uniformly random
private bits alongside their view `V i` and sends a `msgLen i`-bit message to the referee. -/
abbrev PrivateCoin {ι : Type u} (V : ι → Type v) (r : ι → ℕ) (Z : Type w) : Type (max u v w) :=
  SMPProtocol (fun i => V i × BitString (r i)) Z

namespace PrivateCoin

variable {ι : Type u} {V : ι → Type v} {Z : Type w} {Ω : Type r} {r : ι → ℕ}

/-- Fix every player's private random bits to `coins : ∀ i, BitString (r i)` to obtain a
deterministic SMP protocol. -/
@[expose] def fix (P : PrivateCoin V r Z) (coins : ∀ i, BitString (r i)) : SMPProtocol V Z :=
  P.comapView fun i v => (v, coins i)

@[simp] theorem run_fix (view : ∀ i, Ω → V i) (P : PrivateCoin V r Z)
    (coins : ∀ i, BitString (r i)) (ω : Ω) :
    (P.fix coins).run view ω = P.run (fun i ω' => (view i ω', coins i)) ω :=
  rfl

@[simp] theorem cost_fix [Fintype ι] (P : PrivateCoin V r Z) (coins : ∀ i, BitString (r i)) :
    (P.fix coins).cost = P.cost :=
  rfl

/-- Simulate a private-coin SMP protocol using shared public randomness by drawing all players'
private coins uniformly from public coins. -/
noncomputable def toPubRandSMP [Fintype ι] [DecidableEq ι] (P : PrivateCoin V r Z) :
    PubRandSMP V Z :=
  (PMF.uniformOfFintype (∀ i, BitString (r i))).map P.fix

/-- Embed a private-coin SMP protocol into an interactive private-coin `ViewProtocol`. -/
noncomputable def toViewPrivateCoin [Fintype ι] (P : PrivateCoin V r Z) :
    ViewProtocol.PrivateCoin V r Z :=
  P.toViewProtocol

/-- Per-input error probability of a private-coin SMP protocol over all players' independent
uniform private coins. -/
noncomputable def errorProb [Fintype ι] [DecidableEq ι] (view : ∀ i, Ω → V i)
    (P : PrivateCoin V r Z) (R : Ω → Z → Prop) (ω : Ω) : ℝ :=
  PMF.errorProb (fun (coins : ∀ i, BitString (r i)) ω =>
    R ω ((P.fix coins).run view ω)) (PMF.uniformOfFintype (∀ i, BitString (r i))) ω

/-- A private-coin SMP protocol solves `R` on promise set `A` with error at most `ε`. -/
def Solves [Fintype ι] [DecidableEq ι] (view : ∀ i, Ω → V i) (P : PrivateCoin V r Z) (ε : ℝ)
    (R : Ω → Z → Prop) (A : Set Ω) : Prop :=
  ∀ ω ∈ A, P.errorProb view R ω ≤ ε

/-- Multiparty private-coin SMP complexity of `R` on `A` with error `ε`. -/
noncomputable def ecomplexity [Fintype ι] [DecidableEq ι] (view : ∀ i, Ω → V i) (ε : ℝ)
    (R : Ω → Z → Prop) (A : Set Ω) : ℕ∞ :=
  ⨅ (r : ι → ℕ) (P : {P : PrivateCoin V r Z // P.Solves view ε R A}), (P.val.cost : ℕ∞)

/-- Multiparty private-coin SMP complexity of computing `f : Ω → Z` with error `ε`. -/
noncomputable abbrev ecomplexityFun [Fintype ι] [DecidableEq ι] (view : ∀ i, Ω → V i) (ε : ℝ)
    (f : Ω → Z) : ℕ∞ :=
  ecomplexity view ε (fun ω z => f ω = z) Set.univ

theorem toViewPrivateCoin_eq [Fintype ι] (P : PrivateCoin V r Z) :
    P.toViewPrivateCoin = P.toViewProtocol := by
  rfl

@[simp] theorem depth_toViewPrivateCoin [Fintype ι] (P : PrivateCoin V r Z) :
    P.toViewPrivateCoin.depth = P.cost :=
  P.depth_toViewProtocol

variable [Fintype ι] [DecidableEq ι] {view : ∀ i, Ω → V i} {P : PrivateCoin V r Z}
  {R : Ω → Z → Prop} {A A' : Set Ω} {ε ε' : ℝ} {ω : Ω}

theorem toPubRandSMP_eq (P : PrivateCoin V r Z) :
    P.toPubRandSMP = (PMF.uniformOfFintype (∀ i, BitString (r i))).map P.fix := by
  rfl

theorem errorProb_eq (view : ∀ i, Ω → V i) (P : PrivateCoin V r Z) (R : Ω → Z → Prop) (ω : Ω) :
    P.errorProb view R ω =
      PMF.errorProb (fun (coins : ∀ i, BitString (r i)) ω =>
        R ω ((P.fix coins).run view ω)) (PMF.uniformOfFintype (∀ i, BitString (r i))) ω := by
  rfl

theorem solves_iff : P.Solves view ε R A ↔ ∀ ω ∈ A, P.errorProb view R ω ≤ ε := by
  rfl

@[simp] theorem errorProb_toPubRandSMP (view : ∀ i, Ω → V i) (P : PrivateCoin V r Z)
    (R : Ω → Z → Prop) (ω : Ω) :
    P.toPubRandSMP.errorProb view R ω = P.errorProb view R ω := by
  simp [PubRandSMP.errorProb_eq, toPubRandSMP, errorProb, PMF.errorProb]

theorem cost_toPubRandSMP_le (P : PrivateCoin V r Z) : P.toPubRandSMP.cost ≤ P.cost :=
  PMF.maxCost_map_le_of_le SMPProtocol.cost P.fix _ fun coins _ => (P.cost_fix coins).le

theorem Solves.toPubRandSMP (h : P.Solves view ε R A) : P.toPubRandSMP.Solves view ε R A :=
  PubRandSMP.solves_iff.mpr fun ω hω => (errorProb_toPubRandSMP view P R ω).trans_le (h ω hω)

@[simp] theorem errorProb_toViewPrivateCoin (view : ∀ i, Ω → V i) (P : PrivateCoin V r Z)
    (R : Ω → Z → Prop) (ω : Ω) :
    ViewProtocol.PrivateCoin.errorProb view P.toViewPrivateCoin R ω = P.errorProb view R ω := by
  simp only [ViewProtocol.PrivateCoin.errorProb_eq, errorProb_eq, PMF.errorProb,
    ViewProtocol.PrivateCoin.run_fix, toViewPrivateCoin_eq, run_toViewProtocol, run_fix]

theorem Solves.toViewPrivateCoin (h : P.Solves view ε R A) :
    ViewProtocol.PrivateCoin.Solves view P.toViewPrivateCoin ε R A :=
  ViewProtocol.PrivateCoin.solves_iff.mpr fun ω hω =>
    (errorProb_toViewPrivateCoin view P R ω).trans_le (h ω hω)

theorem Solves.mono (h : P.Solves view ε R A) (hε : ε ≤ ε') (hA : A' ⊆ A) :
    P.Solves view ε' R A' :=
  fun ω hω => (h ω (hA hω)).trans hε

/-- A deterministic SMP protocol ignoring private coins solves `R` with any nonnegative error. -/
theorem solves_of_det {p : SMPProtocol V Z} (hp : p.Solves view R A) (hε : 0 ≤ ε) :
    Solves (r := r) view (p.comapView (V' := fun i => V i × BitString (r i)) fun _ => Prod.fst)
      ε R A := by
  intro ω hω
  let Q : PrivateCoin V r Z :=
    p.comapView (V' := fun i => V i × BitString (r i)) fun _ => Prod.fst
  change Q.errorProb view R ω ≤ ε
  rw [errorProb, PMF.errorProb]
  have hempty : {coins : ∀ i, BitString (r i) | ¬ R ω ((Q.fix coins).run view ω)} = ∅ := by
    ext coins
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, run_fix, Q,
      run_comapView]
    exact hp ω hω
  rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  exact hε

theorem ecomplexity_le_cost (h : P.Solves view ε R A) : ecomplexity view ε R A ≤ P.cost :=
  (iInf_le _ r).trans (ENat.iInf_subtype_natCast_le h)

theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity view ε R A ↔
      ∀ (r : ι → ℕ) (P : PrivateCoin V r Z), P.Solves view ε R A → k ≤ P.cost := by
  simp only [ecomplexity, le_iInf_iff, Subtype.forall]

theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity view ε R A ≤ k ↔
      ∃ (r : ι → ℕ) (P : PrivateCoin V r Z), P.Solves view ε R A ∧ P.cost ≤ k := by
  simp only [ecomplexity, ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast, Subtype.exists,
    exists_prop]

theorem ecomplexity_anti (hε : ε ≤ ε') : ecomplexity view ε' R A ≤ ecomplexity view ε R A :=
  le_ecomplexity_iff.mpr fun _ _ hP => ecomplexity_le_cost (hP.mono hε subset_rfl)

theorem ecomplexity_mono (hA : A' ⊆ A) : ecomplexity view ε R A' ≤ ecomplexity view ε R A :=
  le_ecomplexity_iff.mpr fun _ _ hP => ecomplexity_le_cost (hP.mono le_rfl hA)

theorem ecomplexity_le_smp (hε : 0 ≤ ε) :
    ecomplexity view ε R A ≤ SMPProtocol.ecomplexity view R A :=
  SMPProtocol.le_ecomplexity_iff.mpr fun _ hp =>
    (ecomplexity_le_cost (r := fun _ => 0) (solves_of_det hp hε)).trans_eq rfl

/-- Interactive private-coin complexity is at most private-coin SMP complexity. -/
theorem viewComplexity_le :
    ViewProtocol.PrivateCoin.ecomplexity view ε R A ≤ ecomplexity view ε R A :=
  le_ecomplexity_iff.mpr fun _ P hP =>
    (ViewProtocol.PrivateCoin.ecomplexity_le_depth hP.toViewPrivateCoin).trans_eq
      (congrArg Nat.cast P.depth_toViewPrivateCoin)

/-- Refining the observation model cannot increase private-coin SMP complexity. -/
theorem ecomplexity_le_of_refines {M₁ : ViewModel.{u, v, r} ι Ω} {M₂ : ViewModel.{u, v', r} ι Ω}
    (h : M₁.Refines M₂) : ecomplexity M₁.view ε R A ≤ ecomplexity M₂.view ε R A := by
  refine le_ecomplexity_iff.mpr fun r P hP => ?_
  have href : (M₁.addPrivateCoins r).Refines (M₂.addPrivateCoins r) := by
    intro i p₁ p₂ hp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    exact Prod.ext (h i p₁.1 p₂.1 h1) h2
  let Q : PrivateCoin M₁.View r Z :=
    SMPProtocol.liftView (M₁.addPrivateCoins r).view (M₂.addPrivateCoins r).view P
  have hQ_run (coins : ∀ i, BitString (r i)) (ω : Ω) :
      (Q.fix coins).run M₁.view ω = (P.fix coins).run M₂.view ω := by
    exact SMPProtocol.run_liftView href P (ω, coins)
  have hQ : Q.Solves M₁.view ε R A := fun ω hω => by
    have herr : Q.errorProb M₁.view R ω = P.errorProb M₂.view R ω := by
      simp only [errorProb, PMF.errorProb, hQ_run]
    exact herr.trans_le (hP ω hω)
  exact (ecomplexity_le_cost hQ).trans_eq (congrArg Nat.cast (SMPProtocol.cost_liftView _ _ P))

end PrivateCoin

end SMPProtocol

/-- Public coins can replace private coins in simultaneous message passing. -/
theorem PubRandSMP.ecomplexity_le_privateCoin {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : ι → Type v} {Z : Type w} {Ω : Type r} {view : ∀ i, Ω → V i}
    {ε : ℝ} {R : Ω → Z → Prop} {A : Set Ω} :
    PubRandSMP.ecomplexity view ε R A ≤ SMPProtocol.PrivateCoin.ecomplexity view ε R A :=
  SMPProtocol.PrivateCoin.le_ecomplexity_iff.mpr fun _ P hP =>
    (PubRandSMP.ecomplexity_le_cost hP.toPubRandSMP).trans P.cost_toPubRandSMP_le

end Cslib.Communication
