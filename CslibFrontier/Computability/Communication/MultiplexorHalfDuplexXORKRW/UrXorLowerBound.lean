/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.MultiplexorHalfDuplexXORKRW.XORKRW
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Communication.DenseRestriction
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform

/-!
# Unconditional `(3/2) n - O(log n)` lower bound for `U_n ⊞ KW_g`

Proves the unconditional communication lower bound of [MihajlinSmal2021] for the unshared vector
XOR-composition `urXorFuncCompose` (`U_n ⊞ KW_g`) and transfers it to `krwURFuncCompose`
(`U_n ⋄_{KRW} KW_G`) via `ecomplexity_urXorFuncCompose_le_krwURFuncCompose`.

Rather than formalizing partially half-duplex protocols and domain-graph pruning as in
[MihajlinSmal2021], the proof adapts the dense-restriction walk and auxiliary-formula predictor
method of [ChukhinKulikovMihajlinSmal2026] to the rejection-free relation `urXorFuncCompose`:
1. `Protocol.le_ecomplexity_of_dense` at `t = n - 1` reduces the problem to ruling out depth-`≤ d`
   protocols on subsets `X ⊆ BitString n × BitString n` of size `|X| ≥ 2 ^ (n + 1)`.
2. A protocol of depth `≤ d` solving `urXorFuncCompose n g` on `X × X` induces a depth-`d`
   binary skeleton (`UrXorSkel`) whose leaves split on one input coordinate `Fin n ⊕ Fin n` into
   at most two auxiliary slots `p_c`, referencing at most `2 ^ (d + 1)` distinct values `c` and
   predicting `x + g y` everywhere on `X`.
3. For each fixed `y` and candidate value `v`, at most `2 ^ (d + 1)` strings `x` can match `x + v`
   within the skeleton's auxiliary support. Applying the multiplicative Chernoff bound
   (`PMF.pi_sum_ge_one_add_mul_of_le_one`) and a union bound over skeletons yields an explicit
   function `g : BitString n → BitString n` with
   `CC(urXorFuncCompose n g) ≥ n + (n - Nat.clog 2 n - 5) / 2` for every `n ≥ 16`.

## Main results

* `Cslib.Communication.exists_urXorFuncCompose_dense_ecomplexity_ge`: dense-subset protocol
  depth lower bound for `urXorFuncCompose` when `16 ≤ n` and `2 * d + Nat.clog 2 n + 5 ≤ n`.
* `Cslib.Communication.exists_urXorFuncCompose_ecomplexity_ge`: unconditional
  `(3 / 2) n - (1 / 2) ⌈log₂ n⌉ - O(1)` lower bound on `CC(urXorFuncCompose n g)` for `16 ≤ n`.
* `Cslib.Communication.exists_krwURFuncCompose_ecomplexity_ge`: transferred lower bound on
  `CC(krwURFuncCompose n (urXorScalarFn _ g))` for `16 ≤ n`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin, and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026]
* [I. Mihajlin and A. V. Smal, *Toward Better Depth Lower Bounds: The XOR-KRW
  Conjecture*][MihajlinSmal2021]
-/

public section

namespace Cslib.Communication

open Cslib.Probability
open scoped BigOperators

section

private inductive LeafSlot (n : ℕ) : Type where
  | const (b : Bool)
  | aux (c : BitString n)
  deriving DecidableEq

private def LeafSlot.eval {n : ℕ} (p : BitString n → Bool) : LeafSlot n → Bool
  | .const b => b
  | .aux c => p c

private def LeafSlot.auxSupport {n : ℕ} : LeafSlot n → Finset (BitString n)
  | .const _ => ∅
  | .aux c => {c}

private theorem LeafSlot.card_auxSupport_le {n : ℕ} (s : LeafSlot n) :
    s.auxSupport.card ≤ 1 := by
  cases s
  · simp [LeafSlot.auxSupport]
  · simp [LeafSlot.auxSupport]

private theorem LeafSlot.eval_eq_of_eqOn {n : ℕ} {s : LeafSlot n} {p p' : BitString n → Bool}
    (h : ∀ c ∈ s.auxSupport, p c = p' c) : s.eval p = s.eval p' := by
  cases s with
  | const _ => rfl
  | aux c => exact h c (by simp [LeafSlot.auxSupport])

private def leafSlotEquiv (n : ℕ) : LeafSlot n ≃ Bool ⊕ BitString n where
  toFun := fun
    | .const b => .inl b
    | .aux c => .inr c
  invFun := Sum.elim LeafSlot.const LeafSlot.aux
  left_inv := fun x => by
    cases x
    · rfl
    · rfl
  right_inv := fun x => by
    cases x
    · rfl
    · rfl

@[instance_reducible] private def fintypeLeafSlot (n : ℕ) : Fintype (LeafSlot n) :=
  Fintype.ofEquiv (Bool ⊕ BitString n) (leafSlotEquiv n).symm

attribute [local instance] fintypeLeafSlot

private theorem card_leafSlot (n : ℕ) :
    Fintype.card (LeafSlot n) = 2 + 2 ^ n := by
  rw [Fintype.card_congr (leafSlotEquiv n), Fintype.card_sum, Fintype.card_bool, BitString.card]

private inductive LeafAction (n : ℕ) : Type where
  | const (b : Bool)
  | split (coord : Fin n ⊕ Fin n) (q0 q1 : LeafSlot n)
  deriving DecidableEq

private def coordBit {n : ℕ} (z : BitString n × BitString n) : Fin n ⊕ Fin n → Bool
  | .inl i => z.1 i
  | .inr j => z.2 j

private theorem coordBit_differsAt_iff {n : ℕ} {a b : BitString n × BitString n}
    {coord : Fin n ⊕ Fin n} :
    coordBit a coord ≠ coordBit b coord ↔
      match coord with
      | .inl i => DiffersAt a.1 b.1 i
      | .inr j => DiffersAt a.2 b.2 j := by
  cases coord
  · simp [coordBit, DiffersAt]
  · simp [coordBit, DiffersAt]

private def LeafAction.eval {n : ℕ} (z : BitString n × BitString n) (p : BitString n → Bool) :
    LeafAction n → Bool
  | .const b => b
  | .split coord q0 q1 => cond (coordBit z coord) (q1.eval p) (q0.eval p)

private def LeafAction.auxSupport {n : ℕ} : LeafAction n → Finset (BitString n)
  | .const _ => ∅
  | .split _ q0 q1 => q0.auxSupport ∪ q1.auxSupport

private theorem LeafAction.card_auxSupport_le {n : ℕ} (a : LeafAction n) :
    a.auxSupport.card ≤ 2 := by
  cases a with
  | const _ => simp [LeafAction.auxSupport]
  | split _ q0 q1 =>
    have h0 := q0.card_auxSupport_le
    have h1 := q1.card_auxSupport_le
    exact (Finset.card_union_le _ _).trans (by omega)

private theorem LeafAction.eval_eq_of_eqOn {n : ℕ} {a : LeafAction n}
    {z : BitString n × BitString n}
    {p p' : BitString n → Bool} (h : ∀ c ∈ a.auxSupport, p c = p' c) :
    a.eval z p = a.eval z p' := by
  cases a with
  | const _ => rfl
  | split coord q0 q1 =>
    have h0 : q0.eval p = q0.eval p' :=
      LeafSlot.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_left _ hc)
    have h1 : q1.eval p = q1.eval p' :=
      LeafSlot.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_right _ hc)
    simp only [LeafAction.eval, h0, h1]

private def leafActionEquiv (n : ℕ) :
    LeafAction n ≃ Bool ⊕ ((Fin n ⊕ Fin n) × LeafSlot n × LeafSlot n) where
  toFun := fun
    | .const b => .inl b
    | .split coord q0 q1 => .inr (coord, q0, q1)
  invFun := fun
    | .inl b => .const b
    | .inr (coord, q0, q1) => .split coord q0 q1
  left_inv := fun x => by
    cases x
    · rfl
    · rfl
  right_inv := fun x => by
    rcases x with b | ⟨coord, q0, q1⟩
    · rfl
    · rfl

@[instance_reducible] private def fintypeLeafAction (n : ℕ) : Fintype (LeafAction n) :=
  Fintype.ofEquiv (Bool ⊕ ((Fin n ⊕ Fin n) × LeafSlot n × LeafSlot n)) (leafActionEquiv n).symm

attribute [local instance] fintypeLeafAction

private theorem card_leafAction (n : ℕ) :
    Fintype.card (LeafAction n) = 2 + (n + n) * (2 + 2 ^ n) ^ 2 := by
  rw [Fintype.card_congr (leafActionEquiv n), Fintype.card_sum, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, card_leafSlot, sq]

private inductive UrXorSkel (n : ℕ) : ℕ → Type where
  | leaf (act : LeafAction n) : UrXorSkel n 0
  | and {k : ℕ} (left right : UrXorSkel n k) : UrXorSkel n (k + 1)
  | or {k : ℕ} (left right : UrXorSkel n k) : UrXorSkel n (k + 1)

private def UrXorSkel.eval {n : ℕ} :
    ∀ {d : ℕ}, UrXorSkel n d → (BitString n × BitString n) → (BitString n → Bool) → Bool
  | _, .leaf act, z, p => act.eval z p
  | _, .and l r, z, p => l.eval z p && r.eval z p
  | _, .or l r, z, p => l.eval z p || r.eval z p

private def UrXorSkel.auxSupport {n : ℕ} : ∀ {d : ℕ}, UrXorSkel n d → Finset (BitString n)
  | _, .leaf act => act.auxSupport
  | _, .and l r => l.auxSupport ∪ r.auxSupport
  | _, .or l r => l.auxSupport ∪ r.auxSupport

private theorem UrXorSkel.card_auxSupport_le {n : ℕ} : ∀ {d : ℕ} (s : UrXorSkel n d),
    s.auxSupport.card ≤ 2 ^ (d + 1)
  | 0, .leaf act => by
    simpa [UrXorSkel.auxSupport] using act.card_auxSupport_le
  | d + 1, .and l r => by
    have hl := l.card_auxSupport_le
    have hr := r.card_auxSupport_le
    refine (Finset.card_union_le _ _).trans ?_
    rw [pow_succ']
    omega
  | d + 1, .or l r => by
    have hl := l.card_auxSupport_le
    have hr := r.card_auxSupport_le
    refine (Finset.card_union_le _ _).trans ?_
    rw [pow_succ']
    omega

private theorem UrXorSkel.eval_eq_of_eqOn {n : ℕ} : ∀ {d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {p p' : BitString n → Bool},
    (∀ c ∈ s.auxSupport, p c = p' c) → s.eval z p = s.eval z p'
  | 0, .leaf act, _, _, _, h => LeafAction.eval_eq_of_eqOn h
  | _ + 1, .and l r, _, _, _, h => by
    simp only [UrXorSkel.eval]
    rw [l.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_left _ hc),
      r.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_right _ hc)]
  | _ + 1, .or l r, _, _, _, h => by
    simp only [UrXorSkel.eval]
    rw [l.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_left _ hc),
      r.eval_eq_of_eqOn fun c hc => h c (Finset.mem_union_right _ hc)]

private def urXorSkelSuccEquiv (n k : ℕ) :
    UrXorSkel n (k + 1) ≃ Bool × UrXorSkel n k × UrXorSkel n k where
  toFun := fun
    | .and l r => (true, l, r)
    | .or l r => (false, l, r)
  invFun := fun (b, l, r) => if b then .and l r else .or l r
  left_inv := fun s => by
    cases s
    · rfl
    · rfl
  right_inv := fun (b, l, r) => by
    cases b
    · rfl
    · rfl

@[instance_reducible] private def fintypeUrXorSkel (n : ℕ) : ∀ d : ℕ, Fintype (UrXorSkel n d)
  | 0 =>
    Fintype.ofEquiv (LeafAction n)
      { toFun := UrXorSkel.leaf
        invFun := fun (.leaf act) => act
        left_inv := fun _ => rfl
        right_inv := fun (.leaf _) => rfl }
  | d + 1 =>
    letI := fintypeUrXorSkel n d
    Fintype.ofEquiv (Bool × UrXorSkel n d × UrXorSkel n d) (urXorSkelSuccEquiv n d).symm

attribute [local instance] fintypeUrXorSkel

private theorem two_mul_card_urXorSkel_le (n : ℕ) : ∀ d : ℕ,
    2 * Fintype.card (UrXorSkel n d) ≤ (2 * Fintype.card (LeafAction n)) ^ (2 ^ d)
  | 0 => by
    let e : UrXorSkel n 0 ≃ LeafAction n :=
      { toFun := fun (.leaf act) => act
        invFun := UrXorSkel.leaf
        left_inv := fun (.leaf _) => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, pow_zero, pow_one]
  | d + 1 => by
    have hcard : Fintype.card (UrXorSkel n (d + 1)) = 2 * Fintype.card (UrXorSkel n d) ^ 2 := by
      rw [Fintype.card_congr (urXorSkelSuccEquiv n d), Fintype.card_prod, Fintype.card_bool,
        Fintype.card_prod, sq]
    have ih := two_mul_card_urXorSkel_le n d
    rw [hcard, show 2 * (2 * Fintype.card (UrXorSkel n d) ^ 2) =
      (2 * Fintype.card (UrXorSkel n d)) ^ 2 by ring]
    calc (2 * Fintype.card (UrXorSkel n d)) ^ 2
        ≤ ((2 * Fintype.card (LeafAction n)) ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = (2 * Fintype.card (LeafAction n)) ^ (2 ^ (d + 1)) := by
          rw [← pow_mul, ← pow_succ]

private def UrXorSkel.pad {n : ℕ} (s : UrXorSkel n 0) : ∀ d : ℕ, UrXorSkel n d
  | 0 => s
  | d + 1 => .and (s.pad d) (s.pad d)

private theorem UrXorSkel.eval_pad {n : ℕ} (s : UrXorSkel n 0) (z : BitString n × BitString n)
    (p : BitString n → Bool) : ∀ d : ℕ, (s.pad d).eval z p = s.eval z p
  | 0 => rfl
  | d + 1 => by
    simp [UrXorSkel.pad, UrXorSkel.eval, s.eval_pad z p d]

open Classical in
private noncomputable def urXorSlot {n : ℕ} (g : BitString n → BitString n)
    (A B : Set (BitString n × BitString n)) (coord : Fin n ⊕ Fin n) (w : Bool) : LeafSlot n :=
  if hA : ({a ∈ A | coordBit a coord = w} : Set _).Nonempty then
    if ({b ∈ B | coordBit b coord = w} : Set _).Nonempty then
      LeafSlot.aux (hA.some.1 + g hA.some.2)
    else LeafSlot.const false
  else LeafSlot.const true

private noncomputable def urXorSkelOfProtocol {n : ℕ} (g : BitString n → BitString n) :
    ∀ (prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n))
      (_A _B : Set (BitString n × BitString n)) (d : ℕ), prot.depth ≤ d → UrXorSkel n d
  | .output coord, A, B, d, _ =>
    UrXorSkel.pad (.leaf (.split coord (urXorSlot g A B coord false) (urXorSlot g A B coord true)))
      d
  | .alice send p₀ p₁, A, B, d + 1, hd =>
    let hd' : max p₀.depth p₁.depth ≤ d := by
      have := hd
      rw [Protocol.depth_alice] at this
      omega
    .and
      (urXorSkelOfProtocol g p₀ {a ∈ A | send a = false} B d ((le_max_left _ _).trans hd'))
      (urXorSkelOfProtocol g p₁ {a ∈ A | send a = true} B d ((le_max_right _ _).trans hd'))
  | .bob send p₀ p₁, A, B, d + 1, hd =>
    let hd' : max p₀.depth p₁.depth ≤ d := by
      have := hd
      rw [Protocol.depth_bob] at this
      omega
    .or
      (urXorSkelOfProtocol g p₀ A {b ∈ B | send b = false} d ((le_max_left _ _).trans hd'))
      (urXorSkelOfProtocol g p₁ A {b ∈ B | send b = true} d ((le_max_right _ _).trans hd'))
  | .alice _ _ _, _, _, 0, hd => absurd hd (by simp [Protocol.depth])
  | .bob _ _ _, _, _, 0, hd => absurd hd (by simp [Protocol.depth])

private theorem eval_urXorSlot {n : ℕ} {g : BitString n → BitString n}
    {A B : Set (BitString n × BitString n)} {coord : Fin n ⊕ Fin n}
    (hp : ∀ a ∈ A, ∀ b ∈ B, urXorFuncCompose n g a b coord)
    (q : BitString n → Bool) (w : Bool) :
    (∀ a ∈ A, coordBit a coord = w → (urXorSlot g A B coord w).eval q ≤ q (a.1 + g a.2)) ∧
      (∀ b ∈ B, coordBit b coord = w → q (b.1 + g b.2) ≤ (urXorSlot g A B coord w).eval q) := by
  classical
  unfold urXorSlot
  split_ifs with hA hB
  · have heq : ∀ x ∈ {a ∈ A | coordBit a coord = w},
        ∀ y ∈ {b ∈ B | coordBit b coord = w}, x.1 + g x.2 = y.1 + g y.2 := by
      intro x hx y hy
      by_contra hne
      have hrun := (urXorFuncCompose_iff.1 (hp x hx.1 y hy.1)) hne
      exact (coordBit_differsAt_iff.2 hrun) (hx.2.trans hy.2.symm)
    obtain ⟨y₀, hy₀⟩ := hB
    refine ⟨fun a ha haw => ?_, fun b hb hbw => ?_⟩
    · have hval : hA.some.1 + g hA.some.2 = a.1 + g a.2 :=
        (heq hA.some hA.some_mem y₀ hy₀).trans (heq a ⟨ha, haw⟩ y₀ hy₀).symm
      simp only [LeafSlot.eval, hval]
      exact le_rfl
    · have hval : hA.some.1 + g hA.some.2 = b.1 + g b.2 :=
        heq hA.some hA.some_mem b ⟨hb, hbw⟩
      simp only [LeafSlot.eval, hval]
      exact le_rfl
  · refine ⟨fun _ _ _ => Bool.false_le _, fun b hb hbw => ?_⟩
    exact (hB ⟨b, hb, hbw⟩).elim
  · refine ⟨fun a ha haw => ?_, fun _ _ _ => Bool.le_true _⟩
    exact (hA ⟨a, ha, haw⟩).elim

private theorem eval_urXorSkelOfProtocol {n : ℕ} {g : BitString n → BitString n}
    {prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n)}
    {A B : Set (BitString n × BitString n)} (hp : prot.Solves (urXorFuncCompose n g) A B)
    {d : ℕ} (hd : prot.depth ≤ d) (q : BitString n → Bool) :
    (∀ a ∈ A, (urXorSkelOfProtocol g prot A B d hd).eval a q ≤ q (a.1 + g a.2)) ∧
      (∀ b ∈ B, q (b.1 + g b.2) ≤ (urXorSkelOfProtocol g prot A B d hd).eval b q) := by
  induction prot generalizing A B d with
  | output coord =>
    simp only [urXorSkelOfProtocol, UrXorSkel.eval_pad, UrXorSkel.eval, LeafAction.eval]
    have h0 := eval_urXorSlot hp q false
    have h1 := eval_urXorSlot hp q true
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · cases hw : coordBit a coord
      · exact h0.1 a ha hw
      · exact h1.1 a ha hw
    · cases hw : coordBit b coord
      · exact h0.2 b hb hw
      · exact h1.2 b hb hw
  | alice send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => exact absurd hd (by simp [Protocol.depth])
    | succ d =>
      have hd' : max p₀.depth p₁.depth ≤ d := by
        have := hd
        rw [Protocol.depth_alice] at this
        omega
      have h₀ := ih₀ (A := {a ∈ A | send a = false}) (B := B)
        (fun a ha b hb => by simpa [Protocol.run, ha.2] using hp a ha.1 b hb)
        ((le_max_left _ _).trans hd')
      have h₁ := ih₁ (A := {a ∈ A | send a = true}) (B := B)
        (fun a ha b hb => by simpa [Protocol.run, ha.2] using hp a ha.1 b hb)
        ((le_max_right _ _).trans hd')
      simp only [urXorSkelOfProtocol, UrXorSkel.eval, Bool.le_iff_imp, Bool.and_eq_true]
      refine ⟨fun a ha => ?_, fun b hb h =>
        ⟨Bool.le_iff_imp.1 (h₀.2 b hb) h, Bool.le_iff_imp.1 (h₁.2 b hb) h⟩⟩
      cases hsend : send a
      · exact fun h' => Bool.le_iff_imp.1 (h₀.1 a ⟨ha, hsend⟩) h'.1
      · exact fun h' => Bool.le_iff_imp.1 (h₁.1 a ⟨ha, hsend⟩) h'.2
  | bob send p₀ p₁ ih₀ ih₁ =>
    cases d with
    | zero => exact absurd hd (by simp [Protocol.depth])
    | succ d =>
      have hd' : max p₀.depth p₁.depth ≤ d := by
        have := hd
        rw [Protocol.depth_bob] at this
        omega
      have h₀ := ih₀ (A := A) (B := {b ∈ B | send b = false})
        (fun a ha b hb => by simpa [Protocol.run, hb.2] using hp a ha b hb.1)
        ((le_max_left _ _).trans hd')
      have h₁ := ih₁ (A := A) (B := {b ∈ B | send b = true})
        (fun a ha b hb => by simpa [Protocol.run, hb.2] using hp a ha b hb.1)
        ((le_max_right _ _).trans hd')
      simp only [urXorSkelOfProtocol, UrXorSkel.eval, Bool.le_iff_imp, Bool.or_eq_true]
      refine ⟨fun a ha h =>
        h.elim (Bool.le_iff_imp.1 (h₀.1 a ha)) (Bool.le_iff_imp.1 (h₁.1 a ha)), fun b hb => ?_⟩
      cases hsend : send b
      · exact fun h' => Or.inl (Bool.le_iff_imp.1 (h₀.2 b ⟨hb, hsend⟩) h')
      · exact fun h' => Or.inr (Bool.le_iff_imp.1 (h₁.2 b ⟨hb, hsend⟩) h')

open Classical in
private noncomputable def UrXorSkel.predictor {n d : ℕ} (s : UrXorSkel n d)
    (z : BitString n × BitString n) : Option (BitString n) :=
  if h : ∃ c : BitString n, ∀ p : BitString n → Bool, s.eval z p = p c
  then some h.choose else none

private theorem UrXorSkel.predictor_eq_some_iff {n d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {c : BitString n} :
    s.predictor z = some c ↔ ∀ p : BitString n → Bool, s.eval z p = p c := by
  classical
  have huniq (c c' : BitString n)
      (hc : ∀ p, s.eval z p = p c) (hc' : ∀ p, s.eval z p = p c') : c = c' := by
    have := (hc fun u => decide (u = c)).symm.trans (hc' fun u => decide (u = c))
    simpa [eq_comm] using this
  unfold UrXorSkel.predictor
  split_ifs with h
  · refine ⟨fun hs => ?_, fun hc => ?_⟩
    · rw [← Option.some_injective _ hs]
      exact h.choose_spec
    · rw [huniq _ _ h.choose_spec hc]
  · simp only [false_iff]
    exact fun hc => h ⟨c, hc⟩

private theorem UrXorSkel.predictor_mem_auxSupport {n d : ℕ} {s : UrXorSkel n d}
    {z : BitString n × BitString n} {c : BitString n}
    (hpred : s.predictor z = some c) : c ∈ s.auxSupport := by
  classical
  by_contra hc
  rw [UrXorSkel.predictor_eq_some_iff] at hpred
  let p : BitString n → Bool := fun _ => false
  let p' : BitString n → Bool := Function.update p c true
  have heq : s.eval z p = s.eval z p' := s.eval_eq_of_eqOn fun c' hc' => by
    have hne : c' ≠ c := fun he => hc (he ▸ hc')
    simp [p', Function.update_of_ne hne]
  have h1 := hpred p
  have h2 := hpred p'
  simp only [p, p', Function.update_self] at h1 h2
  exact Bool.false_ne_true (h1.symm.trans (heq.trans h2))

private theorem predictor_urXorSkelOfProtocol {n : ℕ} {g : BitString n → BitString n}
    {prot : Protocol (BitString n × BitString n) (BitString n × BitString n) (Fin n ⊕ Fin n)}
    {X : Set (BitString n × BitString n)} (hp : prot.Solves (urXorFuncCompose n g) X X)
    {d : ℕ} (hd : prot.depth ≤ d) {z : BitString n × BitString n} (hz : z ∈ X) :
    (urXorSkelOfProtocol g prot X X d hd).predictor z = some (z.1 + g z.2) :=
  UrXorSkel.predictor_eq_some_iff.2 fun q =>
    le_antisymm
      ((eval_urXorSkelOfProtocol hp hd q).1 z hz)
      ((eval_urXorSkelOfProtocol hp hd q).2 z hz)

section FiberCounting

variable {n d : ℕ}

open Classical in
private noncomputable def hitCount (s : UrXorSkel n d) (y v : BitString n) : ℕ :=
  (Finset.univ.filter fun x : BitString n => s.predictor (x, y) = some (x + v)).card

private theorem hitCount_le (s : UrXorSkel n d) (y v : BitString n) :
    hitCount s y v ≤ 2 ^ (d + 1) := by
  classical
  let f : BitString n → BitString n := fun x => x + v
  have hinj : Function.Injective f := fun a b h => by
    have := congrArg (· + v) h
    simpa [f, add_assoc, BitString.add_self] using this
  have himg :
      (Finset.univ.filter fun x : BitString n => s.predictor (x, y) = some (x + v)).image f ⊆
        s.auxSupport := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨x, hx, rfl⟩
    exact UrXorSkel.predictor_mem_auxSupport (Finset.mem_filter.1 hx).2
  calc hitCount s y v
      = ((Finset.univ.filter fun x : BitString n => s.predictor (x, y) = some (x + v)).image
          f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ s.auxSupport.card := Finset.card_le_card himg
    _ ≤ 2 ^ (d + 1) := s.card_auxSupport_le

private theorem sum_hitCount_le (s : UrXorSkel n d) (y : BitString n) :
    ∑ v : BitString n, hitCount s y v ≤ 2 ^ n := by
  classical
  have hswap : ∑ v : BitString n, hitCount s y v =
      ∑ x : BitString n, ∑ v : BitString n,
        if s.predictor (x, y) = some (x + v) then (1 : ℕ) else 0 := by
    simp only [hitCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ x : BitString n, ∑ v : BitString n,
        (if s.predictor (x, y) = some (x + v) then (1 : ℕ) else 0)
      ≤ ∑ _x : BitString n, 1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        cases hpred : s.predictor (x, y) with
        | none => simp
        | some c =>
          rw [Finset.sum_eq_single (c + x)]
          · have hcancel : x + (c + x) = c := by
              rw [add_comm c x, ← add_assoc, BitString.add_self, zero_add]
            simp [hcancel]
          · intro v _ hne
            rw [ite_eq_right_iff]
            intro hsome
            exfalso
            have hcx : c = x + v := Option.some.inj hsome
            apply hne
            rw [hcx, add_comm x v, add_assoc, BitString.add_self, add_zero]
          · intro hmem
            exact (hmem (Finset.mem_univ _)).elim
    _ = 2 ^ n := by simp

private theorem sum_hitCount_ge_card {s : UrXorSkel n d} {g : BitString n → BitString n}
    {X : Finset (BitString n × BitString n)}
    (hX : ∀ z ∈ X, s.predictor z = some (z.1 + g z.2)) :
    X.card ≤ ∑ y : BitString n, hitCount s y (g y) := by
  classical
  let sig : Finset ((_ : BitString n) × BitString n) :=
    Finset.univ.sigma fun y =>
      Finset.univ.filter fun x : BitString n => s.predictor (x, y) = some (x + g y)
  let emb : ((_ : BitString n) × BitString n) ↪ (BitString n × BitString n) :=
    ⟨fun p => (p.2, p.1), fun ⟨y1, x1⟩ ⟨y2, x2⟩ h => by
      cases h
      rfl⟩
  have hsub : X ⊆ sig.map emb := by
    rintro ⟨x, y⟩ hz
    rw [Finset.mem_map]
    refine ⟨⟨y, x⟩, Finset.mem_sigma.2
      ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hX (x, y) hz⟩⟩, rfl⟩
  calc X.card
      ≤ (sig.map emb).card := Finset.card_le_card hsub
    _ = ∑ y : BitString n, hitCount s y (g y) := by
        rw [Finset.card_map, Finset.card_sigma]
        rfl

end FiberCounting

section ChernoffAndUnion

private theorem param_bound_of_le {n d : ℕ} (hn : 16 ≤ n) (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    3 * (2 ^ d * (2 * n + Nat.clog 2 n + 5) + 1) ≤ 2 ^ (n - (d + 1)) := by
  have hlog : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 Nat.lt_two_pow_self.le
  have hpowlog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hlin : 2 * n + Nat.clog 2 n + 6 ≤ 4 * n := by omega
  have hstep1 : 2 ^ d * (2 * n + Nat.clog 2 n + 5) + 1 ≤ 2 ^ d * (4 * n) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    nlinarith
  have h3_12 : 3 * (2 ^ d * (4 * n)) = 2 ^ d * (12 * n) := by ring
  have h12_16 : 12 * n ≤ 2 ^ (Nat.clog 2 n + 4) := by
    calc 12 * n ≤ 16 * n := by omega
      _ = 2 ^ 4 * n := by norm_num
      _ ≤ 2 ^ 4 * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left _ hpowlog
      _ = 2 ^ (Nat.clog 2 n + 4) := by
          rw [← pow_add, add_comm]
  have hrem : d + (Nat.clog 2 n + 4) ≤ n - (d + 1) := by omega
  calc 3 * (2 ^ d * (2 * n + Nat.clog 2 n + 5) + 1)
      ≤ 3 * (2 ^ d * (4 * n)) := Nat.mul_le_mul_left 3 hstep1
    _ = 2 ^ d * (12 * n) := h3_12
    _ ≤ 2 ^ d * 2 ^ (Nat.clog 2 n + 4) := Nat.mul_le_mul_left _ h12_16
    _ = 2 ^ (d + (Nat.clog 2 n + 4)) := by rw [← pow_add]
    _ ≤ 2 ^ (n - (d + 1)) := Nat.pow_le_pow_right (by decide) hrem

private theorem card_urXorSkel_le_pow {n d : ℕ} (hn : 4 ≤ n) :
    Fintype.card (UrXorSkel n d) ≤ 2 ^ (2 ^ d * (2 * n + Nat.clog 2 n + 5)) := by
  have h1 : 2 + 2 ^ n ≤ 2 ^ (n + 1) := by
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    rw [pow_succ']
    omega
  have hsq : (2 + 2 ^ n) ^ 2 ≤ 2 ^ (2 * n + 2) := by
    calc (2 + 2 ^ n) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * n + 2) := by
          rw [← pow_mul]
          congr 1
          omega
  have h2n : n + n ≤ 2 ^ (Nat.clog 2 n + 1) := by
    have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [pow_succ']
    omega
  have hprod : (n + n) * (2 + 2 ^ n) ^ 2 ≤ 2 ^ (2 * n + Nat.clog 2 n + 3) := by
    calc (n + n) * (2 + 2 ^ n) ^ 2
        ≤ 2 ^ (Nat.clog 2 n + 1) * 2 ^ (2 * n + 2) := Nat.mul_le_mul h2n hsq
      _ = 2 ^ (2 * n + Nat.clog 2 n + 3) := by
          rw [← pow_add]
          congr 1
          omega
  have hact : Fintype.card (LeafAction n) ≤ 2 ^ (2 * n + Nat.clog 2 n + 4) := by
    rw [card_leafAction]
    have h2le : 2 ≤ 2 ^ (2 * n + Nat.clog 2 n + 3) := by
      have : 1 ≤ 2 * n + Nat.clog 2 n + 3 := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (2 * n + Nat.clog 2 n + 3) := Nat.pow_le_pow_right (by decide) this
    rw [show 2 ^ (2 * n + Nat.clog 2 n + 4) = 2 * 2 ^ (2 * n + Nat.clog 2 n + 3) by rw [pow_succ']]
    omega
  have h2act : 2 * Fintype.card (LeafAction n) ≤ 2 ^ (2 * n + Nat.clog 2 n + 5) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hact
  have hskel := two_mul_card_urXorSkel_le n d
  have hle1 : Fintype.card (UrXorSkel n d) ≤ 2 * Fintype.card (UrXorSkel n d) := by omega
  calc Fintype.card (UrXorSkel n d)
      ≤ 2 * Fintype.card (UrXorSkel n d) := hle1
    _ ≤ (2 * Fintype.card (LeafAction n)) ^ (2 ^ d) := hskel
    _ ≤ (2 ^ (2 * n + Nat.clog 2 n + 5)) ^ (2 ^ d) := Nat.pow_le_pow_left h2act _
    _ = 2 ^ (2 ^ d * (2 * n + Nat.clog 2 n + 5)) := by
        rw [← pow_mul, mul_comm (2 ^ d)]

private theorem sum_score_mean_le {n d : ℕ} (hdn : d + 1 ≤ n) (s : UrXorSkel n d) :
    ∑ y : BitString n, ∑ v : BitString n,
      (PMF.uniformOfFintype (BitString n) v).toReal *
        ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1)) ≤
      ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
  have hy (y : BitString n) :
      ∑ v : BitString n,
        (PMF.uniformOfFintype (BitString n) v).toReal *
          ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1)) ≤
        (1 : ℝ) / (2 : ℝ) ^ (d + 1) := by
    have hpv (v : BitString n) :
        (PMF.uniformOfFintype (BitString n) v).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    calc ∑ v : BitString n,
          (PMF.uniformOfFintype (BitString n) v).toReal *
            ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1))
        = (((2 : ℝ) ^ n)⁻¹ / (2 : ℝ) ^ (d + 1)) * ∑ v : BitString n, (hitCount s y v : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hpv]
          ring
      _ ≤ (((2 : ℝ) ^ n)⁻¹ / (2 : ℝ) ^ (d + 1)) * (2 : ℝ) ^ n := by
          gcongr
          exact_mod_cast sum_hitCount_le s y
      _ = (1 : ℝ) / (2 : ℝ) ^ (d + 1) := by
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
  calc ∑ y : BitString n, ∑ v : BitString n,
        (PMF.uniformOfFintype (BitString n) v).toReal *
          ((hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1))
      ≤ ∑ _y : BitString n, ((1 : ℝ) / (2 : ℝ) ^ (d + 1)) :=
        Finset.sum_le_sum fun y _ => hy y
    _ = (2 : ℝ) ^ n / (2 : ℝ) ^ (d + 1) := by
        simp [div_eq_mul_inv]
    _ = ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
        have hsub : n = (n - (d + 1)) + (d + 1) := (Nat.sub_add_cancel hdn).symm
        conv_lhs => rw [hsub, pow_add]
        push_cast
        have hne : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
        field_simp [hne]

private theorem chernoff_single_urXorSkel {n d : ℕ} (hdn : d + 1 ≤ n) (s : UrXorSkel n d) :
    ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
      {g | 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y)}).toReal ≤
      Real.exp (-(((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 3)) := by
  classical
  let p : BitString n → PMF (BitString n) := fun _ => PMF.uniformOfFintype (BitString n)
  let score : BitString n → BitString n → ℝ :=
    fun y v => (hitCount s y v : ℝ) / (2 : ℝ) ^ (d + 1)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
  have hscore : ∀ y v, v ∈ (p y).support → score y v ∈ Set.Icc 0 1 := fun y v _ => by
    refine ⟨by dsimp only [score]; positivity, ?_⟩
    dsimp only [score]
    rw [div_le_one hpos]
    exact_mod_cast hitCount_le s y v
  have hmean := sum_score_mean_le hdn s
  have htail := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore
    (μ := ((2 ^ (n - (d + 1)) : ℕ) : ℝ)) (δ := 1) hmean zero_le_one le_rfl
  dsimp only [p] at htail
  rw [Cslib.Probability.PMF.pi_uniformOfFintype] at htail
  have hsub : {g : BitString n → BitString n | 2 ^ (n + 1) ≤ ∑ y, hitCount s y (g y)} ⊆
      {g : BitString n → BitString n |
        (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤ ∑ y, score y (g y)} := by
    intro g hg
    have hmul : (2 ^ (n + 1) : ℝ) =
        (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by
      have hpow : ((2 ^ (n - (d + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ n := by
        push_cast
        rw [← pow_add, Nat.sub_add_cancel hdn]
      calc (2 ^ (n + 1) : ℝ) = (1 + 1) * (2 : ℝ) ^ n := by
            rw [pow_succ']
            ring
        _ = (1 + 1) * (((2 ^ (n - (d + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1)) := by rw [hpow]
        _ = (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (d + 1) := by ring
    have hle : (2 ^ (n + 1) : ℝ) ≤ ∑ y, (hitCount s y (g y) : ℝ) := by exact_mod_cast hg
    rw [hmul] at hle
    have hdiv := (div_le_div_iff_of_pos_right hpos).2 hle
    rw [mul_div_cancel_right₀ _ hpos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    simp only [score, Finset.sum_div]
  have hmono :
      ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
        {g | 2 ^ (n + 1) ≤ ∑ y, hitCount s y (g y)}).toReal ≤
      ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
        {g | (1 + 1) * ((2 ^ (n - (d + 1)) : ℕ) : ℝ) ≤ ∑ y, score y (g y)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  refine hmono.trans (htail.trans_eq ?_)
  ring_nf

private theorem card_totalBad_lt {n d : ℕ} (hn : 16 ≤ n) (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    let badSet : UrXorSkel n d → Finset (BitString n → BitString n) := fun s =>
      Finset.univ.filter fun g => 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y)
    (Finset.univ.biUnion badSet).card <
      (Finset.univ : Finset (BitString n → BitString n)).card := by
  classical
  let badSet : UrXorSkel n d → Finset (BitString n → BitString n) := fun s =>
    Finset.univ.filter fun g => 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y)
  have hdn : d + 1 ≤ n := by omega
  let B : ℕ := 2 ^ d * (2 * n + Nat.clog 2 n + 5)
  have hcardS : Fintype.card (UrXorSkel n d) ≤ 2 ^ B :=
    card_urXorSkel_le_pow (by omega)
  have hexp : Real.exp (-(((2 ^ (n - (d + 1)) : ℕ) : ℝ) / 3)) ≤ (1 / 2 : ℝ) ^ (B + 1) := by
    refine Real.exp_le_half_pow (B + 1) ?_
    have hnat := param_bound_of_le hn hd
    have hreal : (3 : ℝ) * ((B + 1 : ℕ) : ℝ) ≤ ((2 ^ (n - (d + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbad_prob (s : UrXorSkel n d) :
      ((badSet s).card : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) ≤
        (1 / 2 : ℝ) ^ (B + 1) := by
    have hc := chernoff_single_urXorSkel hdn s
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hc
    have hEq : (Finset.univ.filter (· ∈ ({g | 2 ^ (n + 1) ≤ ∑ y, hitCount s y (g y)} :
        Set (BitString n → BitString n)))).card = (badSet s).card := by
      congr 1
    rw [hEq] at hc
    exact hc.trans hexp
  have hpos : (0 : ℝ) < Fintype.card (BitString n → BitString n) := by
    exact_mod_cast Fintype.card_pos (α := BitString n → BitString n)
  have htot_prob :
      ((Finset.univ.biUnion badSet).card : ℝ) /
        (Fintype.card (BitString n → BitString n) : ℝ) < 1 := by
    calc ((Finset.univ.biUnion badSet).card : ℝ) /
          (Fintype.card (BitString n → BitString n) : ℝ)
        ≤ (∑ s : UrXorSkel n d, ((badSet s).card : ℝ)) /
            (Fintype.card (BitString n → BitString n) : ℝ) := by
          gcongr
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ s : UrXorSkel n d,
            ((badSet s).card : ℝ) / (Fintype.card (BitString n → BitString n) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _s : UrXorSkel n d, (1 / 2 : ℝ) ^ (B + 1) :=
          Finset.sum_le_sum fun s _ => hbad_prob s
      _ = (Fintype.card (UrXorSkel n d) : ℝ) * (1 / 2 : ℝ) ^ (B + 1) := by simp
      _ ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (B + 1) := by
          gcongr
          exact_mod_cast hcardS
      _ = (1 / 2 : ℝ) := by
          rw [pow_succ, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ < 1 := by norm_num
  rw [Finset.card_univ]
  exact_mod_cast (div_lt_one hpos).1 htot_prob

/-- **Dense-restriction lower bound for `U_n ⊞ KW_g`:** for every `n ≥ 16` and `d` with
`2 * d + Nat.clog 2 n + 5 ≤ n`, some `g : BitString n → BitString n` defeats every depth-`≤ d`
protocol on every subset `X ⊆ BitString n × BitString n` of density at least `2 ^ (1 - n)`. -/
theorem exists_urXorFuncCompose_dense_ecomplexity_ge {n d : ℕ} (hn : 16 ≤ n)
    (hd : 2 * d + Nat.clog 2 n + 5 ≤ n) :
    ∃ g : BitString n → BitString n,
      ∀ X : Finset (BitString n × BitString n),
        Fintype.card (BitString n × BitString n) ≤ 2 ^ (n - 1) * X.card →
        ((d + 1 : ℕ) : ℕ∞) ≤
          Protocol.ecomplexity (urXorFuncCompose n g) (X : Set _) (X : Set _) := by
  classical
  let badSet : UrXorSkel n d → Finset (BitString n → BitString n) := fun s =>
    Finset.univ.filter fun g => 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y)
  obtain ⟨g, -, hg_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (card_totalBad_lt hn hd)
  refine ⟨g, fun X hX => Protocol.le_ecomplexity_iff.2 fun prot hsol => ?_⟩
  by_contra hlt_depth
  have hdepth : prot.depth ≤ d := by
    have : (prot.depth : ℕ∞) < ((d + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt_depth
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hX_size : 2 ^ (n + 1) ≤ X.card := by
    have hU : Fintype.card (BitString n × BitString n) = 2 ^ (n - 1) * 2 ^ (n + 1) := by
      rw [Fintype.card_prod, BitString.card, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hU] at hX
    exact Nat.le_of_mul_le_mul_left hX (by positivity)
  let s := urXorSkelOfProtocol g prot (X : Set _) (X : Set _) d hdepth
  have hhit : 2 ^ (n + 1) ≤ ∑ y : BitString n, hitCount s y (g y) :=
    hX_size.trans (sum_hitCount_ge_card fun z hz => predictor_urXorSkelOfProtocol hsol hdepth hz)
  apply hg_not_bad
  rw [Finset.mem_biUnion]
  exact ⟨s, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhit⟩⟩

end ChernoffAndUnion

end

section MainTheorems

private theorem clog_add_five_le {n : ℕ} (hn : 16 ≤ n) : Nat.clog 2 n + 5 ≤ n := by
  have hpow : n ≤ 2 ^ (n - 5) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hsub : m + 1 - 5 = (m - 5) + 1 := by omega
      rw [hsub, pow_succ']
      omega
  have hclog : Nat.clog 2 n ≤ n - 5 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hpow
  omega

/-- **Unconditional `(3 / 2) n - O(log n)` lower bound for `U_n ⊞ KW_g`** [MihajlinSmal2021]:
for every `n ≥ 16`, there exists `g : BitString n → BitString n` whose vector XOR-composition
`urXorFuncCompose n g` has deterministic communication complexity at least
`n + (n - Nat.clog 2 n - 5) / 2`. -/
theorem exists_urXorFuncCompose_ecomplexity_ge {n : ℕ} (hn : 16 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (urXorFuncCompose n g) Set.univ Set.univ := by
  let d := (n - Nat.clog 2 n - 5) / 2
  have hclog : Nat.clog 2 n + 5 ≤ n := clog_add_five_le hn
  have hd : 2 * d + Nat.clog 2 n + 5 ≤ n := by omega
  obtain ⟨g, hg⟩ := exists_urXorFuncCompose_dense_ecomplexity_ge hn hd
  have hdense := Protocol.le_ecomplexity_of_dense (Nat.succ_pos d) hg
  have hsum : n - 1 + (d + 1) = n + d := by omega
  rw [hsum] at hdense
  exact ⟨g, hdense⟩

/-- Same `(3 / 2) n - (1 / 2) ⌈log₂ n⌉ - O(1)` lower bound transferred to the Boolean universal
composition `krwURFuncCompose n (urXorScalarFn _ g)` via
`ecomplexity_urXorFuncCompose_le_krwURFuncCompose`. -/
theorem exists_krwURFuncCompose_ecomplexity_ge {n : ℕ} (hn : 16 ≤ n) :
    ∃ g : BitString n → BitString n,
      ((n + (n - Nat.clog 2 n - 5) / 2 : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (krwURFuncCompose n (urXorScalarFn (by omega : 1 ≤ n) g))
          Set.univ Set.univ := by
  obtain ⟨g, hg⟩ := exists_urXorFuncCompose_ecomplexity_ge hn
  exact ⟨g, hg.trans (ecomplexity_urXorFuncCompose_le_krwURFuncCompose (by omega : 1 ≤ n) g)⟩

/-- Boundary non-vacuity witness at `n = 16`: some `g : BitString 16 → BitString 16` requires at
least `19 > 16` bits of communication for `urXorFuncCompose 16 g`. -/
private example :
    ∃ g : BitString 16 → BitString 16,
      (19 : ℕ∞) ≤ Protocol.ecomplexity (urXorFuncCompose 16 g) Set.univ Set.univ := by
  have hval : ((16 + (16 - Nat.clog 2 16 - 5) / 2 : ℕ) : ℕ∞) = 19 := by decide
  rw [← hval]
  exact exists_urXorFuncCompose_ecomplexity_ge (n := 16) (by decide)

end MainTheorems

end Cslib.Communication
