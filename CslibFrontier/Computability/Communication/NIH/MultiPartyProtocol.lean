/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Multiparty number-in-hand protocols

In the *number-in-hand* (NIH) model of multiparty communication, players indexed by `ι` jointly
hold an input `x : ∀ i, X i`, and player `i` sees only their own input `x i`. The players write
bits on a shared blackboard (`NIH.Protocol`), and a public-coin protocol (`NIH.PublicCoin`) draws a
deterministic protocol from a distribution over shared randomness, instantiating the canonical
model-generic kernel `Cslib.RandomizedCost` [BarYossefJayramKumarSivakumar2004, Section 7].

This module defines the reusable deterministic and public-coin NIH protocol layer mirroring
`CslibFrontier.Computability.Communication.NOF.Protocol` and `NOF.Randomized`, with private input
access (`send : X i → Bool`), sequential composition (`bind`), bit-string transmission
(`sendBits`), leaf indexing (`leafCount`, `leaf`, `leafOutput`), and exact combinatorial cylinder
factorization (`leafCylinder`, `leaf_eq_iff`).

## Main definitions

* `Cslib.Communication.NIH.Protocol`: deterministic multiparty number-in-hand protocols, with
  `Protocol.run`, `Protocol.depth`, `Protocol.Solves`, `Protocol.ecomplexity`,
  `Protocol.ecomplexityFun`, `Protocol.sendBits`, `Protocol.bind`, `Protocol.map`,
  `Protocol.leafCount`, `Protocol.leaf`, `Protocol.leafOutput`, and `Protocol.leafCylinder`.
* `Cslib.Communication.NIH.Protocol.randomizedCost`, `Cslib.Communication.NIH.PublicCoin`:
  public-coin NIH protocols with `PublicCoin.depth`, `PublicCoin.errorProb`, `PublicCoin.Solves`,
  `PublicCoin.ecomplexity`, and `PublicCoin.ecomplexityFun`.

## Main results

* `Cslib.Communication.NIH.Protocol.depth_sendBits_le`,
  `Cslib.Communication.NIH.Protocol.run_sendBits`,
  `Cslib.Communication.NIH.Protocol.depth_bind_le`, `Cslib.Communication.NIH.Protocol.run_bind`:
  combinator depth and evaluation laws.
* `Cslib.Communication.NIH.Protocol.leafCount_le_two_pow_depth`,
  `Cslib.Communication.NIH.Protocol.run_eq_leafOutput_leaf`,
  `Cslib.Communication.NIH.Protocol.leaf_eq_iff`: leaf bounds and exact cylinder factorization.
* `Cslib.Communication.NIH.PublicCoin.depth_le_iff`,
  `Cslib.Communication.NIH.PublicCoin.depth_map_le`,
  `Cslib.Communication.NIH.PublicCoin.ecomplexity_le_depth`,
  `Cslib.Communication.NIH.PublicCoin.ecomplexity_le_iff`: public-coin complexity interface.

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 7][BarYossefJayramKumarSivakumar2004].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF

universe u v w

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-! ### Deterministic number-in-hand protocols -/

/-- A deterministic multiparty **number-in-hand (NIH)** protocol with output in `Z`: either a leaf
labelled by an output, or an internal node at which player `i` writes the bit `send (x i)`
computed solely from their own input `x i`, and the protocol branches accordingly. -/
inductive Protocol (X : ι → Type v) (Z : Type w) : Type (max u v w) where
  /-- The protocol terminates and outputs `z`. -/
  | output (z : Z)
  /-- Player `i` writes the bit `send (x i)` and the protocol continues on `ifFalse` or `ifTrue`. -/
  | speak (i : ι) (send : X i → Bool) (ifFalse ifTrue : Protocol X Z)

namespace Protocol

/-- The output of a deterministic NIH protocol on input `x`. -/
@[expose] def run : Protocol X Z → (∀ i, X i) → Z
  | output z, _ => z
  | speak i send p₀ p₁, x => cond (send (x i)) (p₁.run x) (p₀.run x)

/-- The worst-case number of bits written by a deterministic NIH protocol: the depth of the tree. -/
@[expose] def depth : Protocol X Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem run_output (z : Z) (x : ∀ i, X i) : (output z : Protocol X Z).run x = z := rfl

@[simp] theorem run_speak (i : ι) (send : X i → Bool) (p₀ p₁ : Protocol X Z) (x : ∀ i, X i) :
    (speak i send p₀ p₁).run x = cond (send (x i)) (p₁.run x) (p₀.run x) := rfl

@[simp] theorem depth_output (z : Z) : (output z : Protocol X Z).depth = 0 := rfl

@[simp] theorem depth_speak (i : ι) (send : X i → Bool) (p₀ p₁ : Protocol X Z) :
    (speak i send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- A deterministic NIH protocol solves relation `R` on promise set `A` when its output satisfies
`R x (p.run x)` on every `x ∈ A`. -/
@[expose] def Solves (p : Protocol X Z) (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : Prop :=
  ∀ x ∈ A, R x (p.run x)

variable {p : Protocol X Z} {R R' : (∀ i, X i) → Z → Prop} {A A' : Set (∀ i, X i)}

/-- Solving `R` on a larger set implies solving it on any subset. -/
theorem Solves.mono (h : p.Solves R A) (hA : A' ⊆ A) : p.Solves R A' :=
  fun x hx => h x (hA hx)

/-- Solving a stronger relation implies solving a weaker relation. -/
theorem Solves.of_imp (h : p.Solves R A) (hR : ∀ x z, R x z → R' x z) : p.Solves R' A :=
  fun x hx => hR _ _ (h x hx)

/-- Deterministic NIH communication complexity of relation `R` on `A`. -/
@[expose] noncomputable def ecomplexity (R : (∀ i, X i) → Z → Prop) (A : Set (∀ i, X i)) : ℕ∞ :=
  ⨅ p : {p : Protocol X Z // p.Solves R A}, (p.val.depth : ℕ∞)

/-- The complexity of `R` on `A` is at most the depth of any protocol solving it. -/
theorem ecomplexity_le_depth (hp : p.Solves R A) : ecomplexity R A ≤ p.depth :=
  ENat.iInf_subtype_natCast_le hp

/-- A lower bound on `ecomplexity` holds iff it bounds the depth of every solving protocol. -/
theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity R A ↔ ∀ p : Protocol X Z, p.Solves R A → k ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-- Deterministic NIH communication complexity of computing a total function `f`. -/
@[expose] noncomputable def ecomplexityFun (f : (∀ i, X i) → Z) : ℕ∞ :=
  ecomplexity (fun x z => f x = z) Set.univ

/-- Solving `f x = z` on `Set.univ` is equivalent to computing `f`. -/
theorem solves_univ_iff {f : (∀ i, X i) → Z} : p.Solves (fun x z => f x = z) Set.univ ↔ p.run = f :=
  ⟨fun h => funext fun x => (h x trivial).symm, fun h x _ => by rw [h]⟩

/-- The complexity of `f` is at most the depth of any protocol computing `f`. -/
theorem ecomplexityFun_le_depth {f : (∀ i, X i) → Z} (hp : p.run = f) :
    ecomplexityFun f ≤ p.depth :=
  ENat.iInf_subtype_natCast_le_of_iff (fun _ => solves_univ_iff) hp

/-- A lower bound on `ecomplexityFun` holds iff it bounds the depth of every computing protocol. -/
theorem le_ecomplexityFun_iff {f : (∀ i, X i) → Z} {k : ℕ∞} :
    k ≤ ecomplexityFun f ↔ ∀ p : Protocol X Z, p.run = f → k ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff_of_iff fun _ => solves_univ_iff

/-! ### Protocol combinators -/

/-- Player `i` writes the `n` bits of `msg (x i)` in order, then continues with `cont`. -/
def sendBits (i : ι) :
    (n : ℕ) → (X i → BitString n) → (BitString n → Protocol X Z) → Protocol X Z
  | 0, _, cont => cont Fin.elim0
  | n + 1, msg, cont => speak i (fun v => msg v 0)
      (sendBits i n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons false m))
      (sendBits i n (fun v => Fin.tail (msg v)) fun m => cont (Fin.cons true m))

@[simp] theorem run_sendBits (i : ι) (n : ℕ) (msg : X i → BitString n)
    (cont : BitString n → Protocol X Z) (x : ∀ j, X j) :
    (sendBits i n msg cont).run x = (cont (msg (x i))).run x := by
  induction n with
  | zero => rw [sendBits, Subsingleton.elim (msg (x i)) Fin.elim0]
  | succ n ih =>
    simp only [sendBits, run_speak, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg (x i))]
    cases msg (x i) 0 <;> rfl

/-- Writing `n` bits adds at most `n` to the protocol depth. -/
theorem depth_sendBits_le {i : ι} {n d : ℕ} {msg : X i → BitString n}
    {cont : BitString n → Protocol X Z} (h : ∀ m, (cont m).depth ≤ d) :
    (sendBits i n msg cont).depth ≤ n + d := by
  induction n generalizing d with
  | zero => simpa [sendBits] using h _
  | succ n ih =>
    have h₀ := ih (cont := fun m => cont (Fin.cons false m))
      (msg := fun v => Fin.tail (msg v)) fun _ => h _
    have h₁ := ih (cont := fun m => cont (Fin.cons true m))
      (msg := fun v => Fin.tail (msg v)) fun _ => h _
    simp only [sendBits, depth_speak]; omega

/-- Sequentially run `p`, then continue with `q (p.run x)`. -/
def bind {Z' : Type*} : Protocol X Z → (Z → Protocol X Z') → Protocol X Z'
  | output z, q => q z
  | speak i send p₀ p₁, q => speak i send (p₀.bind q) (p₁.bind q)

@[simp] theorem run_bind {Z' : Type*} (p : Protocol X Z) (q : Z → Protocol X Z')
    (x : ∀ i, X i) : (p.bind q).run x = (q (p.run x)).run x := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ => cases h : send (x i) <;> simp [bind, h, ih₀, ih₁]

/-- Sequential composition adds depths. -/
theorem depth_bind_le {Z' : Type*} {p : Protocol X Z} {q : Z → Protocol X Z'} {d : ℕ}
    (hq : ∀ z, (q z).depth ≤ d) : (p.bind q).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [bind] using hq z
  | speak _ _ _ _ ih₀ ih₁ => simp only [bind, depth_speak]; omega

/-- Post-process the output of a protocol by `g`. -/
def map {Z' : Type*} (g : Z → Z') : Protocol X Z → Protocol X Z'
  | output z => output (g z)
  | speak i send p₀ p₁ => speak i send (p₀.map g) (p₁.map g)

@[simp] theorem run_map {Z' : Type*} (g : Z → Z') (p : Protocol X Z) (x : ∀ i, X i) :
    (p.map g).run x = g (p.run x) := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ => cases h : send (x i) <;> simp [map, h, ih₀, ih₁]

@[simp] theorem depth_map {Z' : Type*} (g : Z → Z') (p : Protocol X Z) :
    (p.map g).depth = p.depth := by
  induction p with
  | output _ => rfl
  | speak _ _ _ _ ih₀ ih₁ => simp [map, ih₀, ih₁]

/-! ### Leaves and combinatorial cylinder factorization -/

/-- The number of leaves of a deterministic NIH protocol. -/
@[expose] def leafCount : Protocol X Z → ℕ
  | output _ => 1
  | speak _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- The leaf index reached by a deterministic NIH protocol on input `x`. -/
@[expose] def leaf : (p : Protocol X Z) → (∀ i, X i) → Fin p.leafCount
  | output _, _ => (0 : Fin 1)
  | speak i send p₀ p₁, x =>
    if send (x i) then Fin.natAdd p₀.leafCount (p₁.leaf x)
    else Fin.castAdd p₁.leafCount (p₀.leaf x)

/-- The output label at leaf `l` of a deterministic NIH protocol. -/
@[expose] def leafOutput : (p : Protocol X Z) → Fin p.leafCount → Z
  | output z, _ => z
  | speak _ _ p₀ p₁, l =>
    if h : l.val < p₀.leafCount then p₀.leafOutput ⟨l.val, h⟩
    else p₁.leafOutput ⟨l.val - p₀.leafCount, by
      have hl : l.val < p₀.leafCount + p₁.leafCount := l.isLt
      omega⟩

/-- The combinatorial cylinder (product set) of inputs reaching leaf `l`, factored by player. -/
@[expose] def leafCylinder [DecidableEq ι] : (p : Protocol X Z) → Fin p.leafCount → ∀ i, Set (X i)
  | output _, _, _ => Set.univ
  | speak j send p₀ p₁, l, i =>
    if h : l.val < p₀.leafCount then
      p₀.leafCylinder ⟨l.val, h⟩ i ∩
        (if hi : i = j then {a | send (hi ▸ a) = false} else Set.univ)
    else
      p₁.leafCylinder ⟨l.val - p₀.leafCount, by
        have hl : l.val < p₀.leafCount + p₁.leafCount := l.isLt
        omega⟩ i ∩
        (if hi : i = j then {a | send (hi ▸ a) = true} else Set.univ)

@[simp] theorem leafCount_output (z : Z) : (output z : Protocol X Z).leafCount = 1 := rfl

@[simp] theorem leafCount_speak (i : ι) (send : X i → Bool) (p₀ p₁ : Protocol X Z) :
    (speak i send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

/-- Every NIH protocol has at least one leaf. -/
theorem leafCount_pos (p : Protocol X Z) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.one_pos
  | speak _ _ _ _ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- A protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : Protocol X Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | speak _ _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- The protocol output equals `p.leafOutput (p.leaf x)`. -/
theorem run_eq_leafOutput_leaf (p : Protocol X Z) (x : ∀ i, X i) :
    p.run x = p.leafOutput (p.leaf x) := by
  induction p with
  | output _ => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    cases h : send (x i)
    · simp only [run_speak, leaf, leafOutput, h, Bool.false_eq_true, ↓reduceIte, Fin.val_castAdd,
        (p₀.leaf x).isLt, ↓reduceDIte]
      exact ih₀
    · have hge : ¬ p₀.leafCount + (p₁.leaf x).val < p₀.leafCount := by omega
      simp only [run_speak, leaf, leafOutput, h, ↓reduceIte, Fin.val_natAdd, hge, ↓reduceDIte,
        Nat.add_sub_cancel_left]
      exact ih₁

/-- **Exact cylinder factorization of NIH leaves:** input `x` reaches leaf `l` if and only if each
player `i`'s input `x i` belongs to the `i`-th cylinder slice `p.leafCylinder l i`. -/
theorem leaf_eq_iff [DecidableEq ι] (p : Protocol X Z) (x : ∀ i, X i) (l : Fin p.leafCount) :
    p.leaf x = l ↔ ∀ i, x i ∈ p.leafCylinder l i := by
  induction p with
  | output _ =>
    have hl : l = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (show l.val < 1 from l.isLt))
    rw [hl]
    simp [leaf, leafCylinder]
  | speak j send p₀ p₁ ih₀ ih₁ =>
    by_cases hlt : l.val < p₀.leafCount
    · constructor
      · intro hleaf i
        cases hs : send (x j)
        · simp only [leaf, hs, Bool.false_eq_true, ↓reduceIte] at hleaf
          have hl0 : p₀.leaf x = ⟨l.val, hlt⟩ := Fin.ext (by
            have := congrArg Fin.val hleaf
            simpa using this)
          have hmem := (ih₀ ⟨l.val, hlt⟩).mp hl0 i
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff]
          refine ⟨hmem, ?_⟩
          by_cases hi : i = j
          · subst hi; simp [hs]
          · simp [hi]
        · simp only [leaf, hs, ↓reduceIte] at hleaf
          have := congrArg Fin.val hleaf
          simp only [Fin.val_natAdd] at this
          omega
      · intro hall
        have hsj : send (x j) = false := by
          have hj := hall j
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff, ↓reduceDIte,
            Set.mem_ofPred_eq] at hj
          exact hj.2
        have h0 : p₀.leaf x = ⟨l.val, hlt⟩ := (ih₀ ⟨l.val, hlt⟩).mpr fun i => by
          have hi := hall i
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff] at hi
          exact hi.1
        apply Fin.ext
        have hval := congrArg Fin.val h0
        simp only [leaf, hsj, Bool.false_eq_true, ↓reduceIte, Fin.val_castAdd]
        exact hval
    · have hl1_lt : l.val - p₀.leafCount < p₁.leafCount := by
        have hl : l.val < p₀.leafCount + p₁.leafCount := l.isLt
        omega
      constructor
      · intro hleaf i
        cases hs : send (x j)
        · simp only [leaf, hs, Bool.false_eq_true, ↓reduceIte] at hleaf
          have := congrArg Fin.val hleaf
          simp only [Fin.val_castAdd] at this
          have := (p₀.leaf x).isLt
          omega
        · simp only [leaf, hs, ↓reduceIte] at hleaf
          have hl1 : p₁.leaf x = ⟨l.val - p₀.leafCount, hl1_lt⟩ := Fin.ext (by
            have hval : p₀.leafCount + (p₁.leaf x).val = l.val := congrArg Fin.val hleaf
            dsimp only
            omega)
          have hmem := (ih₁ ⟨l.val - p₀.leafCount, hl1_lt⟩).mp hl1 i
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff]
          refine ⟨hmem, ?_⟩
          by_cases hi : i = j
          · subst hi; simp [hs]
          · simp [hi]
      · intro hall
        have hsj : send (x j) = true := by
          have hj := hall j
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff, ↓reduceDIte,
            Set.mem_ofPred_eq] at hj
          exact hj.2
        have h1 : p₁.leaf x = ⟨l.val - p₀.leafCount, hl1_lt⟩ := (ih₁ _).mpr fun i => by
          have hi := hall i
          simp only [leafCylinder, hlt, ↓reduceDIte, Set.mem_inter_iff] at hi
          exact hi.1
        apply Fin.ext
        have hval : (p₁.leaf x).val = l.val - p₀.leafCount := congrArg Fin.val h1
        simp only [leaf, hsj, ↓reduceIte]
        change p₀.leafCount + (p₁.leaf x).val = l.val
        omega

/-- Deterministic NIH protocols as a `Cslib.RandomizedCost` model. -/
@[expose] def randomizedCost (X : ι → Type v) (Z : Type w) :
    RandomizedCost (Protocol X Z) (∀ i, X i) Z :=
  ⟨Protocol.run, Protocol.depth⟩

end Protocol

/-! ### Public-coin number-in-hand protocols -/

/-- A public-coin multiparty number-in-hand protocol: a distribution over deterministic NIH
protocols drawn from shared randomness. -/
abbrev PublicCoin (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  PMF (Protocol X Z)

namespace PublicCoin

/-- The worst-case depth of protocols in the support of a public-coin NIH protocol. -/
@[expose] noncomputable def depth (μ : PublicCoin X Z) : ℕ∞ :=
  PMF.maxCost Protocol.depth μ

/-- The error probability of a public-coin NIH protocol on input `x` for relation `R`. -/
@[expose] noncomputable def errorProb (μ : PublicCoin X Z) (R : (∀ i, X i) → Z → Prop)
    (x : ∀ i, X i) : ℝ :=
  PMF.errorProb (fun (p : Protocol X Z) x => R x (p.run x)) μ x

/-- A public-coin NIH protocol solves `R` on promise set `A` with error at most `ε`. -/
@[expose] def Solves (μ : PublicCoin X Z) (ε : ℝ) (R : (∀ i, X i) → Z → Prop)
    (A : Set (∀ i, X i)) : Prop :=
  ∀ x ∈ A, μ.errorProb R x ≤ ε

/-- Public-coin NIH communication complexity of relation `R` on promise set `A` at error `ε`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (R : (∀ i, X i) → Z → Prop)
    (A : Set (∀ i, X i)) : ℕ∞ :=
  (Protocol.randomizedCost X Z).ecomplexity ε R A

/-- Public-coin NIH communication complexity of computing total function `f` at error `ε`. -/
@[expose] noncomputable def ecomplexityFun (ε : ℝ) (f : (∀ i, X i) → Z) : ℕ∞ :=
  (Protocol.randomizedCost X Z).ecomplexityFun ε f

variable {μ : PublicCoin X Z} {p : Protocol X Z} {R : (∀ i, X i) → Z → Prop}
  {A A' : Set (∀ i, X i)} {ε ε' : ℝ} {x : ∀ i, X i}

/-- A public-coin protocol has depth at most `c` iff every supported deterministic protocol does. -/
theorem depth_le_iff {c : ℕ∞} : μ.depth ≤ c ↔ ∀ p ∈ μ.support, (p.depth : ℕ∞) ≤ c :=
  PMF.maxCost_le_iff

/-- Every deterministic protocol in the support of `μ` has depth at most `μ.depth`. -/
theorem depth_le_depth (hp : p ∈ μ.support) : (p.depth : ℕ∞) ≤ μ.depth :=
  PMF.le_maxCost hp

/-- Mapping a seed distribution `ν` into protocols of depth at most `d` yields depth at most `d`. -/
theorem depth_map_le {α : Type*} (ν : PMF α) (f : α → Protocol X Z) {d : ℕ}
    (h : ∀ a ∈ ν.support, (f a).depth ≤ d) : PublicCoin.depth (ν.map f) ≤ d := by
  rw [depth_le_iff]
  intro p hp
  rw [PMF.support_map] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact_mod_cast h a ha

/-- Error probabilities are nonnegative. -/
theorem errorProb_nonneg : 0 ≤ μ.errorProb R x :=
  RandomizedCost.errorProb_nonneg (C := Protocol.randomizedCost X Z)

/-- Error probabilities are at most `1`. -/
theorem errorProb_le_one : μ.errorProb R x ≤ 1 :=
  RandomizedCost.errorProb_le_one (C := Protocol.randomizedCost X Z)

/-- Monotonicity of `PublicCoin.Solves` in the error tolerance and promise domain. -/
theorem Solves.mono (h : μ.Solves ε R A) (hε : ε ≤ ε') (hA : A' ⊆ A) : μ.Solves ε' R A' :=
  RandomizedCost.Solves.mono (C := Protocol.randomizedCost X Z) h hε hA

/-- Public-coin complexity is at most the depth of any solving public-coin protocol. -/
theorem ecomplexity_le_depth (h : μ.Solves ε R A) : ecomplexity ε R A ≤ μ.depth :=
  RandomizedCost.ecomplexity_le_maxCost (C := Protocol.randomizedCost X Z) h

/-- Public-coin complexity is at most `k` iff some solving protocol has depth at most `k`. -/
theorem ecomplexity_le_iff {k : ℕ} :
    ecomplexity ε R A ≤ k ↔ ∃ μ : PublicCoin X Z, μ.Solves ε R A ∧ μ.depth ≤ k :=
  RandomizedCost.ecomplexity_le_iff (C := Protocol.randomizedCost X Z)

/-- A lower bound on `PublicCoin.ecomplexity` holds iff it bounds every solving protocol's depth. -/
theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity ε R A ↔ ∀ μ : PublicCoin X Z, μ.Solves ε R A → k ≤ μ.depth :=
  RandomizedCost.le_ecomplexity_iff (C := Protocol.randomizedCost X Z)

/-- Public-coin function complexity is at most the depth of any protocol computing `f`. -/
theorem ecomplexityFun_le_depth {f : (∀ i, X i) → Z}
    (h : μ.Solves ε (fun x z => f x = z) Set.univ) : ecomplexityFun ε f ≤ μ.depth :=
  ecomplexity_le_depth h

/-- A lower bound on `PublicCoin.ecomplexityFun` holds iff it bounds every computing protocol. -/
theorem le_ecomplexityFun_iff {f : (∀ i, X i) → Z} {k : ℕ∞} :
    k ≤ ecomplexityFun ε f ↔
      ∀ μ : PublicCoin X Z, μ.Solves ε (fun x z => f x = z) Set.univ → k ≤ μ.depth :=
  le_ecomplexity_iff

end PublicCoin

end Cslib.Communication.NIH
