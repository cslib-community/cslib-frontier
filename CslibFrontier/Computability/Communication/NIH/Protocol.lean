/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
public import CslibFrontier.Computability.Streaming.MultiPass
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiparty Number-in-Hand Communication Protocols and Multi-Pass Streaming Simulation

This module instantiates `Cslib.Communication.ViewProtocol` for deterministic and public-coin
multiparty number-in-hand (NIH) communication protocols, where player `i` observes only their own
coordinate `NIH.view i x = x i`. It provides the rectangle discrepancy method, Yao's minimax
averaging principle, majority amplification, and the reduction from `K`-part `p`-pass streaming
algorithms to `K`-player NIH protocols.

## Main definitions

* `NIH.view`, `NIHProtocol`: deterministic multiparty NIH protocol trees (`ViewProtocol X Z` under
  `NIH.view i x := x i`), with execution `NIHProtocol.run`, leaf decomposition `NIHProtocol.leaf`,
  and `Cslib.RandomizedCost` bridge `NIHProtocol.randomizedCost`.
* `NIHPublicCoin`: public-coin randomized multiparty NIH protocols (`ViewProtocol.PublicCoin X Z`).
* `detAdv`, `randAdv`: distributional distinguishing advantage between two input distributions.
* `fullStream`, `toNIHProtocol`: `K`-player NIH simulation of `p` passes of a `b`-bit streaming
  algorithm over a `K`-part concatenated stream.

## Main results

* `discrepancy_method`: the distributional distinguishing advantage of a deterministic NIH protocol
  is at most half the total `L¹` discrepancy across its leaf rectangles.
* `exists_det_protocol_adv_ge`: Yao averaging for public-coin NIH distinguishing advantage.
* `NIHPublicCoin.distributionalComplexity_le_ecomplexity`,
  `NIHPublicCoin.ecomplexity_le_two_mul_mul`: Yao averaging and majority error amplification.
* `depth_toNIHProtocol_le`, `run_toNIHProtocol`: a `p`-pass `b`-bit streaming algorithm over a
  `K`-part stream is simulated exactly by a `K`-player NIH protocol of depth at most
  `(p * K - 1) * b + 1`.
-/

public section

namespace Cslib.Communication.NIH

open Finset Probability
open scoped BigOperators

universe u v w w'

/-- The number-in-hand observation map: player `i` sees only their own private input `x i`. -/
@[expose] def view {ι : Type u} {X : ι → Type v} (i : ι) (x : ∀ j, X j) : X i :=
  x i

@[simp] theorem view_apply {ι : Type u} {X : ι → Type v} (i : ι) (x : ∀ j, X j) :
    view i x = x i :=
  rfl

/-- A deterministic multiparty number-in-hand (NIH) communication protocol tree for players indexed
by `ι`, with private input types `X i` and output type `Z`: a `ViewProtocol` whose player views
are their private inputs `X i`. -/
abbrev NIHProtocol {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  ViewProtocol X Z

namespace NIHProtocol

variable {ι : Type u} {X : ι → Type v} {Z : Type w} {Z' : Type w'}

/-- Execute an NIH protocol on input tuple `x : ∀ i, X i`. -/
@[expose] def run (p : NIHProtocol X Z) (x : ∀ i, X i) : Z :=
  ViewProtocol.run view p x

/-- The leaf index reached on input `x`, ordered left-to-right. -/
@[expose] def leaf (p : NIHProtocol X Z) (x : ∀ i, X i) : Fin p.leafCount :=
  ViewProtocol.leaf view p x

@[simp] theorem run_output (z : Z) (x : ∀ i, X i) :
    NIHProtocol.run (ViewProtocol.output z) x = z :=
  rfl

@[simp] theorem run_speak (i : ι) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ j, X j) :
    NIHProtocol.run (ViewProtocol.speak i send p₀ p₁) x =
      cond (send (x i)) (p₁.run x) (p₀.run x) :=
  rfl

@[simp] theorem run_sendBits (i : ι) (b : ℕ) (enc : X i → Cslib.BitString b)
    (cont : Cslib.BitString b → NIHProtocol X Z) (x : ∀ j, X j) :
    NIHProtocol.run (ViewProtocol.sendBits i b enc cont) x = (cont (enc (x i))).run x :=
  ViewProtocol.run_sendBits view i b enc cont x

@[simp] theorem run_bind (p : NIHProtocol X Z) (cont : Z → NIHProtocol X Z') (x : ∀ j, X j) :
    NIHProtocol.run (p.bind cont) x = (cont (p.run x)).run x :=
  ViewProtocol.run_bind view p cont x

@[simp] theorem run_runAll {m : ℕ} (ps : Fin m → NIHProtocol X Z) (combine : (Fin m → Z) → Z')
    (x : ∀ j, X j) :
    NIHProtocol.run (ViewProtocol.runAll ps combine) x = combine fun t => (ps t).run x :=
  ViewProtocol.run_runAll view ps combine x

@[simp] theorem leaf_output (z : Z) (x : ∀ j, X j) :
    NIHProtocol.leaf (ViewProtocol.output z) x = ⟨0, Nat.one_pos⟩ :=
  rfl

@[simp] theorem leaf_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ i, X i) :
    NIHProtocol.leaf (ViewProtocol.speak j send p₀ p₁) x =
      cond (send (x j)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
        (Fin.castAdd p₁.leafCount (p₀.leaf x)) :=
  rfl

/-- An input reaches leaf `ℓ` if and only if every player's component lies in `p.leafSide ℓ`. -/
theorem leaf_eq_iff [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j} {ℓ : Fin p.leafCount} :
    p.leaf x = ℓ ↔ ∀ j, x j ∈ p.leafSide ℓ j :=
  ViewProtocol.leaf_eq_iff view

/-- The output of `p` on `x` is the label of the leaf `p.leaf x`. -/
theorem run_eq_leafOutput_leaf (p : NIHProtocol X Z) (x : ∀ j, X j) :
    p.run x = p.leafOutput (p.leaf x) :=
  ViewProtocol.run_eq_leafOutput_leaf view p x

/-- Every leaf rectangle is monochromatic under `p.run`. -/
theorem run_eq_leafOutput [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j}
    {ℓ : Fin p.leafCount} (hx : ∀ j, x j ∈ p.leafSide ℓ j) :
    p.run x = p.leafOutput ℓ :=
  ViewProtocol.run_eq_leafOutput view hx

/-- A deterministic NIH protocol solves relation `R` on promise set `A`. -/
@[expose] def Solves (p : NIHProtocol X Z) (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : Prop :=
  ViewProtocol.Solves view p R A

/-- Deterministic NIH communication complexity of relation `R` on promise set `A`. -/
@[expose] noncomputable def ecomplexity (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : ℕ∞ :=
  ViewProtocol.ecomplexity view R A

/-- Lower bounds on NIH deterministic communication complexity reduce to bounding the depth
of every solving protocol. -/
theorem le_ecomplexity_iff {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} {d : ℕ∞} :
    d ≤ ecomplexity R A ↔ ∀ p : NIHProtocol X Z, p.Solves R A → d ≤ p.depth :=
  ViewProtocol.le_ecomplexity_iff

/-- Deterministic NIH protocols as a `Cslib.RandomizedCost` model. -/
@[expose] def randomizedCost (X : ι → Type v) (Z : Type w) :
    RandomizedCost (NIHProtocol X Z) (∀ j, X j) Z :=
  ViewProtocol.randomizedCost view Z

/-- Distributional error of a deterministic NIH protocol on input distribution `ν`. -/
@[expose] noncomputable def distributionalError (p : NIHProtocol X Z) (ν : PMF (∀ j, X j))
    (R : (∀ j, X j) → Z → Prop) : ℝ :=
  ViewProtocol.distributionalError view p ν R

/-- Distributional NIH communication complexity under input distribution `ν`. -/
@[expose] noncomputable def distributionalComplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (ν : PMF (∀ j, X j)) : ℕ∞ :=
  ViewProtocol.distributionalComplexity view ε R ν

theorem le_distributionalComplexity_iff {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {ν : PMF (∀ j, X j)} {d : ℕ∞} :
    d ≤ distributionalComplexity ε R ν ↔
      ∀ p : NIHProtocol X Z, p.distributionalError ν R ≤ ε → d ≤ p.depth :=
  ViewProtocol.le_distributionalComplexity_iff

end NIHProtocol

/-- A public-coin randomized NIH protocol is a distribution over deterministic NIH protocols. -/
abbrev NIHPublicCoin {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  ViewProtocol.PublicCoin X Z

namespace NIHPublicCoin

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- Per-input error probability of a public-coin NIH protocol. -/
@[expose] noncomputable def errorProb (μ : NIHPublicCoin X Z) (R : (∀ j, X j) → Z → Prop)
    (x : ∀ j, X j) : ℝ :=
  ViewProtocol.PublicCoin.errorProb view μ R x

/-- A public-coin NIH protocol solves `R` on promise set `A` with error at most `ε`. -/
@[expose] def Solves (μ : NIHPublicCoin X Z) (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : Prop :=
  ViewProtocol.PublicCoin.Solves view μ ε R A

/-- Public-coin randomized NIH communication complexity of `R` on promise set `A` with error `ε`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : ℕ∞ :=
  ViewProtocol.PublicCoin.ecomplexity view ε R A

/-- Yao's averaging principle for public-coin NIH protocols: distributional complexity under any
distribution supported on `A` lower-bounds public-coin communication complexity on `A`. -/
theorem distributionalComplexity_le_ecomplexity {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {A : Set (∀ j, X j)} {ν : PMF (∀ j, X j)} (hν : ∀ x ∈ ν.support, x ∈ A) :
    NIHProtocol.distributionalComplexity ε R ν ≤ ecomplexity ε R A :=
  ViewProtocol.PublicCoin.distributionalComplexity_le_ecomplexity hν

/-- Majority error amplification for Boolean public-coin NIH protocols: reducing error `ε ≤ 1 / 2`
to `(4 * ε * (1 - ε)) ^ r` multiplies complexity by at most `2 * r`. -/
theorem ecomplexity_le_two_mul_mul {ε : ℝ} {f : (∀ j, X j) → Bool} {A : Set (∀ j, X j)}
    (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity ((4 * ε * (1 - ε)) ^ r) (fun x b => f x = b) A ≤
      2 * r * ecomplexity ε (fun x b => f x = b) A :=
  ViewProtocol.PublicCoin.ecomplexity_le_two_mul_mul hε r

/-- Error monotonicity: larger error budget cannot increase public-coin NIH complexity. -/
theorem ecomplexity_anti {ε ε' : ℝ} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)}
    (hε : ε ≤ ε') :
    ecomplexity ε' R A ≤ ecomplexity ε R A :=
  ViewProtocol.PublicCoin.ecomplexity_anti hε

/-- Any deterministic NIH protocol solving `R` on `A` gives an upper bound on `ecomplexity ε` for
any `0 ≤ ε`. -/
theorem ecomplexity_le_depth_of_solves {p : NIHProtocol X Z} {ε : ℝ}
    {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} (hp : p.Solves R A) (hε : 0 ≤ ε) :
    ecomplexity ε R A ≤ p.depth :=
  (ViewProtocol.PublicCoin.ecomplexity_le_protocol hε).trans (ViewProtocol.ecomplexity_le_depth hp)

end NIHPublicCoin

/-! ### Distinguishing advantage and rectangle discrepancy method -/

/-- Distributional distinguishing advantage of a deterministic NIH protocol. -/
@[expose] noncomputable def detAdv {ι : Type u} {X : ι → Type v} (D₁ D₀ : PMF (∀ i, X i))
    (prot : NIHProtocol X Bool) : ℝ :=
  ViewProtocol.detAdv view D₁ D₀ prot

/-- Distributional distinguishing advantage of a public-coin randomized NIH protocol. -/
@[expose] noncomputable def randAdv {ι : Type u} {X : ι → Type v} (D₁ D₀ : PMF (∀ i, X i))
    (μ : NIHPublicCoin X Bool) : ℝ :=
  ViewProtocol.randAdv view D₁ D₀ μ

/-- **Rectangle discrepancy bound** for any deterministic NIH protocol: its distinguishing
advantage between `D₁` and `D₀` is at most half the total `L¹` discrepancy across its leaf
rectangles. -/
theorem discrepancy_method {ι : Type u} [DecidableEq ι] {X : ι → Type v}
    (D₁ D₀ : PMF (∀ i, X i)) (prot : NIHProtocol X Bool) :
    detAdv D₁ D₀ prot ≤
      (1 / 2 : ℝ) * ∑ ℓ : Fin prot.leafCount,
        |(D₁.toOuterMeasure {x | ∀ i, x i ∈ prot.leafSide ℓ i}).toReal -
          (D₀.toOuterMeasure {x | ∀ i, x i ∈ prot.leafSide ℓ i}).toReal| := by
  have h := ViewProtocol.discrepancy_method view D₁ D₀ prot
  have hset (ℓ : Fin prot.leafCount) :
      {x | ViewProtocol.leaf view prot x = ℓ} = {x | ∀ i, x i ∈ prot.leafSide ℓ i} :=
    Set.ext fun _ => ViewProtocol.leaf_eq_iff view
  simpa only [detAdv, hset] using h

/-- **Yao averaging** for public-coin NIH protocols: every public-coin NIH protocol of support
depth at most `c` admits a deterministic protocol of depth at most `c` with at least as large
distributional advantage. -/
theorem exists_det_protocol_adv_ge {ι : Type u} {X : ι → Type v}
    (D₁ D₀ : PMF (∀ i, X i)) (μ : NIHPublicCoin X Bool) {c : ℕ} (hcost : μ.depth ≤ c) :
    ∃ prot : NIHProtocol X Bool, prot.depth ≤ c ∧ randAdv D₁ D₀ μ ≤ detAdv D₁ D₀ prot :=
  ViewProtocol.exists_det_protocol_adv_ge view D₁ D₀ μ hcost

/-! ### Multi-Player Multi-Pass Streaming Simulation -/

/-- Concatenation of `K` player stream chunks `part i (x i)`. -/
def fullStream {K : ℕ} {X : Fin K → Type*} {α : Type*}
    (part : ∀ i : Fin K, X i → List α) (x : ∀ i, X i) : List α :=
  (List.finRange K).flatMap fun i => part i (x i)

private theorem prefix_flatMap_take {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.take m).flatMap f <+: l.flatMap f :=
  ⟨(l.drop m).flatMap f, by rw [← List.flatMap_append, List.take_append_drop]⟩

private noncomputable def simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    ℕ → ℕ → σ → NIHProtocol X Bool
  | 0, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      .speak i
        (fun xi => dec (A.output (A.endPass (A.stateFrom q (part i xi)))))
        (.output false) (.output true)
  | rem + 1, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      ViewProtocol.sendBits i b
        (fun xi =>
          let q' := A.stateFrom q (part i xi)
          enc (if t % K + 1 = K then A.endPass q' else q'))
        (fun w => simTurns A p M b enc hK part dec rem (t + 1) (A.decode p M b enc w))

/-- `K`-player NIH protocol simulating `p` passes of a `b`-bit streaming algorithm `A` over
`fullStream part x` and applying decision function `dec` to the output. -/
noncomputable def toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    NIHProtocol X Bool :=
  simTurns A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem depth_simTurns_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    (rem t : ℕ) (q : σ) :
    (simTurns A p M b enc hK part dec rem t q).depth ≤ rem * b + 1 := by
  induction rem generalizing t q with
  | zero => simp [simTurns]
  | succ rem ih =>
    simp only [simTurns]
    exact (ViewProtocol.depth_sendBits_le fun w => ih (t + 1) _).trans
      (le_of_eq (by ring))

/-- The `K`-player simulation of `p` passes of a `b`-bit streaming algorithm has depth at most
`(p * K - 1) * b + 1`. -/
theorem depth_toNIHProtocol_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    (toNIHProtocol A p M b enc hK part dec).depth ≤ (p * K - 1) * b + 1 :=
  depth_simTurns_le A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem run_simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} {enc : σ → Cslib.BitString b}
    (henc : Set.InjOn enc (A.reachable p M)) (hK : 0 < K)
    (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M)
    (rem t : ℕ) (ht : t + rem + 1 = p * K) :
    (simTurns A p M b enc hK part dec rem t
      (A.stateFrom (A.passes (fullStream part x) (t / K))
        (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))).run x =
      dec (A.run p (fullStream part x)) := by
  set s := fullStream part x
  induction rem generalizing t with
  | zero =>
    have ht_eq : t + 1 = p * K := by omega
    have hmod : t % K + 1 = K := by
      have h1 : (t + 1) % K = 0 := by rw [ht_eq, Nat.mul_mod_left]
      have h2 : t % K < K := Nat.mod_lt t hK
      have h3 : (t % K + 1) % K = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      by_contra hne
      have hlt : t % K + 1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt] at h3
      omega
    have hdiv : t / K + 1 = p := by
      have h1 := Nat.div_add_mod t K
      have h2 : K * (t / K + 1) = K * p := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hK h2
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K)) s := by
      rw [← A.stateFrom_append]
      congr 1
      have htake : ((List.finRange K).take (t % K)).flatMap (fun j => part j (x j)) ++
            part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩) =
          ((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j) := by
        rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
        simp
      rw [htake, hmod, List.take_of_length_le (by simp)]
      rfl
    simp only [simTurns, NIHProtocol.run_speak, NIHProtocol.run_output]
    rw [hstep, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ,
      hdiv, ← Cslib.Streaming.MultiPass.run]
    cases dec (A.run p s) <;> rfl
  | succ rem ih =>
    simp only [simTurns, NIHProtocol.run_sendBits]
    have ht_lt : t < p * K := by omega
    have hdiv_lt : t / K < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j)) := by
      rw [← A.stateFrom_append]
      congr 1
      rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
      simp
    rw [hstep]
    by_cases hmod : t % K + 1 = K
    · rw [ite_eq_left_iff.mpr fun h => absurd hmod h]
      have htake_full :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) = s := by
        rw [hmod, List.take_of_length_le (by simp)]; rfl
      rw [htake_full, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ]
      have hdiv_succ : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_div_right _ hK]
      have hmod_succ : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_mod_right]
      have hdiv_next_lt : t / K + 1 < p := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 < p * K := by omega
        nlinarith
      rw [A.decode_enc henc (A.passes_mem_reachable hm hdiv_next_lt)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_succ, hmod_succ] at hrec
      simpa using hrec
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmod]
      have hmod_lt : t % K + 1 < K := by have := Nat.mod_lt t hK; omega
      have hdiv_same : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hmod_same : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      have hpref :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) <+: s :=
        prefix_flatMap_take (fun j => part j (x j)) (List.finRange K) (t % K + 1)
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hdiv_lt hpref)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_same, hmod_same] at hrec
      exact hrec

/-- Exact correctness of `toNIHProtocol`: whenever `enc` is injective on `A.reachable p M` and
`fullStream part x` has length at most `M`, the `K`-player simulation outputs
`dec (A.run p (fullStream part x))`. -/
theorem run_toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} (hp : 0 < p)
    {enc : σ → Cslib.BitString b} (henc : Set.InjOn enc (A.reachable p M))
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M) :
    (toNIHProtocol A p M b enc hK part dec).run x = dec (A.run p (fullStream part x)) := by
  have h1 : 0 + (p * K - 1) + 1 = p * K := by
    have : 1 ≤ p * K := Nat.mul_pos hp hK
    omega
  have h := run_simTurns A henc hK part dec hm (p * K - 1) 0 h1
  simpa [toNIHProtocol] using h

end Cslib.Communication.NIH
