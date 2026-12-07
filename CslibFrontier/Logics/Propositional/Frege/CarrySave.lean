/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sized Frege tautology compilation and binary carry-save arithmetic

This module builds the propositional Frege toolkit used by Buss's (1987) polynomial-size
non-extended Frege refutations of the pigeonhole principle [Cook and Reckhow][CookReckhow1979]:

1. **Sized tautology compilation**
   (`Cslib.Logic.PL.Frege.derivesIn_tautSubst`, using canonical `Cslib.Logic.PL.Proposition.subst`):
   any propositional tautology `ψ : Formula (Fin k)` over `k` template atoms, instantiated with
   arbitrary formulas `A : Fin k → Formula V` of size at most `M`, has a pure `Frege.IsProof`
   (zero extension variables) of total symbol size `O_{k, |ψ|}(M + 1)` — strictly linear in `M`
   for every fixed template `ψ`.
2. **Polynomial-size carry-save binary trees and linear-in-`b` ripple-carry arithmetic**
   (`Cslib.Logic.PL.Frege.CarrySave`):
   * `csaS`, `csaC`, `csaPair`, `csaTree`, `csaTreePairs`: balanced binary carry-save trees
     reducing `m` Boolean formulas to a pair of `b`-bit binary vectors in depth `⌈log₂ m⌉`,
     keeping every bit formula of polynomial size `O(m^8)`.
   * `addBin`, `borrow`, `leBin`: ripple-carry addition and borrow-chain comparison in which the
     carried bit appears **once** per step (`maj3 u v c = (u ∧ v) ∨ (c ∧ (u ∨ v))`), so all
     `b`-bit sums and comparisons have size `O(b · M)` (linear in `b`).
3. **Frege proofs of binary arithmetic laws** (all via `GrowsSize`, appending reusable lines onto
   an existing `Frege.IsProof Γ L` with polynomial total symbol size):
   * congruence, commutativity, associativity, and zero identities for `addBin` (mod `2^b`, no
     overflow hypotheses needed);
   * the 3-to-2 carry-save identity `addBin (csaS X Y Z) (csaC X Y Z) ≡ addBin (addBin X Y) Z` and
     the 4-to-2 `csaPair` homomorphism `val (csaPair P Q) ≡ addBin (val P) (val Q)`;
   * congruence, reflexivity, transitivity, and no-overflow additive monotonicity of `leBin`;
   * exact constant arithmetic `constBin b k₁ + constBin b k₂ ≡ constBin b (k₁ + k₂)` and
     `¬(constBin b k₁ ≤ constBin b k₂)` for `k₂ < k₁ < 2^b`.

## Main definitions

* `Cslib.Logic.PL.Frege.DerivesIn`, `Cslib.Logic.PL.Frege.GrowsSize`: symbol-size-tracked Frege
  derivability and proof extension.
* `Cslib.Logic.PL.Frege.CarrySave.BinVec`, `Cslib.Logic.PL.Frege.CarrySave.BinPair`,
  `Cslib.Logic.PL.Frege.CarrySave.csaPair`, `Cslib.Logic.PL.Frege.CarrySave.csaTree`,
  `Cslib.Logic.PL.Frege.CarrySave.csaTreePairs`, `Cslib.Logic.PL.Frege.CarrySave.addBin`,
  `Cslib.Logic.PL.Frege.CarrySave.leBin`, `Cslib.Logic.PL.Frege.CarrySave.constBin`.

## Main results

* `Cslib.Logic.PL.Frege.derivesIn_tautSubst`: linear-in-`M` Frege compilation of fixed-atom
  propositional tautologies.
* `Cslib.Logic.PL.Frege.CarrySave.grows_addBin_comm`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_addBin_assoc`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_csaPair_eq`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_leBin_trans`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_leBin_add`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_constBin_add`,
  `Cslib.Logic.PL.Frege.CarrySave.grows_not_leBin_constBin`.

## References

* [S. R. Buss, *Polynomial size proofs of the propositional pigeonhole principle*][Buss1987]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL.Frege

open Formula

attribute [local simp] subst_and subst_or subst_imp

/-! ### Formula substitution helpers and symbol-size bounds -/

section Subst

variable {U V : Type*}

@[simp] theorem subst_atom (f : U → Formula V) (u : U) :
    Proposition.subst f (var u) = f u := rfl

@[simp] theorem subst_falsum (f : U → Formula V) :
    Proposition.subst f (⊥ : Formula U) = ⊥ := rfl

theorem subst_neg (f : U → Formula V) (A : Formula U) :
    Proposition.subst f (Proposition.neg A) = Proposition.neg (Proposition.subst f A) := rfl

@[simp] theorem subst_iff (f : U → Formula V) (A B : Formula U) :
    Proposition.subst f (Formula.iff A B) =
      Formula.iff (Proposition.subst f A) (Proposition.subst f B) := rfl

/-- Symbol size of a substituted formula: if every substituted atom has size at most `M`, then
`(Proposition.subst f ψ).size ≤ ψ.size * (M + 1)`. -/
private theorem size_subst_le_succ {f : U → Formula V} {M : ℕ} (hf : ∀ u, (f u).size ≤ M) :
    ∀ ψ : Formula U, (Proposition.subst f ψ).size ≤ ψ.size * (M + 1)
  | .atom u => by
    have := hf u
    simp only [Proposition.subst, Proposition.size]
    omega
  | .falsum => by simp [Proposition.subst, Proposition.size]
  | .and A B => by
    have hA := size_subst_le_succ hf A
    have hB := size_subst_le_succ hf B
    rw [subst_and]; simp only [Proposition.size]
    nlinarith
  | .or A B => by
    have hA := size_subst_le_succ hf A
    have hB := size_subst_le_succ hf B
    rw [subst_or]; simp only [Proposition.size]
    nlinarith
  | .imp A B => by
    have hA := size_subst_le_succ hf A
    have hB := size_subst_le_succ hf B
    rw [subst_imp]; simp only [Proposition.size]
    nlinarith

end Subst

/-! ### Symbol-size-tracked Frege derivability and proof extension -/

section SizedFrege

variable {V : Type*}

/-- `φ` has a pure Frege proof from `Γ` of total symbol size (`Frege.proofSize`) at most `s`. -/
@[expose] def DerivesIn (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ M, Frege.IsProof Γ M ∧ φ ∈ M ∧ proofSize M ≤ s

/-- `L'` extends a Frege proof `L` from `Γ` by prepending lines of total symbol size at most `s`. -/
@[expose] def GrowsSize (Γ L L' : List (Formula V)) (s : ℕ) : Prop :=
  ∃ M, L' = M ++ L ∧ Frege.IsProof Γ L' ∧ proofSize M ≤ s

theorem DerivesIn.mono {Γ : List (Formula V)} {φ : Formula V} {s t : ℕ}
    (h : DerivesIn Γ φ s) (hst : s ≤ t) : DerivesIn Γ φ t :=
  let ⟨M, hM, hφ, hs⟩ := h
  ⟨M, hM, hφ, hs.trans hst⟩

theorem DerivesIn.dAx {Γ : List (Formula V)} {φ : Formula V} (h : Frege.IsAxiom φ) :
    DerivesIn Γ φ φ.size :=
  ⟨[φ], Frege.IsProof.nil.ax h, List.mem_cons_self, by simp⟩

theorem DerivesIn.dHyp {Γ : List (Formula V)} {φ : Formula V} (h : φ ∈ Γ) :
    DerivesIn Γ φ φ.size :=
  ⟨[φ], Frege.IsProof.nil.hyp h, List.mem_cons_self, by simp⟩

theorem DerivesIn.dMp {Γ : List (Formula V)} {φ ψ : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesIn Γ (imp φ ψ) s₁) (h₂ : DerivesIn Γ φ s₂) :
    DerivesIn Γ ψ (ψ.size + s₁ + s₂) := by
  obtain ⟨M₁, hM₁, h1, hs₁⟩ := h₁
  obtain ⟨M₂, hM₂, h2, hs₂⟩ := h₂
  refine ⟨ψ :: (M₂ ++ M₁), (hM₁.append hM₂).mp (List.mem_append_left _ h2)
    (List.mem_append_right _ h1), List.mem_cons_self, ?_⟩
  simp only [proofSize_cons, proofSize_append]
  omega

theorem GrowsSize.refl {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L) : GrowsSize Γ L L 0 :=
  ⟨[], rfl, hL, le_rfl⟩

theorem GrowsSize.proof {Γ L L' : List (Formula V)} {s : ℕ} (h : GrowsSize Γ L L' s) :
    Frege.IsProof Γ L' :=
  let ⟨_, _, hL', _⟩ := h
  hL'

theorem GrowsSize.subset {Γ L L' : List (Formula V)} {s : ℕ} (h : GrowsSize Γ L L' s) :
    ∀ φ ∈ L, φ ∈ L' := by
  obtain ⟨M, rfl, -, -⟩ := h
  exact fun _ hφ => List.mem_append_right M hφ

theorem GrowsSize.mono {Γ L L' : List (Formula V)} {s t : ℕ} (h : GrowsSize Γ L L' s)
    (hst : s ≤ t) : GrowsSize Γ L L' t :=
  let ⟨M, hEq, hL', hs⟩ := h
  ⟨M, hEq, hL', hs.trans hst⟩

theorem GrowsSize.trans {Γ L L₁ L₂ : List (Formula V)} {s₁ s₂ : ℕ}
    (h₁ : GrowsSize Γ L L₁ s₁) (h₂ : GrowsSize Γ L₁ L₂ s₂) :
    GrowsSize Γ L L₂ (s₁ + s₂) := by
  obtain ⟨M₁, rfl, -, hs₁⟩ := h₁
  obtain ⟨M₂, rfl, hL₂, hs₂⟩ := h₂
  refine ⟨M₂ ++ M₁, by simp [List.append_assoc], by simpa [List.append_assoc] using hL₂, ?_⟩
  rw [proofSize_append]
  omega

/-- Replay a `DerivesIn (Γ ++ Δ)` proof on top of a `Frege.IsProof Γ L` containing `Δ`, keeping
the exact symbol-size budget `s`. -/
theorem GrowsSize.cut {Γ Δ L : List (Formula V)} {φ : Formula V} {s : ℕ}
    (hL : Frege.IsProof Γ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) (hφ : DerivesIn (Γ ++ Δ) φ s) :
    ∃ L', GrowsSize Γ L L' s ∧ φ ∈ L' := by
  obtain ⟨M, hM, hφM, hsM⟩ := hφ
  suffices h : ∀ (M : List (Formula V)), Frege.IsProof (Γ ++ Δ) M →
      ∃ M', Frege.IsProof Γ (M' ++ L) ∧ proofSize M' ≤ proofSize M ∧
        ∀ χ ∈ M, χ ∈ M' ++ L by
    obtain ⟨M', hM', hs', hmem⟩ := h M hM
    exact ⟨M' ++ L, ⟨M', rfl, hM', hs'.trans hsM⟩, hmem φ hφM⟩
  intro M hM
  induction hM with
  | nil => exact ⟨[], hL, le_rfl, by simp⟩
  | @hyp M₀ χ _ hχ ih =>
    obtain ⟨M', hM', hs', hmem⟩ := ih
    rcases List.mem_append.1 hχ with hΓ | hΔ'
    · exact ⟨χ :: M', hM'.hyp hΓ, by simp only [proofSize_cons]; omega,
        List.forall_mem_cons.2 ⟨List.mem_cons_self,
          fun τ hτ => List.mem_cons_of_mem _ (hmem τ hτ)⟩⟩
    · exact ⟨M', hM', hs'.trans (by simp only [proofSize_cons]; omega),
        List.forall_mem_cons.2 ⟨List.mem_append_right _ (hΔ χ hΔ'), hmem⟩⟩
  | @ax M₀ χ _ hax ih =>
    obtain ⟨M', hM', hs', hmem⟩ := ih
    exact ⟨χ :: M', hM'.ax hax, by simp only [proofSize_cons]; omega,
      List.forall_mem_cons.2 ⟨List.mem_cons_self,
        fun τ hτ => List.mem_cons_of_mem _ (hmem τ hτ)⟩⟩
  | @mp M₀ χ τ _ h₁ h₂ ih =>
    obtain ⟨M', hM', hs', hmem⟩ := ih
    exact ⟨τ :: M', hM'.mp (hmem _ h₁) (hmem _ h₂), by simp only [proofSize_cons]; omega,
      List.forall_mem_cons.2 ⟨List.mem_cons_self,
        fun ξ hξ => List.mem_cons_of_mem _ (hmem ξ hξ)⟩⟩

/-- Append a `DerivesIn Γ φ s` proof onto `L`. -/
theorem GrowsSize.of_derivesIn {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {φ : Formula V} {s : ℕ} (hφ : DerivesIn Γ φ s) :
    ∃ L', GrowsSize Γ L L' s ∧ φ ∈ L' := by
  obtain ⟨M, hM, hφM, hsM⟩ := hφ
  exact ⟨M ++ L, ⟨M, rfl, hL.append hM, hsM⟩, List.mem_append_left L hφM⟩

/-- Append a single modus ponens step onto `L`. -/
theorem GrowsSize.mp {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L) {φ ψ : Formula V}
    (h₁ : imp φ ψ ∈ L) (h₂ : φ ∈ L) : GrowsSize Γ L (ψ :: L) ψ.size :=
  ⟨[ψ], rfl, hL.mp h₂ h₁, by simp only [proofSize_cons, proofSize_nil, add_zero, le_rfl]⟩

/-! ### Core sized Hilbert combinators -/

private theorem dId {Γ : List (Formula V)} (φ : Formula V) :
    DerivesIn Γ (imp φ φ) (25 * φ.size + 20) := by
  refine (((DerivesIn.dAx (.s φ (imp φ φ) φ)).dMp (DerivesIn.dAx (.k φ (imp φ φ)))).dMp
    (DerivesIn.dAx (.k φ φ))).mono ?_
  simp only [Proposition.size]
  omega

private theorem dLift {Γ : List (Formula V)} (a : Formula V) {φ : Formula V} {s : ℕ}
    (h : DerivesIn Γ φ s) : DerivesIn Γ (imp a φ) (s + 3 * φ.size + 2 * a.size + 4) := by
  refine ((DerivesIn.dAx (.k φ a)).dMp h).mono ?_
  simp only [Proposition.size]
  omega

private theorem dTrans {Γ : List (Formula V)} {A B C : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesIn Γ (imp A B) s₁) (h₂ : DerivesIn Γ (imp B C) s₂) :
    DerivesIn Γ (imp A C) (s₁ + s₂ + 15 * (A.size + B.size + C.size) + 25) := by
  refine (((DerivesIn.dAx (.s A B C)).dMp (dLift A h₂)).dMp h₁).mono ?_
  simp only [Proposition.size]
  omega

private theorem dFlip {Γ : List (Formula V)} {A B C : Formula V} {s : ℕ}
    (h : DerivesIn Γ (imp A (imp B C)) s) :
    DerivesIn Γ (imp B (imp A C)) (s + 50 * (A.size + B.size + C.size) + 80) := by
  refine (dTrans (DerivesIn.dAx (.k B A)) ((DerivesIn.dAx (.s A B C)).dMp h)).mono ?_
  simp only [Proposition.size]
  omega

private theorem dCompR {Γ : List (Formula V)} (A : Formula V) {B C : Formula V} {s : ℕ}
    (h : DerivesIn Γ (imp B C) s) :
    DerivesIn Γ (imp (imp A B) (imp A C)) (s + 15 * (A.size + B.size + C.size) + 25) := by
  refine ((DerivesIn.dAx (.s A B C)).dMp (dLift A h)).mono ?_
  simp only [Proposition.size]
  omega

private theorem dCompRScheme {Γ : List (Formula V)} (A B C : Formula V) :
    DerivesIn Γ (imp (imp B C) (imp (imp A B) (imp A C)))
      (100 * (A.size + B.size + C.size) + 150) := by
  refine (dTrans (DerivesIn.dAx (.k (imp B C) A)) (DerivesIn.dAx (.s A B C))).mono ?_
  simp only [Proposition.size]
  omega

private theorem dCompL {Γ : List (Formula V)} (C : Formula V) {A B : Formula V} {s : ℕ}
    (h : DerivesIn Γ (imp A B) s) :
    DerivesIn Γ (imp (imp B C) (imp A C)) (s + 310 * (A.size + B.size + C.size) + 470) := by
  refine ((dFlip (dCompRScheme A B C)).dMp h).mono ?_
  simp only [Proposition.size]
  omega

private theorem dExFalso {Γ : List (Formula V)} (φ : Formula V) :
    DerivesIn Γ (imp ⊥ φ) (100 * φ.size + 120) := by
  have hk := DerivesIn.dAx (Γ := Γ) (.k (⊥ : Formula V) (Proposition.neg φ))
  have hd := DerivesIn.dAx (Γ := Γ) (.dne φ)
  refine (dTrans hk hd).mono ?_
  simp only [Proposition.size]
  omega

/-- Proof by cases on `A`: from `A → G` and `¬A → G`, derive `G`. -/
private theorem dCaseSplit {Γ : List (Formula V)} {A G : Formula V} {s₁ s₂ : ℕ}
    (h₁ : DerivesIn Γ (imp A G) s₁) (h₂ : DerivesIn Γ (imp (Proposition.neg A) G) s₂) :
    DerivesIn Γ G (s₁ + s₂ + 2000 * (A.size + G.size) + 3000) := by
  have h1' := dCompL (⊥ : Formula V) h₁
  have h2' := dCompL (⊥ : Formula V) h₂
  have hbot := ((DerivesIn.dAx (.s (Proposition.neg G) (Proposition.neg A) ⊥)).dMp h2').dMp h1'
  refine ((DerivesIn.dAx (.dne G)).dMp hbot).mono ?_
  simp only [Proposition.size]
  omega

private theorem size_imps_le {Δ : List (Formula V)} {R : Formula V} {B : ℕ}
    (hΔ : ∀ δ ∈ Δ, δ.size ≤ B) : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size := by
  induction Δ with
  | nil => simp
  | cons a Δ ih =>
    have ha := hΔ a List.mem_cons_self
    have htail := ih fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    simp only [imps_cons, Proposition.size, List.length_cons, Nat.succ_mul]
    omega

private theorem dImpsLift {Γ : List (Formula V)} {φ : Formula V} {s B : ℕ} (h : DerivesIn Γ φ s) :
    ∀ (Δ : List (Formula V)), (∀ δ ∈ Δ, δ.size ≤ B) →
      DerivesIn Γ (imps Δ φ)
        (s + Δ.length * (4 * (Δ.length * (B + 1) + φ.size) + 2 * B + 4))
  | [], _ => by simpa using h
  | a :: Δ, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    have ih := dImpsLift h Δ hΔ'
    have hsz : (imps Δ φ).size ≤ Δ.length * (B + 1) + φ.size := size_imps_le hΔ'
    refine (dLift a ih).mono ?_
    simp only [List.length_cons]
    nlinarith

private theorem dImpsMem {Γ : List (Formula V)} {B : ℕ} :
    ∀ {Δ : List (Formula V)} {a : Formula V}, a ∈ Δ → (∀ δ ∈ Δ, δ.size ≤ B) →
      DerivesIn Γ (imps Δ a) (Δ.length * (50 * (Δ.length * (B + 1) + B) + 80) + 50 * B + 50)
  | [], _, ha, _ => by simp at ha
  | b :: Δ, a, ha, hΔ => by
    have hb := hΔ b List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    rcases List.mem_cons.1 ha with rfl | hmem
    · have hself : ∀ (Θ : List (Formula V)), (∀ δ ∈ Θ, δ.size ≤ B) →
          DerivesIn Γ (imp a (imps Θ a))
            (25 * a.size + 20 + Θ.length * (25 * (Θ.length * (B + 1) + a.size + B) + 40)) := by
        intro Θ hΘ
        induction Θ with
        | nil => simpa using dId (Γ := Γ) a
        | cons c Θ ihΘ =>
          have hc := hΘ c List.mem_cons_self
          have hΘ' : ∀ δ ∈ Θ, δ.size ≤ B := fun δ hδ => hΘ δ (List.mem_cons_of_mem _ hδ)
          have hsz : (imps Θ a).size ≤ Θ.length * (B + 1) + a.size := size_imps_le hΘ'
          have hstep := dTrans (ihΘ hΘ') (DerivesIn.dAx (.k (imps Θ a) c))
          refine hstep.mono ?_
          simp only [List.length_cons, Proposition.size]
          nlinarith
      refine (hself Δ hΔ').mono ?_
      have hmul : Δ.length * a.size ≤ Δ.length * B := Nat.mul_le_mul_left _ hb
      have hsq : Δ.length * (Δ.length * (B + 1)) ≤ (Δ.length + 1) * ((Δ.length + 1) * (B + 1)) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ (Nat.le_succ _))
      simp only [List.length_cons]
      nlinarith
    · have ih := dImpsMem (Γ := Γ) hmem hΔ'
      have ha_sz : a.size ≤ B := hΔ' a hmem
      have hsz : (imps Δ a).size ≤ Δ.length * (B + 1) + B :=
        (size_imps_le hΔ').trans (by omega)
      refine (dLift b ih).mono ?_
      simp only [List.length_cons]
      nlinarith

private theorem dImpsDist {Γ : List (Formula V)} (q R : Formula V) {B : ℕ} :
    ∀ (Δ : List (Formula V)), (∀ δ ∈ Δ, δ.size ≤ B) →
      DerivesIn Γ (imp (imps Δ (imp q R)) (imp (imps Δ q) (imps Δ R)))
        (25 * (q.size + R.size + 1) + 20 +
          Δ.length * (250 * (q.size + Δ.length * (B + 1) + B + R.size + 1) + 200))
  | [], _ => by simpa [imps_nil, Proposition.size] using dId (Γ := Γ) (imp q R)
  | a :: Δ, hΔ => by
    have ha := hΔ a List.mem_cons_self
    have hΔ' : ∀ δ ∈ Δ, δ.size ≤ B := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
    have ih := dImpsDist (Γ := Γ) q R Δ hΔ'
    have hs1 := DerivesIn.dAx (Γ := Γ)
      (.s a (imps Δ (imp q R)) (imp (imps Δ q) (imps Δ R)))
    have hs2 := DerivesIn.dAx (Γ := Γ) (.s a (imps Δ q) (imps Δ R))
    have hstep := dTrans (hs1.dMp (dLift a ih)) hs2
    have hsz1 : (imps Δ (imp q R)).size ≤ Δ.length * (B + 1) + (q.size + R.size + 1) :=
      size_imps_le hΔ'
    have hsz2 : (imps Δ q).size ≤ Δ.length * (B + 1) + q.size := size_imps_le hΔ'
    have hsz3 : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size := size_imps_le hΔ'
    refine hstep.mono ?_
    simp only [List.length_cons, Proposition.size]
    nlinarith

private theorem dImpsMp {Γ : List (Formula V)} {Δ : List (Formula V)} {q R : Formula V}
    {s₁ s₂ B : ℕ} (hΔ : ∀ δ ∈ Δ, δ.size ≤ B)
    (h₁ : DerivesIn Γ (imps Δ (imp q R)) s₁) (h₂ : DerivesIn Γ (imps Δ q) s₂) :
    DerivesIn Γ (imps Δ R)
      (s₁ + s₂ + 60 * (q.size + R.size + 1) +
        Δ.length * (350 * (q.size + Δ.length * (B + 1) + B + R.size + 1) + 300)) := by
  have hdist := dImpsDist (Γ := Γ) q R Δ hΔ
  have hsz2 : (imps Δ q).size ≤ Δ.length * (B + 1) + q.size := size_imps_le hΔ
  have hsz3 : (imps Δ R).size ≤ Δ.length * (B + 1) + R.size := size_imps_le hΔ
  refine ((hdist.dMp h₁).dMp h₂).mono ?_
  simp only [Proposition.size]
  nlinarith

/-! ### Semantic-to-Frege tautology compilation (`derivesIn_tautSubst`) -/

/-- Literal formula of `A` under Boolean polarity `b`: `A` if `b = true`, `¬A` if `b = false`. -/
private def litForm (A : Formula V) (b : Bool) : Formula V :=
  if b then A else Proposition.neg A

private theorem size_litForm_le (A : Formula V) (b : Bool) : (litForm A b).size ≤ A.size + 2 := by
  cases b <;> simp [litForm, Proposition.neg, Proposition.size]

/-- Quadratic per-node size multiplier for `dEval` on a template of size `t` with `k` atoms. -/
private def evalMult (k t : ℕ) : ℕ :=
  6000 * (k + t + 3) ^ 2

private theorem size_litForm_mul_le {P : Formula V} {s t M : ℕ} (hP : P.size ≤ s * (M + 1))
    (hst : s ≤ t) (b : Bool) : (litForm P b).size ≤ (t + 2) * (M + 1) := by
  have h1 := size_litForm_le P b
  have h2 : s * (M + 1) ≤ t * (M + 1) := Nat.mul_le_mul_right _ hst
  nlinarith

private theorem evalMult_mono {k s t : ℕ} (hst : s ≤ t) : evalMult k s ≤ evalMult k t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k + s + 3 ≤ k + t + 3) 2)

/-- Unary step helper for `dEval`: lift an IH derivation from `s` to `t ≥ s + 1` and apply an
axiom `litForm P b → R` of size `≤ C * (M + 1)`. -/
private theorem dEvalUnary {Γ : List (Formula V)} {Δ : List (Formula V)} {P R : Formula V}
    {b : Bool} {k s t M C : ℕ} (hΔlen : Δ.length = k) (hΔsz : ∀ δ ∈ Δ, δ.size ≤ M + 2)
    (hst : s + 1 ≤ t) (hP : P.size ≤ s * (M + 1)) (hR : R.size ≤ (t + 2) * (M + 1))
    (hC : C ≤ 2000 * (k + t + 3) ^ 2)
    (hax : DerivesIn Γ (imp (litForm P b) R) (C * (M + 1)))
    (h₁ : DerivesIn Γ (imps Δ (litForm P b)) (s * evalMult k s * (M + 1))) :
    DerivesIn Γ (imps Δ R) (t * evalMult k t * (M + 1)) := by
  have hq : (litForm P b).size ≤ (t + 2) * (M + 1) := size_litForm_mul_le hP (by omega) b
  have h₁' : DerivesIn Γ (imps Δ (litForm P b)) (s * evalMult k t * (M + 1)) :=
    h₁.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (evalMult_mono (by omega))))
  have hlift := dImpsLift hax Δ hΔsz
  have hmp := dImpsMp hΔsz hlift h₁'
  refine hmp.mono ?_
  have h1 : (imp (litForm P b) R).size ≤ (2 * t + 5) * (M + 1) := by
    simp only [Proposition.size]; nlinarith
  have h2 : M + 2 ≤ 2 * (M + 1) := by omega
  have h3 : Δ.length * (M + 2 + 1) ≤ 3 * k * (M + 1) := by rw [hΔlen]; nlinarith
  have h4 : k * (k + t + 3) ≤ (k + t + 3) ^ 2 := by nlinarith
  have h5 : (t + 3) ≤ (k + t + 3) ^ 2 := by nlinarith
  have h6 : 1 ≤ (k + t + 3) ^ 2 := by nlinarith
  have h7 : k * (4 * (3 * k + 2 * t + 5) + 6) + 60 * (2 * t + 5) +
      k * (350 * (3 * k + 2 * t + 7) + 300) ≤ 4000 * (k + t + 3) ^ 2 := by nlinarith
  have ht : (s + 1) * evalMult k t ≤ t * evalMult k t := Nat.mul_le_mul_right _ hst
  rw [hΔlen] at h3 ⊢
  rw [evalMult] at ht ⊢
  nlinarith

/-- Binary step helper for `dEval`: combine a binary axiom with two IH derivations at sizes
`s₁` and `s₂` into a derivation at size `s₁ + s₂ + 1`. -/
private theorem dEvalBinary {Γ : List (Formula V)} {Δ : List (Formula V)} {P₁ P₂ R : Formula V}
    {b₁ b₂ : Bool} {k s₁ s₂ M C : ℕ} (hΔlen : Δ.length = k) (hΔsz : ∀ δ ∈ Δ, δ.size ≤ M + 2)
    (hP₁ : P₁.size ≤ s₁ * (M + 1)) (hP₂ : P₂.size ≤ s₂ * (M + 1))
    (hR : R.size ≤ (s₁ + s₂ + 1 + 2) * (M + 1))
    (hC : C ≤ 2000 * (k + (s₁ + s₂ + 1) + 3) ^ 2)
    (hax : DerivesIn Γ (imp (litForm P₁ b₁) (imp (litForm P₂ b₂) R)) (C * (M + 1)))
    (h₁ : DerivesIn Γ (imps Δ (litForm P₁ b₁)) (s₁ * evalMult k s₁ * (M + 1)))
    (h₂ : DerivesIn Γ (imps Δ (litForm P₂ b₂)) (s₂ * evalMult k s₂ * (M + 1))) :
    DerivesIn Γ (imps Δ R) ((s₁ + s₂ + 1) * evalMult k (s₁ + s₂ + 1) * (M + 1)) := by
  set t := s₁ + s₂ + 1
  have ht : t = s₁ + s₂ + 1 := rfl
  have hq₁ : (litForm P₁ b₁).size ≤ (t + 2) * (M + 1) := size_litForm_mul_le hP₁ (by omega) b₁
  have hq₂ : (litForm P₂ b₂).size ≤ (t + 2) * (M + 1) := size_litForm_mul_le hP₂ (by omega) b₂
  have h₁' : DerivesIn Γ (imps Δ (litForm P₁ b₁)) (s₁ * evalMult k t * (M + 1)) :=
    h₁.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (evalMult_mono (by omega))))
  have h₂' : DerivesIn Γ (imps Δ (litForm P₂ b₂)) (s₂ * evalMult k t * (M + 1)) :=
    h₂.mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (evalMult_mono (by omega))))
  have hlift := dImpsLift hax Δ hΔsz
  have hmp1 := dImpsMp hΔsz hlift h₁'
  have hmp2 := dImpsMp hΔsz hmp1 h₂'
  refine hmp2.mono ?_
  have h1 : (imp (litForm P₁ b₁) (imp (litForm P₂ b₂) R)).size ≤ (3 * t + 8) * (M + 1) := by
    simp only [Proposition.size]; nlinarith
  have h2 : (imp (litForm P₂ b₂) R).size ≤ (2 * t + 5) * (M + 1) := by
    simp only [Proposition.size]; nlinarith
  have h3 : Δ.length * (M + 2 + 1) ≤ 3 * k * (M + 1) := by rw [hΔlen]; nlinarith
  have h4 : k * (4 * (3 * k + 3 * t + 8) + 6) + 60 * (3 * t + 8) +
      k * (350 * (3 * k + 3 * t + 10) + 300) + 60 * (2 * t + 5) +
      k * (350 * (3 * k + 2 * t + 7) + 300) ≤ 4000 * (k + t + 3) ^ 2 := by nlinarith
  have hsum : s₁ * evalMult k t + s₂ * evalMult k t + evalMult k t = t * evalMult k t := by
    rw [ht]; ring
  rw [hΔlen] at h3 ⊢
  rw [evalMult] at hsum ⊢
  nlinarith

/-- Unified binary-connective step for `dEval`: any connective yielding `out` when `b₁ = d₁` or
`b₂ = d₂` and `!out` otherwise (covering `and`, `or`, and `imp`). -/
private theorem dEvalBin {Γ : List (Formula V)} {Δ : List (Formula V)} {k M s₁ s₂ : ℕ}
    (hΔlen : Δ.length = k) (hΔsz : ∀ δ ∈ Δ, δ.size ≤ M + 2)
    {P₁ P₂ R : Formula V} (hsz₁ : P₁.size ≤ s₁ * (M + 1)) (hsz₂ : P₂.size ≤ s₂ * (M + 1))
    (hRsz : R.size ≤ (s₁ + s₂ + 1) * (M + 1))
    (d₁ d₂ out : Bool) {b₁ b₂ res : Bool}
    (hres : res = if b₁ == d₁ || b₂ == d₂ then out else !out)
    (hax₁ : DerivesIn Γ (imp (litForm P₁ d₁) (litForm R out))
      ((1000 * (s₁ + s₂ + 1) + 1500) * (M + 1)))
    (hax₂ : DerivesIn Γ (imp (litForm P₂ d₂) (litForm R out))
      ((1000 * (s₁ + s₂ + 1) + 1500) * (M + 1)))
    (hax₁₂ : DerivesIn Γ (imp (litForm P₁ !d₁) (imp (litForm P₂ !d₂) (litForm R !out)))
      ((1000 * (s₁ + s₂ + 1) + 1500) * (M + 1)))
    (ih₁ : DerivesIn Γ (imps Δ (litForm P₁ b₁)) (s₁ * evalMult k s₁ * (M + 1)))
    (ih₂ : DerivesIn Γ (imps Δ (litForm P₂ b₂)) (s₂ * evalMult k s₂ * (M + 1))) :
    DerivesIn Γ (imps Δ (litForm R res))
      ((s₁ + s₂ + 1) * evalMult k (s₁ + s₂ + 1) * (M + 1)) := by
  subst hres
  have hR : ∀ b, (litForm R b).size ≤ (s₁ + s₂ + 1 + 2) * (M + 1) :=
    size_litForm_mul_le hRsz le_rfl
  have hC : 1000 * (s₁ + s₂ + 1) + 1500 ≤ 2000 * (k + (s₁ + s₂ + 1) + 3) ^ 2 := by nlinarith
  by_cases h1 : b₁ = d₁
  · subst h1
    simpa using dEvalUnary hΔlen hΔsz (by omega) hsz₁ (hR out) hC hax₁ ih₁
  · by_cases h2 : b₂ = d₂
    · subst h2
      simpa [beq_iff_eq, h1] using dEvalUnary hΔlen hΔsz (by omega) hsz₂ (hR out) hC hax₂ ih₂
    · have hb₁ : b₁ = !d₁ := by cases b₁ <;> cases d₁ <;> simp_all
      have hb₂ : b₂ = !d₂ := by cases b₂ <;> cases d₂ <;> simp_all
      subst hb₁; subst hb₂
      simpa [beq_iff_eq] using dEvalBinary hΔlen hΔsz hsz₁ hsz₂ (hR !out) hC hax₁₂ ih₁ ih₂

private theorem dEval {Γ : List (Formula V)} {k : ℕ} (A : Fin k → Formula V) {M : ℕ}
    (hA : ∀ i, (A i).size ≤ M) (σ : Fin k → Bool) :
    ∀ ψ : Formula (Fin k),
      DerivesIn Γ (imps ((List.finRange k).map fun i => litForm (A i) (σ i))
        (litForm (Proposition.subst A ψ) (ψ.eval σ)))
        (ψ.size * evalMult k ψ.size * (M + 1)) := by
  set Δ := (List.finRange k).map fun i => litForm (A i) (σ i)
  have hΔlen : Δ.length = k := by simp [Δ]
  have hΔsz : ∀ δ ∈ Δ, δ.size ≤ M + 2 := by
    intro δ hδ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hδ
    exact (size_litForm_le (A i) (σ i)).trans (by have := hA i; omega)
  have hΔmul : Δ.length * (M + 2 + 1) ≤ 3 * k * (M + 1) := by
    rw [hΔlen]
    nlinarith
  intro ψ
  induction ψ with
  | atom i =>
    have hmem : litForm (A i) (σ i) ∈ Δ := List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    refine (dImpsMem hmem hΔsz).mono ?_
    have h1 : k * (50 * (3 * k + 2) + 80) + 100 + 50 ≤ 6000 * (k + 1 + 3) ^ 2 := by nlinarith
    simp only [hΔlen, Proposition.size, one_mul, evalMult] at hΔmul ⊢
    nlinarith
  | falsum =>
    have hid : DerivesIn Γ (Proposition.neg (⊥ : Formula V)) 45 :=
      (dId (Γ := Γ) ⊥).mono (by simp [Proposition.size])
    refine (dImpsLift hid Δ hΔsz).mono ?_
    have h1 : 45 + k * (4 * (3 * k + 3) + 6) ≤ 6000 * (k + 1 + 3) ^ 2 := by nlinarith
    simp only [hΔlen, Proposition.size, one_mul, evalMult] at hΔmul ⊢
    nlinarith
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hsz₁ := size_subst_le_succ hA ψ₁
    have hsz₂ := size_subst_le_succ hA ψ₂
    refine dEvalBin hΔlen hΔsz hsz₁ hsz₂ ?_ false false false ?_ ?_ ?_ ?_ ih₁ ih₂
    · simp only [subst_and, Proposition.size]
      nlinarith
    · rw [Proposition.eval_and_bool]
      cases ψ₁.eval σ <;> cases ψ₂.eval σ <;> rfl
    · exact (dCompL (Γ := Γ) (⊥ : Formula V) (DerivesIn.dAx (.andElimL _ _))).mono (by
        simp only [Proposition.size]
        nlinarith)
    · exact (dCompL (Γ := Γ) (⊥ : Formula V) (DerivesIn.dAx (.andElimR _ _))).mono (by
        simp only [Proposition.size]
        nlinarith)
    · exact (DerivesIn.dAx (.andIntro _ _)).mono (by
        simp only [litForm, Bool.not_false, ↓reduceIte, Proposition.size]
        nlinarith)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    have hsz₁ := size_subst_le_succ hA ψ₁
    have hsz₂ := size_subst_le_succ hA ψ₂
    refine dEvalBin hΔlen hΔsz hsz₁ hsz₂ ?_ true true true ?_ ?_ ?_ ?_ ih₁ ih₂
    · simp only [subst_or, Proposition.size]
      nlinarith
    · rw [Proposition.eval_or_bool]
      cases ψ₁.eval σ <;> cases ψ₂.eval σ <;> rfl
    · exact (DerivesIn.dAx (.orIntroL _ _)).mono (by
        simp only [litForm, ↓reduceIte, Proposition.size]
        nlinarith)
    · exact (DerivesIn.dAx (.orIntroR _ _)).mono (by
        simp only [litForm, ↓reduceIte, Proposition.size]
        nlinarith)
    · exact (DerivesIn.dAx (.orElim _ _ ⊥)).mono (by
        simp only [Proposition.size]
        nlinarith)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    let q := Proposition.subst A ψ₂
    have hsz₁ := size_subst_le_succ hA ψ₁
    have hsz₂ : q.size ≤ ψ₂.size * (M + 1) := size_subst_le_succ hA ψ₂
    have hax₁₂ := dTrans (dFlip (dId (Γ := Γ) (imp (Proposition.subst A ψ₁) q)))
      (dFlip (dCompRScheme (Γ := Γ) (imp (Proposition.subst A ψ₁) q) q ⊥))
    refine dEvalBin hΔlen hΔsz hsz₁ hsz₂ ?_ false true true ?_ ?_ ?_ ?_ ih₁ ih₂
    · simp only [subst_imp, Proposition.size]
      nlinarith
    · rw [Proposition.eval_imp_bool]
      cases ψ₁.eval σ <;> cases ψ₂.eval σ <;> rfl
    · exact (dCompR (Γ := Γ) _ (dExFalso _)).mono (by
        simp only [Proposition.size]
        nlinarith)
    · exact (DerivesIn.dAx (.k _ _)).mono (by
        simp only [litForm, ↓reduceIte, Proposition.size]
        nlinarith)
    · exact hax₁₂.mono (by
        simp only [Proposition.size]
        nlinarith)

/-- Discharge a list of case-split formulas `As` from the outside via `dCaseSplit`, given
derivations under every Boolean polarity assignment `σ : Fin As.length → Bool`. -/
private theorem dDischargeAll {Γ : List (Formula V)} {G : Formula V} {M gsz : ℕ}
    (hG : G.size ≤ gsz * (M + 1)) :
    ∀ (As : List (Formula V)) (B : ℕ), (∀ a ∈ As, a.size ≤ M) →
      (∀ σ : Fin As.length → Bool,
        DerivesIn Γ (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G)
          (B * (M + 1))) →
      DerivesIn Γ G ((2 ^ As.length * (B + 10000 * (As.length + gsz + 2))) * (M + 1))
  | [], B, _, hall => by
    have h0 := hall Fin.elim0
    simp only [List.length_nil, List.finRange_zero, List.map_nil, imps_nil] at h0
    refine h0.mono ?_
    simp only [List.length_nil, pow_zero, one_mul]
    nlinarith
  | a :: As, B, hAs, hall => by
    have ha : a.size ≤ M := hAs a List.mem_cons_self
    have hAs' : ∀ x ∈ As, x.size ≤ M := fun x hx => hAs x (List.mem_cons_of_mem _ hx)
    have hstep : ∀ σ : Fin As.length → Bool,
        DerivesIn Γ (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G)
          ((2 * B + 10000 * (As.length + gsz + 2)) * (M + 1)) := by
      intro σ
      have hcons (b : Bool) :
          DerivesIn Γ
            (imp (litForm a b)
              (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G))
            (B * (M + 1)) := by
        simpa [List.finRange_succ, List.map_map, Function.comp_def, imps_cons] using
          hall (Fin.cons (α := fun _ => Bool) b σ)
      have hT : DerivesIn Γ
          (imp a (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G))
          (B * (M + 1)) := hcons true
      have hF : DerivesIn Γ
          (imp (Proposition.neg a)
            (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G))
          (B * (M + 1)) := hcons false
      have hszΔ : (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i)) G).size ≤
          As.length * (M + 3) + gsz * (M + 1) := by
        refine (size_imps_le (B := M + 2) fun δ hδ => ?_).trans ?_
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hδ
          exact (size_litForm_le As[i] (σ i)).trans
            (by have := hAs' As[i] (List.getElem_mem _); omega)
        · simp only [List.length_map, List.length_finRange]
          nlinarith
      refine (dCaseSplit hT hF).mono ?_
      have h1 : As.length * (M + 3) ≤ 3 * As.length * (M + 1) := by nlinarith
      nlinarith
    have ih := dDischargeAll hG As (2 * B + 10000 * (As.length + gsz + 2)) hAs' hstep
    refine ih.mono ?_
    have hpow : 2 ^ (a :: As).length = 2 * 2 ^ As.length := by
      simp [List.length_cons, pow_succ, mul_comm]
    rw [hpow, List.length_cons]
    have hpos : 1 ≤ 2 ^ As.length := Nat.one_le_two_pow
    nlinarith

/-- Explicit constant multiplier for compiling a `k`-atom tautology of template size `t`. -/
@[expose] def tautBound (k t : ℕ) : ℕ :=
  2 ^ k * (t * (6000 * (k + t + 3) ^ 2) + 10000 * (k + t + 2))

/-- **Sized Frege tautology compilation**: every propositional tautology `ψ : Formula (Fin k)`,
instantiated with arbitrary formulas `A : Fin k → Formula V` of size at most `M`, has a pure Frege
proof of total symbol size at most `tautBound k ψ.size * (M + 1)`. -/
theorem derivesIn_tautSubst {Γ : List (Formula V)} {k : ℕ} (ψ : Formula (Fin k))
    (hψ : ∀ σ : Fin k → Bool, ψ.eval σ = true)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M) :
    DerivesIn Γ (Proposition.subst A ψ) (tautBound k ψ.size * (M + 1)) := by
  let As : List (Formula V) := (List.finRange k).map A
  have hAs_len : As.length = k := by simp [As]
  have hAs_sz : ∀ a ∈ As, a.size ≤ M := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact hA i
  have hG : (Proposition.subst A ψ).size ≤ ψ.size * (M + 1) := size_subst_le_succ hA ψ
  have hall : ∀ σ : Fin As.length → Bool,
      DerivesIn Γ (imps ((List.finRange As.length).map fun i => litForm As[i] (σ i))
        (Proposition.subst A ψ)) ((ψ.size * evalMult k ψ.size) * (M + 1)) := by
    intro σ
    let σ' : Fin k → Bool := fun i => σ ⟨i.val, hAs_len.symm ▸ i.isLt⟩
    have hev := dEval (Γ := Γ) A hA σ' ψ
    rw [hψ σ'] at hev
    simp only [litForm, ↓reduceIte] at hev
    have hlist : (List.finRange As.length).map (fun i => litForm As[i] (σ i)) =
        (List.finRange k).map (fun i => litForm (A i) (σ' i)) := by
      refine List.ext_getElem (by simp [hAs_len]) fun r hr₁ hr₂ => ?_
      simp [As, σ', litForm]
    rw [hlist]
    exact hev
  have hres := dDischargeAll hG As (ψ.size * evalMult k ψ.size) hAs_sz hall
  rw [hAs_len] at hres
  exact hres

/-- Apply a propositional tautology `imps prems concl` to premises already present in a Frege proof
`L`, extending `L` by total symbol size at most
`(tautBound k (imps prems concl).size + (imps prems concl).size * prems.length) * (M + 1)`. -/
theorem GrowsSize.addTaut {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {k : ℕ} (prems : List (Formula (Fin k))) (concl : Formula (Fin k))
    (htaut : ∀ σ : Fin k → Bool, (imps prems concl).eval σ = true)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M)
    (hprems : ∀ p ∈ prems, Proposition.subst A p ∈ L) :
    ∃ L', GrowsSize Γ L L'
      ((tautBound k (imps prems concl).size + (imps prems concl).size * prems.length) * (M + 1)) ∧
      Proposition.subst A concl ∈ L' := by
  have hsubst_imps : ∀ (ps : List (Formula (Fin k))) (c : Formula (Fin k)),
      Proposition.subst A (imps ps c) =
        imps (ps.map (Proposition.subst A)) (Proposition.subst A c) := by
    intro ps c
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [imps_cons, ih]
  obtain ⟨L₁, g₁, h₁⟩ :=
    GrowsSize.of_derivesIn hL (derivesIn_tautSubst (imps prems concl) htaut A hA)
  rw [hsubst_imps] at h₁
  have hdet : ∀ (ps : List (Formula (Fin k))) (L₀ : List (Formula V)) (hL₀ : Frege.IsProof Γ L₀),
      imps (ps.map (Proposition.subst A)) (Proposition.subst A concl) ∈ L₀ →
      (∀ p ∈ ps, Proposition.subst A p ∈ L₀) →
      (imps ps concl).size ≤ (imps prems concl).size →
      ∃ L₂, GrowsSize Γ L₀ L₂ ((imps prems concl).size * ps.length * (M + 1)) ∧
        Proposition.subst A concl ∈ L₂ := by
    intro ps
    induction ps with
    | nil =>
      intro L₀ hL₀ hmem _ _
      exact ⟨L₀, (GrowsSize.refl hL₀).mono (Nat.zero_le _), hmem⟩
    | cons p ps ih =>
      intro L₀ hL₀ hmem hp hsz
      simp only [List.map_cons, imps_cons] at hmem
      have gstep := GrowsSize.mp hL₀ hmem (hp p List.mem_cons_self)
      have hsz_tail : (imps ps concl).size ≤ (imps prems concl).size := by
        simp only [imps_cons, Proposition.size] at hsz; omega
      obtain ⟨L₂, g₂, h₂⟩ := ih _ gstep.proof List.mem_cons_self
        (fun q hq => List.mem_cons_of_mem _ (hp q (List.mem_cons_of_mem _ hq))) hsz_tail
      have hsz_head : (imps (ps.map (Proposition.subst A)) (Proposition.subst A concl)).size ≤
          (imps prems concl).size * (M + 1) := by
        rw [← hsubst_imps]
        exact (size_subst_le_succ hA (imps ps concl)).trans
          (Nat.mul_le_mul_right _ hsz_tail)
      refine ⟨L₂, (gstep.trans g₂).mono ?_, h₂⟩
      simp only [List.length_cons]
      nlinarith
  obtain ⟨L₂, g₂, h₂⟩ := hdet prems L₁ g₁.proof h₁
    (fun p hp => g₁.subset _ (hprems p hp)) le_rfl
  refine ⟨L₂, (g₁.trans g₂).mono ?_, h₂⟩
  nlinarith

/-- Fast kernel-decidable universal quantifier over `Fin k → Bool` for compiling fixed-atom
tautology templates. -/
@[expose] def allBool : (k : ℕ) → ((Fin k → Bool) → Bool) → Bool
  | 0, f => f Fin.elim0
  | k + 1, f =>
    allBool k (fun σ => f (Fin.cons false σ)) && allBool k (fun σ => f (Fin.cons true σ))

theorem allBool_eq_true_iff : ∀ {k : ℕ} {f : (Fin k → Bool) → Bool},
    allBool k f = true ↔ ∀ σ, f σ = true
  | 0, f => ⟨fun h σ => by rw [Subsingleton.elim σ Fin.elim0]; exact h, fun h => h Fin.elim0⟩
  | k + 1, f => by
    simp only [allBool, Bool.and_eq_true, allBool_eq_true_iff]
    constructor
    · rintro ⟨hF, hT⟩ σ
      have heq : σ = Fin.cons (σ 0) (fun i => σ i.succ) := (Fin.cons_self_tail σ).symm
      rw [heq]
      cases σ 0
      · exact hF _
      · exact hT _
    · intro h
      exact ⟨fun σ => h _, fun σ => h _⟩

end SizedFrege

/-! ### Binary carry-save arithmetic and Frege laws -/

namespace CarrySave

variable {V : Type*}

/-- A `b`-bit binary number represented by `b` propositional formulas (bit `0` = LSB). -/
abbrev BinVec (V : Type*) (b : ℕ) := Fin b → Formula V

/-- A carry-save pair of two `b`-bit binary vectors whose sum represents a number. -/
abbrev BinPair (V : Type*) (b : ℕ) := BinVec V b × BinVec V b

/-- Two-input XOR `(A ∨ B) ∧ ¬(A ∧ B)` (each input occurs twice). -/
@[expose] def xor2 (A B : Formula V) : Formula V :=
  .and (.or A B) (Proposition.neg (.and A B))

/-- Three-input XOR `xor2 (xor2 A B) C`. -/
@[expose] def xor3 (A B C : Formula V) : Formula V :=
  xor2 (xor2 A B) C

/-- Three-input majority `(A ∧ B) ∨ (C ∧ (A ∨ B))`, in which `C` occurs **only once** so ripple
carry chains stay linear in bit width `b`. -/
@[expose] def maj3 (A B C : Formula V) : Formula V :=
  .or (.and A B) (.and C (.or A B))

@[simp] theorem eval_xor2 (σ : V → Bool) (A B : Formula V) :
    (xor2 A B).eval σ = xor (A.eval σ) (B.eval σ) := by
  simp only [xor2, Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_imp_bool,
    Proposition.eval_bot_bool]
  cases A.eval σ <;> cases B.eval σ <;> rfl

@[simp] theorem eval_xor3 (σ : V → Bool) (A B C : Formula V) :
    (xor3 A B C).eval σ = xor (xor (A.eval σ) (B.eval σ)) (C.eval σ) := by
  simp [xor3]

@[simp] theorem eval_maj3 (σ : V → Bool) (A B C : Formula V) :
    (maj3 A B C).eval σ =
      ((A.eval σ && B.eval σ) || (C.eval σ && (A.eval σ || B.eval σ))) := by
  simp [maj3]

@[simp] theorem subst_xor2 {U : Type*} (f : U → Formula V) (A B : Formula U) :
    Proposition.subst f (xor2 A B) = xor2 (Proposition.subst f A) (Proposition.subst f B) := rfl

@[simp] theorem subst_xor3 {U : Type*} (f : U → Formula V) (A B C : Formula U) :
    Proposition.subst f (xor3 A B C) =
      xor3 (Proposition.subst f A) (Proposition.subst f B) (Proposition.subst f C) := rfl

@[simp] theorem subst_maj3 {U : Type*} (f : U → Formula V) (A B C : Formula U) :
    Proposition.subst f (maj3 A B C) =
      maj3 (Proposition.subst f A) (Proposition.subst f B) (Proposition.subst f C) := rfl

theorem size_xor2 (A B : Formula V) : (xor2 A B).size = 2 * A.size + 2 * B.size + 5 := by
  simp only [xor2, Proposition.neg, Proposition.size]; omega

theorem size_xor3 (A B C : Formula V) :
    (xor3 A B C).size = 4 * A.size + 4 * B.size + 2 * C.size + 15 := by
  simp only [xor3, size_xor2]; omega

theorem size_maj3 (A B C : Formula V) :
    (maj3 A B C).size = 2 * A.size + 2 * B.size + C.size + 4 := by
  simp only [maj3, Proposition.size]; omega

/-- Constant `0` as a `b`-bit binary vector. -/
@[expose] def zeroBin (b : ℕ) : BinVec V b := fun _ => ⊥

/-- Constant natural number `k` as a `b`-bit binary vector (`⊤` / `⊥` per bit). -/
@[expose] def constBin (b k : ℕ) : BinVec V b := fun r => if k.testBit r.val then ⊤ else ⊥

/-- Single formula `A` embedded as a `b`-bit binary vector (in bit `0`). -/
@[expose] def bitToBin (b : ℕ) (A : Formula V) : BinVec V b := fun r => if r.val = 0 then A else ⊥

theorem size_zeroBin (b : ℕ) (r : Fin b) : (zeroBin (V := V) b r).size = 1 := rfl

theorem size_constBin_le (b k : ℕ) (r : Fin b) : (constBin (V := V) b k r).size ≤ 3 := by
  dsimp only [constBin]
  split_ifs <;> simp [Proposition.size]

theorem size_bitToBin_le (b : ℕ) (A : Formula V) (r : Fin b) :
    (bitToBin b A r).size ≤ A.size + 1 := by
  dsimp only [bitToBin]
  split_ifs <;> simp [Proposition.size]

/-- Sum vector of a 3-to-2 carry-save adder. -/
@[expose] def csaS {b : ℕ} (X Y Z : BinVec V b) : BinVec V b :=
  fun r => xor3 (X r) (Y r) (Z r)

/-- Carry vector (shifted left by 1 bit) of a 3-to-2 carry-save adder. -/
@[expose] def csaC {b : ℕ} (X Y Z : BinVec V b) : BinVec V b :=
  fun r =>
    if h : 0 < r.val then
      maj3 (X ⟨r.val - 1, by omega⟩) (Y ⟨r.val - 1, by omega⟩) (Z ⟨r.val - 1, by omega⟩)
    else ⊥

/-- 4-to-2 carry-save reduction combining two `BinPair`s into one `BinPair`. -/
@[expose] def csaPair {b : ℕ} (P Q : BinPair V b) : BinPair V b :=
  let S₁ := csaS P.1 P.2 Q.1
  let C₁ := csaC P.1 P.2 Q.1
  (csaS S₁ C₁ Q.2, csaC S₁ C₁ Q.2)

/-- Maximum bit size of a `BinVec`. -/
@[expose] def VecSizeLe {b : ℕ} (X : BinVec V b) (M : ℕ) : Prop :=
  ∀ r : Fin b, (X r).size ≤ M

/-- Maximum bit size of both components of a `BinPair`. -/
@[expose] def PairSizeLe {b : ℕ} (P : BinPair V b) (M : ℕ) : Prop :=
  VecSizeLe P.1 M ∧ VecSizeLe P.2 M

theorem vecSizeLe_mono {b : ℕ} {X : BinVec V b} {M₁ M₂ : ℕ} (h : VecSizeLe X M₁) (hM : M₁ ≤ M₂) :
    VecSizeLe X M₂ := fun r => (h r).trans hM

theorem pairSizeLe_mono {b : ℕ} {P : BinPair V b} {M₁ M₂ : ℕ} (h : PairSizeLe P M₁)
    (hM : M₁ ≤ M₂) : PairSizeLe P M₂ :=
  ⟨vecSizeLe_mono h.1 hM, vecSizeLe_mono h.2 hM⟩

theorem vecSizeLe_csaS {b : ℕ} {X Y Z : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) : VecSizeLe (csaS X Y Z) (10 * M + 15) := by
  intro r
  rw [csaS, size_xor3]
  have := hX r
  have := hY r
  have := hZ r
  omega

theorem vecSizeLe_csaC {b : ℕ} {X Y Z : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) : VecSizeLe (csaC X Y Z) (5 * M + 4) := by
  intro r
  dsimp only [csaC]
  split_ifs with h
  · rw [size_maj3]
    have := hX ⟨r.val - 1, by omega⟩
    have := hY ⟨r.val - 1, by omega⟩
    have := hZ ⟨r.val - 1, by omega⟩
    omega
  · simp [Proposition.size]

theorem pairSizeLe_csaPair {b : ℕ} {P Q : BinPair V b} {M : ℕ} (hM : 1 ≤ M) (hP : PairSizeLe P M)
    (hQ : PairSizeLe Q M) : PairSizeLe (csaPair P Q) (256 * M) := by
  have hS₁ := vecSizeLe_csaS hP.1 hP.2 hQ.1
  have hC₁ := vecSizeLe_csaC hP.1 hP.2 hQ.1
  refine ⟨fun r => ?_, fun r => ?_⟩
  · dsimp only [csaPair]
    have := hS₁ r
    have := hC₁ r
    have := hQ.2 r
    rw [csaS, size_xor3]
    omega
  · dsimp only [csaPair]
    by_cases h : 0 < r.val
    · change (if h : 0 < r.val then maj3 (csaS P.1 P.2 Q.1 ⟨r.val - 1, by omega⟩)
        (csaC P.1 P.2 Q.1 ⟨r.val - 1, by omega⟩) (Q.2 ⟨r.val - 1, by omega⟩) else ⊥).size ≤ 256 * M
      simp only [h, ↓reduceDIte, size_maj3]
      have h1 := hS₁ ⟨r.val - 1, by omega⟩
      have h2 := hC₁ ⟨r.val - 1, by omega⟩
      have h3 := hQ.2 ⟨r.val - 1, by omega⟩
      omega
    · change (if h : 0 < r.val then maj3 (csaS P.1 P.2 Q.1 ⟨r.val - 1, by omega⟩)
        (csaC P.1 P.2 Q.1 ⟨r.val - 1, by omega⟩) (Q.2 ⟨r.val - 1, by omega⟩) else ⊥).size ≤ 256 * M
      simp only [h, ↓reduceDIte]
      change 1 ≤ 256 * M
      omega

/-- Balanced binary carry-save tree combining a list of `BinPair`s in depth `⌈log₂ m⌉`. -/
@[expose] def csaTreePairs (b : ℕ) : List (BinPair V b) → BinPair V b
  | [] => (zeroBin b, zeroBin b)
  | [P] => P
  | P :: Q :: Ps =>
    let all := P :: Q :: Ps
    let h := all.length / 2
    csaPair (csaTreePairs b (all.take h)) (csaTreePairs b (all.drop h))
termination_by xs => xs.length
decreasing_by
  · simp only [List.length_take, List.length_cons]
    omega
  · simp only [List.length_drop, List.length_cons]
    omega

/-- Balanced binary carry-save tree counting a list of Boolean formulas as a `BinPair`. -/
@[expose] def csaTree (b : ℕ) (As : List (Formula V)) : BinPair V b :=
  csaTreePairs b (As.map fun a => (bitToBin b a, zeroBin b))

private theorem clog_two_add_one_le {a n : ℕ} (hn : 1 < n) (ha : a ≤ (n + 1) / 2) :
    Nat.clog 2 a + 1 ≤ Nat.clog 2 n := by
  rw [Nat.clog_of_one_lt (by omega : 1 < 2) hn]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 ha) 1

theorem pairSizeLe_csaTreePairs {b : ℕ} {M : ℕ} (hM : 1 ≤ M) :
    ∀ (Ps : List (BinPair V b)), (∀ P ∈ Ps, PairSizeLe P M) →
      PairSizeLe (csaTreePairs b Ps) (256 ^ (Nat.clog 2 Ps.length) * M)
  | [], _ => by
    simp only [csaTreePairs, List.length_nil, Nat.clog_zero_right, pow_zero, one_mul]
    exact ⟨fun r => by rw [size_zeroBin]; omega, fun r => by rw [size_zeroBin]; omega⟩
  | [P], hPs => by
    simpa [csaTreePairs] using hPs P List.mem_cons_self
  | P :: Q :: Ps, hPs => by
    let all := P :: Q :: Ps
    let h := all.length / 2
    have hlt₁ : (all.take h).length < all.length := by
      simp only [List.length_take, all, List.length_cons, h]; omega
    have hlt₂ : (all.drop h).length < all.length := by
      simp only [List.length_drop, all, List.length_cons, h]; omega
    have h1 : 1 < all.length := by simp [all]
    have hclog₁ := clog_two_add_one_le (a := (all.take h).length) h1
      (by simp only [List.length_take, all, List.length_cons, h]; omega)
    have hclog₂ := clog_two_add_one_le (a := (all.drop h).length) h1
      (by simp only [List.length_drop, all, List.length_cons, h]; omega)
    have ih₁ := pairSizeLe_csaTreePairs hM (all.take h) fun X hX =>
      hPs X (List.mem_of_mem_take hX)
    have ih₂ := pairSizeLe_csaTreePairs hM (all.drop h) fun X hX =>
      hPs X (List.mem_of_mem_drop hX)
    set d := Nat.clog 2 all.length - 1
    have hd : d + 1 = Nat.clog 2 all.length := by omega
    have ih₁' := pairSizeLe_mono ih₁ (Nat.mul_le_mul_right M
      (Nat.pow_le_pow_right (by omega) (by omega : Nat.clog 2 (all.take h).length ≤ d)))
    have ih₂' := pairSizeLe_mono ih₂ (Nat.mul_le_mul_right M
      (Nat.pow_le_pow_right (by omega) (by omega : Nat.clog 2 (all.drop h).length ≤ d)))
    have h1M : 1 ≤ 256 ^ d * M := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hcomb := pairSizeLe_csaPair h1M ih₁' ih₂'
    have hpow : 256 * (256 ^ d * M) = 256 ^ Nat.clog 2 all.length * M := by
      rw [← mul_assoc, ← pow_succ', hd]
    rw [hpow] at hcomb
    simpa [csaTreePairs, all, h] using hcomb
termination_by Ps => Ps.length
decreasing_by
  · exact hlt₁
  · exact hlt₂

/-- Polynomial bit-size bound for `csaTreePairs`: `256 ^ (Nat.clog 2 m) ≤ 256 * (m + 1)^8`. -/
theorem twoFiveSix_pow_clog_le (m : ℕ) : 256 ^ Nat.clog 2 m ≤ 256 * (m + 1) ^ 8 := by
  have h1 : 2 ^ Nat.clog 2 m ≤ 2 * (m + 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hle : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
        (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 (Nat.lt_pow_succ_log_self (by omega) m).le
      have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
      calc 2 ^ Nat.clog 2 m ≤ 2 ^ (Nat.log 2 m + 1) := Nat.pow_le_pow_right (by omega) hle
        _ = 2 * 2 ^ Nat.log 2 m := by rw [pow_succ, mul_comm]
        _ ≤ 2 * (m + 1) := by omega
  calc 256 ^ Nat.clog 2 m = (2 ^ Nat.clog 2 m) ^ 8 := by
        rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 * (m + 1)) ^ 8 := Nat.pow_le_pow_left h1 8
    _ = 256 * (m + 1) ^ 8 := by ring

/-! ### Ripple-carry addition and borrow-chain comparison -/

/-- Carry bit entering position `r` of `addBin b X Y` (`0` at `r = 0`). -/
@[expose] def addCarry {b : ℕ} (X Y : BinVec V b) : ℕ → Formula V
  | 0 => ⊥
  | r + 1 =>
    if h : r < b then maj3 (X ⟨r, h⟩) (Y ⟨r, h⟩) (addCarry X Y r) else ⊥

/-- Ripple-carry `b`-bit binary sum `X + Y` (modulo `2^b`). -/
@[expose] def addBin {b : ℕ} (X Y : BinVec V b) : BinVec V b :=
  fun r => xor3 (X r) (Y r) (addCarry X Y r.val)

/-- Carry-out bit of `addBin b X Y`. -/
@[expose] def addCarryOut {b : ℕ} (X Y : BinVec V b) : Formula V :=
  addCarry X Y b

/-- Value of a carry-save pair `(U, V)`: its ripple-carry sum `addBin U V`. -/
@[expose] def pairVal {b : ℕ} (P : BinPair V b) : BinVec V b :=
  addBin P.1 P.2

/-- Borrow bit exiting position `r - 1` when comparing `X` against `Y`
(`1` iff `X[..r) > Y[..r)`). -/
@[expose] def borrow {b : ℕ} (X Y : BinVec V b) : ℕ → Formula V
  | 0 => ⊥
  | r + 1 =>
    if h : r < b then
      .or (.and (X ⟨r, h⟩) (Proposition.neg (Y ⟨r, h⟩)))
        (.and (borrow X Y r) (Formula.iff (X ⟨r, h⟩) (Y ⟨r, h⟩)))
    else ⊥

/-- `X ≤ Y` on `b`-bit binary vectors: no borrow out of the top bit (`¬borrow X Y b`). -/
@[expose] def leBin {b : ℕ} (X Y : BinVec V b) : Formula V :=
  Proposition.neg (borrow X Y b)

theorem size_addCarry_le {b : ℕ} {X Y : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) : ∀ r, (addCarry X Y r).size ≤ r * (4 * M + 4) + 1
  | 0 => by simp [addCarry, Proposition.size]
  | r + 1 => by
    dsimp only [addCarry]
    split_ifs with h
    · rw [size_maj3]
      have hx := hX ⟨r, h⟩
      have hy := hY ⟨r, h⟩
      have ih := size_addCarry_le hX hY r
      have hmul : (r + 1) * (4 * M + 4) = r * (4 * M + 4) + (4 * M + 4) := Nat.add_one_mul _ _
      omega
    · change 1 ≤ (r + 1) * (4 * M + 4) + 1
      omega

theorem vecSizeLe_addBin {b : ℕ} {X Y : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) : VecSizeLe (addBin X Y) ((b + 2) * (8 * M + 20)) := by
  intro r
  rw [addBin, size_xor3]
  have hx := hX r
  have hy := hY r
  have hc := size_addCarry_le hX hY r.val
  have hr : r.val ≤ b := r.isLt.le
  nlinarith

theorem size_borrow_le {b : ℕ} {X Y : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) : ∀ r, (borrow X Y r).size ≤ r * (6 * M + 12) + 1
  | 0 => by simp [borrow, Proposition.size]
  | r + 1 => by
    dsimp only [borrow]
    split_ifs with h
    · have hx := hX ⟨r, h⟩
      have hy := hY ⟨r, h⟩
      have ih := size_borrow_le hX hY r
      simp only [Formula.size_iff, Proposition.size]
      have hmul : (r + 1) * (6 * M + 12) = r * (6 * M + 12) + (6 * M + 12) := Nat.add_one_mul _ _
      omega
    · change 1 ≤ (r + 1) * (6 * M + 12) + 1
      omega

theorem size_leBin_le {b : ℕ} {X Y : BinVec V b} {M : ℕ} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) : (leBin X Y).size ≤ (b + 1) * (6 * M + 12) := by
  have hb := size_borrow_le hX hY b
  simp only [leBin, Proposition.size]
  nlinarith

/-! ### Bitwise equality predicate in a Frege proof -/

/-- Every bit biconditional `X r ↔ Y r` appears in the Frege proof `L`. -/
@[expose] def BinEqIn {b : ℕ} (L : List (Formula V)) (X Y : BinVec V b) : Prop :=
  ∀ r : Fin b, Formula.iff (X r) (Y r) ∈ L

theorem BinEqIn.mono {b : ℕ} {L L' : List (Formula V)} {X Y : BinVec V b}
    (h : BinEqIn L X Y) (hsub : ∀ φ ∈ L, φ ∈ L') : BinEqIn L' X Y :=
  fun r => hsub _ (h r)

/-- Uniform constant upper bound on `tautBound k t + t * p` for all bit-level templates used below
(`k ≤ 7`, `t ≤ 400`, `p ≤ 4`). -/
@[expose] def bitStepConst : ℕ := 10 ^ 15

/-- Helper applying `GrowsSize.addTaut` with uniform per-step constant `C * (M + 1)`. -/
theorem grows_step_of_bound (C : ℕ) {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {k : ℕ} (prems : List (Formula (Fin k))) (concl : Formula (Fin k))
    (htaut : allBool k (fun σ => (imps prems concl).eval σ) = true)
    (hbound : tautBound k (imps prems concl).size + (imps prems concl).size * prems.length ≤ C)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M)
    (hprems : ∀ p ∈ prems, Proposition.subst A p ∈ L) :
    ∃ L', GrowsSize Γ L L' (C * (M + 1)) ∧ Proposition.subst A concl ∈ L' := by
  obtain ⟨L', g, hmem⟩ :=
    GrowsSize.addTaut hL prems concl (allBool_eq_true_iff.1 htaut) A hA hprems
  exact ⟨L', g.mono (Nat.mul_le_mul_right _ hbound), hmem⟩

private theorem grows_step {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {k : ℕ} (prems : List (Formula (Fin k))) (concl : Formula (Fin k))
    (htaut : allBool k (fun σ => (imps prems concl).eval σ) = true)
    (hbound : tautBound k (imps prems concl).size + (imps prems concl).size * prems.length ≤
      bitStepConst)
    (A : Fin k → Formula V) {M : ℕ} (hA : ∀ i, (A i).size ≤ M)
    (hprems : ∀ p ∈ prems, Proposition.subst A p ∈ L) :
    ∃ L', GrowsSize Γ L L' (bitStepConst * (M + 1)) ∧ Proposition.subst A concl ∈ L' :=
  grows_step_of_bound bitStepConst hL prems concl htaut hbound A hA hprems

private theorem grows_step0 {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    (concl : Formula (Fin 0))
    (htaut : allBool 0 (fun σ => (imps [] concl).eval σ) = true)
    (hbound : tautBound 0 (imps [] concl).size + (imps [] concl).size * 0 ≤ bitStepConst)
    (W : ℕ) :
    ∃ L', GrowsSize Γ L L' (bitStepConst * (W + 1)) ∧ Proposition.subst Fin.elim0 concl ∈ L' :=
  grows_step hL [] concl htaut hbound Fin.elim0 (M := W) (fun i => i.elim0) (by simp)

private theorem grows_iff_bot_self {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L) (W : ℕ) :
    ∃ L', GrowsSize Γ L L' (bitStepConst * (W + 1)) ∧ Formula.iff (⊥ : Formula V) ⊥ ∈ L' :=
  grows_step0 hL (Formula.iff ⊥ ⊥) (by decide) (by decide) W

private theorem grows_neg_bot {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L) (W : ℕ) :
    ∃ L', GrowsSize Γ L L' (bitStepConst * (W + 1)) ∧ Proposition.neg (⊥ : Formula V) ∈ L' :=
  grows_step0 hL (Proposition.neg ⊥) (by decide) (by decide) W

private theorem grows_step2 {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {k M : ℕ} (prems : List (Formula (Fin k))) (concl₁ concl₂ : Formula (Fin k))
    (ht₁ : allBool k (fun σ => (imps prems concl₁).eval σ) = true)
    (hb₁ : tautBound k (imps prems concl₁).size + (imps prems concl₁).size * prems.length ≤
      bitStepConst)
    (ht₂ : allBool k (fun σ => (imps prems concl₂).eval σ) = true)
    (hb₂ : tautBound k (imps prems concl₂).size + (imps prems concl₂).size * prems.length ≤
      bitStepConst)
    (A : Fin k → Formula V) (hA : ∀ i, (A i).size ≤ M)
    (hprems : ∀ p ∈ prems, Proposition.subst A p ∈ L) :
    ∃ L', GrowsSize Γ L L' (2 * (bitStepConst * (M + 1))) ∧
      Proposition.subst A concl₁ ∈ L' ∧ Proposition.subst A concl₂ ∈ L' := by
  obtain ⟨L₁, g₁, h₁⟩ := grows_step hL prems concl₁ ht₁ hb₁ A hA hprems
  obtain ⟨L₂, g₂, h₂⟩ := grows_step g₁.proof prems concl₂ ht₂ hb₂ A hA
    fun p hp => g₁.subset _ (hprems p hp)
  exact ⟨L₂, (g₁.trans g₂).mono (by rw [two_mul]), g₂.subset _ h₁, h₂⟩

private theorem vecCons_le {n W : ℕ} {f : Formula V} {v : Fin n → Formula V}
    (hf : f.size ≤ W) (hv : ∀ i, (v i).size ≤ W) : ∀ i, (Matrix.vecCons f v i).size ≤ W :=
  Fin.cases hf hv

private theorem grows_neg_of_iff {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {M : ℕ} {φ ψ : Formula V} (hφ : φ.size ≤ M) (hψ : ψ.size ≤ M)
    (hiff : Formula.iff φ ψ ∈ L) (hneg : Proposition.neg φ ∈ L) :
    ∃ L', GrowsSize Γ L L' (bitStepConst * (M + 1)) ∧ Proposition.neg ψ ∈ L' :=
  grows_step hL [Formula.iff (var (0 : Fin 2)) (var 1), Proposition.neg (var 0)]
    (Proposition.neg (var 1)) (by decide) (by decide) ![φ, ψ]
    (vecCons_le hφ (vecCons_le hψ fun i => i.elim0))
    (List.forall_mem_cons.2 ⟨hiff, List.forall_mem_cons.2 ⟨hneg, List.forall_mem_nil _⟩⟩)

private theorem mul_bitStep_le {a M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    a * (bitStepConst * (M₁ + 1)) ≤ a * (bitStepConst * (M₂ + 1)) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))

private theorem grows_trans_mul {Γ L L₁ L₂ : List (Formula V)} {a c M W : ℕ}
    (g₁ : GrowsSize Γ L L₁ (a * (bitStepConst * (W + 1))))
    (g₂ : GrowsSize Γ L₁ L₂ (c * (bitStepConst * (M + 1)))) (hMW : M ≤ W) :
    GrowsSize Γ L L₂ ((a + c) * (bitStepConst * (W + 1))) :=
  (g₁.trans (g₂.mono (mul_bitStep_le hMW))).mono (by rw [Nat.add_mul])

private theorem forall_lt_succ {b m : ℕ} {P : Fin b → Prop} (hm : m < b)
    (hprev : ∀ j : Fin b, j.val < m → P j) (hcur : P ⟨m, hm⟩) :
    ∀ j : Fin b, j.val < m + 1 → P j := fun j hj =>
  (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hprev j) fun h => (Fin.ext h : j = ⟨m, hm⟩) ▸ hcur

private theorem grows_iter {Γ L : List (Formula V)}
    {b S₀ S : ℕ} (Inv : ℕ → List (Formula V) → Prop)
    (h0 : ∃ L₀, GrowsSize Γ L L₀ S₀ ∧ Inv 0 L₀)
    (hstep : ∀ (r : Fin b) (L₀ : List (Formula V)),
      Frege.IsProof Γ L₀ → (∀ φ ∈ L, φ ∈ L₀) → Inv r.val L₀ →
      ∃ L₁, GrowsSize Γ L₀ L₁ S ∧ Inv (r.val + 1) L₁) :
    ∀ m, m ≤ b → ∃ L', GrowsSize Γ L L' (m * S + S₀) ∧ Inv m L'
  | 0, _ => by simpa using h0
  | m + 1, hm => by
    obtain ⟨L₁, g₁, hInv⟩ := grows_iter Inv h0 hstep m (by omega)
    obtain ⟨L₂, g₂, hInv'⟩ := hstep ⟨m, hm⟩ L₁ g₁.proof g₁.subset hInv
    exact ⟨L₂, (g₁.trans g₂).mono (by rw [Nat.succ_mul]; omega), hInv'⟩

private theorem grows_inv_chain {Γ L : List (Formula V)}
    {b S : ℕ} (I : ℕ → Formula V)
    (h0 : ∃ L₀, GrowsSize Γ L L₀ S ∧ I 0 ∈ L₀)
    (hstep : ∀ (r : Fin b) (L₀ : List (Formula V)),
      Frege.IsProof Γ L₀ → (∀ φ ∈ L, φ ∈ L₀) → I r.val ∈ L₀ →
      ∃ L₁, GrowsSize Γ L₀ L₁ S ∧ I (r.val + 1) ∈ L₁) :
    ∃ L', GrowsSize Γ L L' ((b + 1) * S) ∧ I b ∈ L' := by
  obtain ⟨L', g', h'⟩ := grows_iter (S₀ := S) (S := S) (fun m L' => I m ∈ L') h0 hstep b le_rfl
  exact ⟨L', g'.mono (by rw [Nat.add_one_mul]), h'⟩

private theorem grows_carry_bits {Γ L : List (Formula V)}
    {b S : ℕ} (I : ℕ → Formula V) (P : Fin b → Formula V)
    (h0 : ∃ L₀, GrowsSize Γ L L₀ S ∧ I 0 ∈ L₀)
    (hstep : ∀ (r : Fin b) (L₀ : List (Formula V)),
      Frege.IsProof Γ L₀ → (∀ φ ∈ L, φ ∈ L₀) → I r.val ∈ L₀ →
      ∃ L₁, GrowsSize Γ L₀ L₁ (2 * S) ∧ I (r.val + 1) ∈ L₁ ∧ P r ∈ L₁) :
    ∃ L', GrowsSize Γ L L' ((2 * b + 1) * S) ∧ (∀ r : Fin b, P r ∈ L') ∧ I b ∈ L' := by
  obtain ⟨L', g', hI, hP⟩ := grows_iter (S₀ := S) (S := 2 * S)
    (fun m L' => I m ∈ L' ∧ ∀ r : Fin b, r.val < m → P r ∈ L')
    (let ⟨L₀, g₀, h₀⟩ := h0; ⟨L₀, g₀, h₀, fun _ h => by omega⟩)
    (fun r L₀ hL₀ hsub ⟨hI, hP⟩ => by
      obtain ⟨L₁, g₁, hI', hPr⟩ := hstep r L₀ hL₀ hsub hI
      exact ⟨L₁, g₁, hI', forall_lt_succ r.isLt (fun j hj => g₁.subset _ (hP j hj)) hPr⟩)
    b le_rfl
  exact ⟨L', g'.mono (by ring_nf; omega), fun r => hP r r.isLt, hI⟩

/-- Helper to derive a family of `b` formulas indexed by `r : Fin b`, each costing at most `S`. -/
theorem grows_forall_fin {Γ : List (Formula V)} {b S : ℕ} (P : Fin b → Formula V) :
    ∀ {L : List (Formula V)}, Frege.IsProof Γ L →
      (∀ (r : Fin b) (L₀ : List (Formula V)), Frege.IsProof Γ L₀ → (∀ φ ∈ L, φ ∈ L₀) →
        ∃ L₁, GrowsSize Γ L₀ L₁ S ∧ P r ∈ L₁) →
      ∃ L', GrowsSize Γ L L' (b * S) ∧ ∀ r : Fin b, P r ∈ L' := by
  intro L hL hstep
  obtain ⟨L', g', h'⟩ := grows_iter (S₀ := 0) (S := S)
    (fun m L' => ∀ r : Fin b, r.val < m → P r ∈ L')
    ⟨L, GrowsSize.refl hL, fun _ h => by omega⟩
    (fun r L₀ hL₀ hsub hInv => by
      obtain ⟨L₁, g₁, hP⟩ := hstep r L₀ hL₀ hsub
      exact ⟨L₁, g₁, forall_lt_succ r.isLt (fun j hj => g₁.subset _ (hInv j hj)) hP⟩)
    b le_rfl
  exact ⟨L', by simpa using g', fun r => h' r r.isLt⟩

/-! ### Bitwise equality laws (`refl`, `symm`, `trans`) -/

theorem grows_binEq_refl {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X : BinVec V b) (hX : VecSizeLe X M) :
    ∃ L', GrowsSize Γ L L' (b * (bitStepConst * (M + 1))) ∧ BinEqIn L' X X := by
  refine grows_forall_fin (fun r => Formula.iff (X r) (X r)) hL fun r L₀ hL₀ _ => ?_
  have ht : allBool 1 (fun σ => (imps [] (Formula.iff (var (0 : Fin 1)) (var 0))).eval σ) = true :=
    by decide
  exact grows_step hL₀ [] (Formula.iff (var (0 : Fin 1)) (var 0)) ht (by decide)
    (fun _ => X r) (fun _ => hX r) (by simp)

theorem grows_binEq_symm {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X Y : BinVec V b} (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hXY : BinEqIn L X Y) :
    ∃ L', GrowsSize Γ L L' (b * (bitStepConst * (M + 1))) ∧ BinEqIn L' Y X := by
  refine grows_forall_fin (fun r => Formula.iff (Y r) (X r)) hL fun r L₀ hL₀ hsub => ?_
  have ht : allBool 2 (fun σ => (imps [Formula.iff (var (0 : Fin 2)) (var 1)]
      (Formula.iff (var 1) (var 0))).eval σ) = true := by decide
  let A : Fin 2 → Formula V := ![X r, Y r]
  have hA : ∀ i, (A i).size ≤ M := fun i => by fin_cases i <;> simp [A, hX r, hY r]
  exact grows_step hL₀ [Formula.iff (var (0 : Fin 2)) (var 1)] (Formula.iff (var 1) (var 0)) ht
    (by decide) A hA fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hsub _ (hXY r)

theorem grows_binEq_trans {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X Y Z : BinVec V b} (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M)
    (hXY : BinEqIn L X Y) (hYZ : BinEqIn L Y Z) :
    ∃ L', GrowsSize Γ L L' (b * (bitStepConst * (M + 1))) ∧ BinEqIn L' X Z := by
  refine grows_forall_fin (fun r => Formula.iff (X r) (Z r)) hL fun r L₀ hL₀ hsub => ?_
  have ht : allBool 3 (fun σ =>
      (imps [Formula.iff (var (0 : Fin 3)) (var 1), Formula.iff (var 1) (var 2)]
        (Formula.iff (var 0) (var 2))).eval σ) = true := by decide
  let A : Fin 3 → Formula V := ![X r, Y r, Z r]
  have hA : ∀ i, (A i).size ≤ M := fun i => by fin_cases i <;> simp [A, hX r, hY r, hZ r]
  exact grows_step hL₀ [Formula.iff (var (0 : Fin 3)) (var 1), Formula.iff (var 1) (var 2)]
    (Formula.iff (var 0) (var 2)) ht (by decide) A hA fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hsub _ (hXY r)
      · exact hsub _ (hYZ r)

/-! ### Addition laws (`congr`, `comm`, `zero`, `assoc`, `csa3`, `csaPair`) -/

/-- Uniform bit-level size bound `M_add b M := (b + 2) * (12 * M + 30)` covering `X r`, `Y r`,
`addCarry X Y r`, `addBin X Y r`, and `borrow X Y r` for all inputs of size `≤ M`. -/
@[expose] def workSize (b M : ℕ) : ℕ := (b + 2) * (12 * M + 30)

/-- Monotonicity of `workSize` above its input bound: `M ≤ workSize b M`. -/
theorem le_workSize {b M : ℕ} : M ≤ workSize b M := by
  unfold workSize; nlinarith

/-- Monotonicity of `workSize` in its input size bound. -/
theorem workSize_mono {b M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : workSize b M₁ ≤ workSize b M₂ := by
  unfold workSize; exact Nat.mul_le_mul_left _ (by omega)

theorem addCarry_le_workSize {b M : ℕ} {X Y : BinVec V b} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) {r : ℕ} (hr : r ≤ b) : (addCarry X Y r).size ≤ workSize b M := by
  have := size_addCarry_le hX hY r
  unfold workSize
  nlinarith

theorem borrow_le_workSize {b M : ℕ} {X Y : BinVec V b} (hX : VecSizeLe X M)
    (hY : VecSizeLe Y M) {r : ℕ} (hr : r ≤ b) : (borrow X Y r).size ≤ workSize b M := by
  have := size_borrow_le hX hY r
  unfold workSize
  nlinarith

theorem vecSizeLe_addBin_workSize {b M : ℕ} {X Y : BinVec V b}
    (hX : VecSizeLe X M) (hY : VecSizeLe Y M) : VecSizeLe (addBin X Y) (workSize b M) :=
  fun r => (vecSizeLe_addBin hX hY r).trans (by unfold workSize; nlinarith)

theorem vecSizeLe_pairVal_workSize {b M : ℕ} {P : BinPair V b} (hP : PairSizeLe P M) :
    VecSizeLe (pairVal P) (workSize b M) :=
  vecSizeLe_addBin_workSize hP.1 hP.2

private theorem vecSizeLe_csaS_workSize {b M : ℕ} {X Y Z : BinVec V b}
    (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) :
    VecSizeLe (csaS X Y Z) (workSize b M) :=
  fun r => (vecSizeLe_csaS hX hY hZ r).trans (by unfold workSize; nlinarith)

private theorem vecSizeLe_csaC_workSize {b M : ℕ} {X Y Z : BinVec V b}
    (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) :
    VecSizeLe (csaC X Y Z) (workSize b M) :=
  fun r => (vecSizeLe_csaC hX hY hZ r).trans (by unfold workSize; nlinarith)

private theorem vecSizeLe_zeroBin (b : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    VecSizeLe (zeroBin (V := V) b) M :=
  fun _ => by rw [size_zeroBin]; exact hM

private theorem vecSizeLe_congr6 {b M : ℕ} {X X' Y Y' : BinVec V b}
    {c c' : Formula V} (hX : VecSizeLe X M) (hX' : VecSizeLe X' M)
    (hY : VecSizeLe Y M) (hY' : VecSizeLe Y' M)
    (hc : c.size ≤ workSize b M) (hc' : c'.size ≤ workSize b M) (r : Fin b) :
    ∀ i : Fin 6, (![X r, Y r, c, X' r, Y' r, c'] i).size ≤ workSize b M :=
  vecCons_le ((hX r).trans le_workSize) <| vecCons_le ((hY r).trans le_workSize) <|
    vecCons_le hc <| vecCons_le ((hX' r).trans le_workSize) <|
      vecCons_le ((hY' r).trans le_workSize) <| vecCons_le hc' fun i => i.elim0

/-- Congruence of `addBin` and `addCarryOut` under `BinEqIn`. -/
theorem grows_addBin_congr {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X X' Y Y' : BinVec V b} (hX : VecSizeLe X M) (hX' : VecSizeLe X' M)
    (hY : VecSizeLe Y M) (hY' : VecSizeLe Y' M) (hXX' : BinEqIn L X X') (hYY' : BinEqIn L Y Y') :
    ∃ L', GrowsSize Γ L L' ((2 * b + 1) * (bitStepConst * (workSize b M + 1))) ∧
      BinEqIn L' (addBin X Y) (addBin X' Y') ∧
      Formula.iff (addCarryOut X Y) (addCarryOut X' Y') ∈ L' :=
  grows_carry_bits
    (fun m => Formula.iff (addCarry X Y m) (addCarry X' Y' m))
    (fun r => Formula.iff (addBin X Y r) (addBin X' Y' r))
    (grows_iff_bot_self hL (workSize b M))
    fun r L₀ hL₀ hsub hc => by
      let A : Fin 6 → Formula V :=
        ![X r, Y r, addCarry X Y r.val, X' r, Y' r, addCarry X' Y' r.val]
      obtain ⟨L₁, g₁, hc', hs'⟩ := grows_step2 hL₀
        [Formula.iff (var (0 : Fin 6)) (var 3), Formula.iff (var 1) (var 4),
          Formula.iff (var 2) (var 5)]
        (Formula.iff (maj3 (var 0) (var 1) (var 2)) (maj3 (var 3) (var 4) (var 5)))
        (Formula.iff (xor3 (var 0) (var 1) (var 2)) (xor3 (var 3) (var 4) (var 5)))
        (by decide) (by decide) (by decide) (by decide) A
        (vecSizeLe_congr6 hX hX' hY hY' (addCarry_le_workSize hX hY r.isLt.le)
          (addCarry_le_workSize hX' hY' r.isLt.le) r)
        (List.forall_mem_cons.2 ⟨hsub _ (hXX' r),
          List.forall_mem_cons.2 ⟨hsub _ (hYY' r),
            List.forall_mem_cons.2 ⟨hc, List.forall_mem_nil _⟩⟩⟩)
      exact ⟨L₁, g₁, by simpa [addCarry, r.isLt, A] using hc', hs'⟩

/-- Commutativity of `addBin` and `addCarryOut`. -/
theorem grows_addBin_comm {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X Y : BinVec V b) (hX : VecSizeLe X M) (hY : VecSizeLe Y M) :
    ∃ L', GrowsSize Γ L L' ((2 * b + 1) * (bitStepConst * (workSize b M + 1))) ∧
      BinEqIn L' (addBin X Y) (addBin Y X) ∧
      Formula.iff (addCarryOut X Y) (addCarryOut Y X) ∈ L' :=
  grows_carry_bits
    (fun m => Formula.iff (addCarry X Y m) (addCarry Y X m))
    (fun r => Formula.iff (addBin X Y r) (addBin Y X r))
    (grows_iff_bot_self hL (workSize b M))
    fun r L₀ hL₀ _ hc => by
      let A : Fin 4 → Formula V := ![X r, Y r, addCarry X Y r.val, addCarry Y X r.val]
      have hA : ∀ i, (A i).size ≤ workSize b M :=
        vecCons_le ((hX r).trans le_workSize) <| vecCons_le ((hY r).trans le_workSize) <|
          vecCons_le (addCarry_le_workSize hX hY r.isLt.le) <|
            vecCons_le (addCarry_le_workSize hY hX r.isLt.le) fun i => i.elim0
      obtain ⟨L₁, g₁, hc', hs'⟩ := grows_step2 hL₀
        [Formula.iff (var (2 : Fin 4)) (var 3)]
        (Formula.iff (maj3 (var 0) (var 1) (var 2)) (maj3 (var 1) (var 0) (var 3)))
        (Formula.iff (xor3 (var 0) (var 1) (var 2)) (xor3 (var 1) (var 0) (var 3)))
        (by decide) (by decide) (by decide) (by decide) A hA (by simp [A, hc])
      exact ⟨L₁, g₁, by simpa [addCarry, r.isLt, A] using hc', hs'⟩

/-- Adding `zeroBin` on the right preserves `X` and has zero carry-out. -/
theorem grows_addBin_zero_right {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X : BinVec V b) (hX : VecSizeLe X M) :
    ∃ L', GrowsSize Γ L L' ((2 * b + 1) * (bitStepConst * (workSize b (max M 1) + 1))) ∧
      BinEqIn L' (addBin X (zeroBin b)) X ∧
      Proposition.neg (addCarryOut X (zeroBin b)) ∈ L' := by
  have hX' : VecSizeLe X (max M 1) := vecSizeLe_mono hX (le_max_left _ _)
  have hZ : VecSizeLe (zeroBin (V := V) b) (max M 1) := vecSizeLe_zeroBin b (le_max_right _ _)
  exact grows_carry_bits
    (fun m => Proposition.neg (addCarry X (zeroBin b) m))
    (fun r => Formula.iff (addBin X (zeroBin b) r) (X r))
    (grows_neg_bot hL (workSize b (max M 1)))
    fun r L₀ hL₀ _ hc => by
      obtain ⟨L₁, g₁, hc', hs'⟩ := grows_step2 hL₀
        [Proposition.neg (var (1 : Fin 2))]
        (Proposition.neg (maj3 (var 0) ⊥ (var 1)))
        (Formula.iff (xor3 (var 0) ⊥ (var 1)) (var 0))
        (by decide) (by decide) (by decide) (by decide)
        ![X r, addCarry X (zeroBin b) r.val]
        (vecCons_le ((hX' r).trans le_workSize) <|
          vecCons_le (addCarry_le_workSize hX' hZ r.isLt.le) fun i => i.elim0)
        (by simp [hc])
      exact ⟨L₁, g₁, by simpa [addCarry, zeroBin, r.isLt] using hc', hs'⟩

/-- Ripple induction over a 7-atom 2-carry equality invariant
`(u₁ m ⊕ u₂ m ↔ v₁ m ⊕ v₂ m)` and `(u₁ m ∧ u₂ m ↔ v₁ m ∧ v₂ m)` starting from `⊥`. -/
private theorem grows_twoCarry_bits {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b W : ℕ} (u₁ u₂ v₁ v₂ : ℕ → Formula V) (P : Fin b → Formula V)
    (hu₁0 : u₁ 0 = ⊥) (hu₂0 : u₂ 0 = ⊥) (hv₁0 : v₁ 0 = ⊥) (hv₂0 : v₂ 0 = ⊥)
    (A : Fin b → Fin 7 → Formula V) (hA : ∀ r i, (A r i).size ≤ W)
    (hA3 : ∀ r, A r 3 = u₁ r.val) (hA4 : ∀ r, A r 4 = u₂ r.val)
    (hA5 : ∀ r, A r 5 = v₁ r.val) (hA6 : ∀ r, A r 6 = v₂ r.val)
    (c1' c2' d1' d2' sumL sumR : Formula (Fin 7))
    (hc1 : ∀ r, Proposition.subst (A r) c1' = u₁ (r.val + 1))
    (hc2 : ∀ r, Proposition.subst (A r) c2' = u₂ (r.val + 1))
    (hd1 : ∀ r, Proposition.subst (A r) d1' = v₁ (r.val + 1))
    (hd2 : ∀ r, Proposition.subst (A r) d2' = v₂ (r.val + 1))
    (hsum : ∀ r, Proposition.subst (A r) (Formula.iff sumL sumR) = P r) :
    let prems : List (Formula (Fin 7)) :=
      [Formula.iff (xor2 (var 3) (var 4)) (xor2 (var 5) (var 6)),
       Formula.iff (.and (var 3) (var 4)) (.and (var 5) (var 6))]
    let cP := Formula.iff (xor2 c1' c2') (xor2 d1' d2')
    let cA := Formula.iff (.and c1' c2') (.and d1' d2')
    let cS := Formula.iff sumL sumR
    allBool 7 (fun σ => (imps prems cP).eval σ) = true →
    tautBound 7 (imps prems cP).size + (imps prems cP).size * 2 ≤ bitStepConst →
    allBool 7 (fun σ => (imps prems cA).eval σ) = true →
    tautBound 7 (imps prems cA).size + (imps prems cA).size * 2 ≤ bitStepConst →
    allBool 7 (fun σ => (imps prems cS).eval σ) = true →
    tautBound 7 (imps prems cS).size + (imps prems cS).size * 2 ≤ bitStepConst →
    ∃ L', GrowsSize Γ L L' ((3 * b + 2) * (bitStepConst * (W + 1))) ∧ ∀ r : Fin b, P r ∈ L' := by
  intro prems cP cA cS htP hbP htA hbA htS hbS
  let S := bitStepConst * (W + 1)
  let Inv (m : ℕ) (L' : List (Formula V)) : Prop :=
    Formula.iff (xor2 (u₁ m) (u₂ m)) (xor2 (v₁ m) (v₂ m)) ∈ L' ∧
    Formula.iff (.and (u₁ m) (u₂ m)) (.and (v₁ m) (v₂ m)) ∈ L' ∧
    ∀ r : Fin b, r.val < m → P r ∈ L'
  have h0 : ∃ L₀, GrowsSize Γ L L₀ (2 * S) ∧ Inv 0 L₀ := by
    obtain ⟨L₁, g₁, hP₀⟩ := grows_step0 hL
      (Formula.iff (xor2 (⊥ : Formula (Fin 0)) ⊥) (xor2 ⊥ ⊥)) (by decide) (by decide) W
    obtain ⟨L₂, g₂, hA₀⟩ := grows_step0 g₁.proof
      (Formula.iff (.and (⊥ : Formula (Fin 0)) ⊥) (.and ⊥ ⊥)) (by decide) (by decide) W
    refine ⟨L₂, (g₁.trans g₂).mono (by dsimp only [S]; rw [two_mul]), ?_, ?_, fun _ h => by omega⟩
    · simpa [hu₁0, hu₂0, hv₁0, hv₂0] using g₂.subset _ hP₀
    · simpa [hu₁0, hu₂0, hv₁0, hv₂0] using hA₀
  obtain ⟨L', g', -, -, hS'⟩ := grows_iter (S₀ := 2 * S) (S := 3 * S) Inv h0
    (fun r L₀ hL₀ _ ⟨hP, hA₀, hS⟩ => by
      have hpr : ∀ p ∈ prems, Proposition.subst (A r) p ∈ L₀ :=
        List.forall_mem_cons.2 ⟨by simpa [hA3, hA4, hA5, hA6] using hP,
          List.forall_mem_cons.2 ⟨by simpa [hA3, hA4, hA5, hA6] using hA₀, List.forall_mem_nil _⟩⟩
      obtain ⟨L₁, g₁, hP', hA'⟩ := grows_step2 hL₀ prems cP cA htP hbP htA hbA (A r) (hA r) hpr
      obtain ⟨L₂, g₂, hSr⟩ := grows_step g₁.proof prems cS htS hbS (A r) (hA r)
        fun p hp => g₁.subset _ (hpr p hp)
      have hP'' : Formula.iff (xor2 (u₁ (r.val + 1)) (u₂ (r.val + 1)))
          (xor2 (v₁ (r.val + 1)) (v₂ (r.val + 1))) ∈ L₂ := by
        simpa [cP, hc1 r, hc2 r, hd1 r, hd2 r] using g₂.subset _ hP'
      have hA'' : Formula.iff (.and (u₁ (r.val + 1)) (u₂ (r.val + 1)))
          (.and (v₁ (r.val + 1)) (v₂ (r.val + 1))) ∈ L₂ := by
        simpa [cA, hc1 r, hc2 r, hd1 r, hd2 r] using g₂.subset _ hA'
      exact ⟨L₂, (g₁.trans g₂).mono (by dsimp only [S]; ring_nf; omega), hP'', hA'',
        forall_lt_succ r.isLt (fun j hj => g₂.subset _ (g₁.subset _ (hS j hj)))
          (by simpa [cS, hsum r] using hSr)⟩) b le_rfl
  exact ⟨L', g'.mono (by dsimp only [S]; ring_nf; omega), fun r => hS' r r.isLt⟩

/-- Associativity of `addBin` modulo `2^b` (no overflow hypotheses required), via the 7-atom
2-carry sum invariant `c₁ + c₂ = d₁ + d₂`. -/
theorem grows_addBin_assoc {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X Y Z : BinVec V b) (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) :
    ∃ L', GrowsSize Γ L L'
      ((3 * b + 2) * (bitStepConst * (workSize b (workSize b M) + 1))) ∧
      BinEqIn L' (addBin (addBin X Y) Z) (addBin X (addBin Y Z)) := by
  let XY := addBin X Y
  let YZ := addBin Y Z
  have hXY := vecSizeLe_addBin_workSize hX hY
  have hYZ := vecSizeLe_addBin_workSize hY hZ
  have hXw : VecSizeLe X (workSize b M) := vecSizeLe_mono hX le_workSize
  have hZw : VecSizeLe Z (workSize b M) := vecSizeLe_mono hZ le_workSize
  let sL : Formula (Fin 7) := xor3 (var 0) (var 1) (var 3)
  let sR : Formula (Fin 7) := xor3 (var 1) (var 2) (var 5)
  exact grows_twoCarry_bits hL (addCarry X Y) (addCarry XY Z) (addCarry Y Z) (addCarry X YZ)
    (fun r => Formula.iff (addBin XY Z r) (addBin X YZ r)) rfl rfl rfl rfl
    (fun r => ![X r, Y r, Z r, addCarry X Y r.val, addCarry XY Z r.val,
      addCarry Y Z r.val, addCarry X YZ r.val])
    (fun r =>
      vecCons_le ((hXw r).trans le_workSize) <|
        vecCons_le (((hY r).trans le_workSize).trans le_workSize) <|
          vecCons_le ((hZw r).trans le_workSize) <|
            vecCons_le ((addCarry_le_workSize hX hY r.isLt.le).trans le_workSize) <|
              vecCons_le (addCarry_le_workSize hXY hZw r.isLt.le) <|
                vecCons_le ((addCarry_le_workSize hY hZ r.isLt.le).trans le_workSize) <|
                  vecCons_le (addCarry_le_workSize hXw hYZ r.isLt.le) fun i => i.elim0)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (maj3 (var 0) (var 1) (var 3)) (maj3 sL (var 2) (var 4))
    (maj3 (var 1) (var 2) (var 5)) (maj3 (var 0) sR (var 6))
    (xor3 sL (var 2) (var 4)) (xor3 (var 0) sR (var 6))
    (fun r => by simp [addCarry, r.isLt])
    (fun r => by simp [addCarry, addBin, XY, sL, r.isLt])
    (fun r => by simp [addCarry, r.isLt])
    (fun r => by simp [addCarry, addBin, YZ, sR, r.isLt])
    (fun r => by simp [addBin, XY, YZ, sL, sR])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- 3-to-2 carry-save identity modulo `2^b`:
`addBin (csaS X Y Z) (csaC X Y Z) ≡ addBin (addBin X Y) Z`, via the 7-atom carry invariant
`C(r) + e(r) = c₁(r) + c₂(r)`. -/
theorem grows_csa3_eq {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X Y Z : BinVec V b) (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M) :
    ∃ L', GrowsSize Γ L L'
      ((3 * b + 2) * (bitStepConst * (workSize b (workSize b M) + 1))) ∧
      BinEqIn L' (addBin (csaS X Y Z) (csaC X Y Z)) (addBin (addBin X Y) Z) := by
  let S := csaS X Y Z
  let C := csaC X Y Z
  let XY := addBin X Y
  have hS := vecSizeLe_csaS_workSize hX hY hZ
  have hC := vecSizeLe_csaC_workSize hX hY hZ
  have hXY := vecSizeLe_addBin_workSize hX hY
  have hZw : VecSizeLe Z (workSize b M) := vecSizeLe_mono hZ le_workSize
  let cBit : ℕ → Formula V
    | 0 => ⊥
    | r + 1 => if h : r < b then maj3 (X ⟨r, h⟩) (Y ⟨r, h⟩) (Z ⟨r, h⟩) else ⊥
  have hcBit_eq : ∀ r : Fin b, C r = cBit r.val := fun ⟨k, hk⟩ => by
    cases k with
    | zero => simp [C, csaC, cBit]
    | succ k => simp [C, csaC, cBit, Nat.lt_of_succ_lt hk]
  have hcBit_sz : ∀ r : Fin b, (cBit r.val).size ≤ workSize b (workSize b M) := fun r => by
    rw [← hcBit_eq r]; exact (hC r).trans le_workSize
  let sCSA : Formula (Fin 7) := xor3 (var 0) (var 1) (var 2)
  let sXY : Formula (Fin 7) := xor3 (var 0) (var 1) (var 5)
  exact grows_twoCarry_bits hL cBit (addCarry S C) (addCarry X Y) (addCarry XY Z)
    (fun r => Formula.iff (addBin S C r) (addBin XY Z r)) rfl rfl rfl rfl
    (fun r => ![X r, Y r, Z r, cBit r.val, addCarry S C r.val,
      addCarry X Y r.val, addCarry XY Z r.val])
    (fun r =>
      vecCons_le (((hX r).trans le_workSize).trans le_workSize) <|
        vecCons_le (((hY r).trans le_workSize).trans le_workSize) <|
          vecCons_le ((hZw r).trans le_workSize) <| vecCons_le (hcBit_sz r) <|
            vecCons_le (addCarry_le_workSize hS hC r.isLt.le) <|
              vecCons_le ((addCarry_le_workSize hX hY r.isLt.le).trans le_workSize) <|
                vecCons_le (addCarry_le_workSize hXY hZw r.isLt.le) fun i => i.elim0)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (maj3 (var 0) (var 1) (var 2)) (maj3 sCSA (var 3) (var 4))
    (maj3 (var 0) (var 1) (var 5)) (maj3 sXY (var 2) (var 6))
    (xor3 sCSA (var 3) (var 4)) (xor3 sXY (var 2) (var 6))
    (fun r => by simp [cBit, r.isLt])
    (fun r => by simp [addCarry, S, C, csaS, hcBit_eq r, sCSA, r.isLt])
    (fun r => by simp [addCarry, r.isLt])
    (fun r => by simp [addCarry, addBin, XY, sXY, r.isLt])
    (fun r => by simp [addBin, S, C, XY, csaS, hcBit_eq r, sCSA, sXY])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- 4-to-2 carry-save homomorphism: `pairVal (csaPair P Q) ≡ addBin (pairVal P) (pairVal Q)`. -/
theorem grows_csaPair_eq {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (P Q : BinPair V b) (hP : PairSizeLe P M) (hQ : PairSizeLe Q M) :
    ∃ L', GrowsSize Γ L L'
      ((14 * b + 10) * (bitStepConst * (workSize b (workSize b (workSize b M)) + 1))) ∧
      BinEqIn L' (pairVal (csaPair P Q)) (addBin (pairVal P) (pairVal Q)) := by
  let S₁ := csaS P.1 P.2 Q.1
  let C₁ := csaC P.1 P.2 Q.1
  let M₁ := workSize b M
  let M₂ := workSize b M₁
  let M₃ := workSize b M₂
  have hS₁ : VecSizeLe S₁ M₁ := vecSizeLe_csaS_workSize hP.1 hP.2 hQ.1
  have hC₁ : VecSizeLe C₁ M₁ := vecSizeLe_csaC_workSize hP.1 hP.2 hQ.1
  have hQ₁ : VecSizeLe Q.1 M₁ := vecSizeLe_mono hQ.1 le_workSize
  have hQ₂ : VecSizeLe Q.2 M₁ := vecSizeLe_mono hQ.2 le_workSize
  have hQ₂' : VecSizeLe Q.2 M₂ := vecSizeLe_mono hQ₂ le_workSize
  have hSC₁ : VecSizeLe (addBin S₁ C₁) M₂ := vecSizeLe_addBin_workSize hS₁ hC₁
  have hPval : VecSizeLe (pairVal P) M₁ := vecSizeLe_pairVal_workSize hP
  have hQval : VecSizeLe (pairVal Q) M₁ := vecSizeLe_pairVal_workSize hQ
  have hPQ₁ : VecSizeLe (addBin (pairVal P) Q.1) M₂ := vecSizeLe_addBin_workSize hPval hQ₁
  have hV1 : VecSizeLe (pairVal (csaPair P Q)) M₃ :=
    vecSizeLe_addBin_workSize (vecSizeLe_csaS_workSize hS₁ hC₁ hQ₂)
      (vecSizeLe_csaC_workSize hS₁ hC₁ hQ₂)
  have hV2 : VecSizeLe (addBin (addBin S₁ C₁) Q.2) M₃ := vecSizeLe_addBin_workSize hSC₁ hQ₂'
  have hV3 : VecSizeLe (addBin (addBin (pairVal P) Q.1) Q.2) M₃ :=
    vecSizeLe_addBin_workSize hPQ₁ hQ₂'
  have hV4 : VecSizeLe (addBin (pairVal P) (pairVal Q)) M₃ :=
    vecSizeLe_addBin_workSize (vecSizeLe_mono hPval le_workSize) (vecSizeLe_mono hQval le_workSize)
  obtain ⟨L₁, g₁, h₁⟩ := grows_csa3_eq hL S₁ C₁ Q.2 hS₁ hC₁ hQ₂
  obtain ⟨L₂, g₂, h₂⟩ := grows_csa3_eq g₁.proof P.1 P.2 Q.1 hP.1 hP.2 hQ.1
  obtain ⟨L₃, g₃, hQ₂r⟩ := grows_binEq_refl g₂.proof Q.2 hQ₂
  obtain ⟨L₄, g₄, h₄, -⟩ := grows_addBin_congr g₃.proof hSC₁ hPQ₁ hQ₂' hQ₂'
    (h₂.mono g₃.subset) hQ₂r
  obtain ⟨L₅, g₅, h₅⟩ := grows_addBin_assoc g₄.proof (pairVal P) Q.1 Q.2 hPval hQ₁ hQ₂
  obtain ⟨L₆, g₆, h₆⟩ := grows_binEq_trans g₅.proof hV1 hV2 hV3
    (h₁.mono fun _ h => g₅.subset _ (g₄.subset _ (g₃.subset _ (g₂.subset _ h))))
    (h₄.mono g₅.subset)
  obtain ⟨L₇, g₇, h₇⟩ := grows_binEq_trans g₆.proof hV1 hV3 hV4 h₆ (h₅.mono g₆.subset)
  have h23 : M₂ ≤ M₃ := le_workSize
  have h13 : M₁ ≤ M₃ := le_workSize.trans h23
  have g := grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul
    (grows_trans_mul (grows_trans_mul g₁ g₂ h23) g₃ h13) g₄ le_rfl) g₅ le_rfl) g₆ le_rfl) g₇ le_rfl
  exact ⟨L₇, g.mono (Nat.mul_le_mul_right _ (by omega)), h₇⟩

/-- Four-way abelian rearrangement: `(A + B) + (C + D) ≡ (A + C) + (B + D)`. -/
theorem grows_addBin_four_swap {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (A B C D : BinVec V b)
    (hA : VecSizeLe A M) (hB : VecSizeLe B M) (hC : VecSizeLe C M) (hD : VecSizeLe D M) :
    ∃ L', GrowsSize Γ L L'
      ((26 * b + 11) * (bitStepConst * (workSize b (workSize b (workSize b M)) + 1))) ∧
      BinEqIn L' (addBin (addBin A B) (addBin C D)) (addBin (addBin A C) (addBin B D)) := by
  let W₁ := workSize b M
  let W₂ := workSize b W₁
  let W₃ := workSize b W₂
  have hA1 : VecSizeLe A W₁ := vecSizeLe_mono hA le_workSize
  have hB1 : VecSizeLe B W₁ := vecSizeLe_mono hB le_workSize
  have hC1 : VecSizeLe C W₁ := vecSizeLe_mono hC le_workSize
  have hD1 : VecSizeLe D W₁ := vecSizeLe_mono hD le_workSize
  have hD2 : VecSizeLe D W₂ := vecSizeLe_mono hD1 le_workSize
  have hAB : VecSizeLe (addBin A B) W₁ := vecSizeLe_addBin_workSize hA hB
  have hAC : VecSizeLe (addBin A C) W₁ := vecSizeLe_addBin_workSize hA hC
  have hBC : VecSizeLe (addBin B C) W₁ := vecSizeLe_addBin_workSize hB hC
  have hCB : VecSizeLe (addBin C B) W₁ := vecSizeLe_addBin_workSize hC hB
  have hCD : VecSizeLe (addBin C D) W₁ := vecSizeLe_addBin_workSize hC hD
  have hBD : VecSizeLe (addBin B D) W₁ := vecSizeLe_addBin_workSize hB hD
  have hAB_C : VecSizeLe (addBin (addBin A B) C) W₂ := vecSizeLe_addBin_workSize hAB hC1
  have hA_BC : VecSizeLe (addBin A (addBin B C)) W₂ := vecSizeLe_addBin_workSize hA1 hBC
  have hA_CB : VecSizeLe (addBin A (addBin C B)) W₂ := vecSizeLe_addBin_workSize hA1 hCB
  have hAC_B : VecSizeLe (addBin (addBin A C) B) W₂ := vecSizeLe_addBin_workSize hAC hB1
  have h1s : VecSizeLe (addBin (addBin A B) (addBin C D)) W₃ :=
    vecSizeLe_mono (vecSizeLe_addBin_workSize hAB hCD) le_workSize
  have h2s : VecSizeLe (addBin (addBin (addBin A B) C) D) W₃ := vecSizeLe_addBin_workSize hAB_C hD2
  have h5s : VecSizeLe (addBin (addBin (addBin A C) B) D) W₃ := vecSizeLe_addBin_workSize hAC_B hD2
  have h6s : VecSizeLe (addBin (addBin A C) (addBin B D)) W₃ :=
    vecSizeLe_mono (vecSizeLe_addBin_workSize hAC hBD) le_workSize
  obtain ⟨L₁, g₁, e₁⟩ := grows_addBin_assoc hL (addBin A B) C D hAB hC1 hD1
  obtain ⟨L₂, g₂, e₂⟩ := grows_binEq_symm g₁.proof h2s h1s e₁
  obtain ⟨L₃, g₃, e₃⟩ := grows_addBin_assoc g₂.proof A B C hA hB hC
  obtain ⟨L₄, g₄, eA⟩ := grows_binEq_refl g₃.proof A hA1
  obtain ⟨L₅, g₅, eBC, -⟩ := grows_addBin_comm g₄.proof B C hB hC
  obtain ⟨L₆, g₆, e₆, -⟩ := grows_addBin_congr g₅.proof hA1 hA1 hBC hCB (eA.mono g₅.subset) eBC
  obtain ⟨L₇, g₇, e₇'⟩ := grows_addBin_assoc g₆.proof A C B hA hC hB
  obtain ⟨L₈, g₈, e₈⟩ := grows_binEq_symm g₇.proof hAC_B hA_CB e₇'
  obtain ⟨L₉, g₉, e₉⟩ := grows_binEq_trans g₈.proof hAB_C hA_BC hA_CB
    (e₃.mono fun _ h => g₈.subset _ (g₇.subset _ (g₆.subset _ (g₅.subset _ (g₄.subset _ h)))))
    (e₆.mono fun _ h => g₈.subset _ (g₇.subset _ h))
  obtain ⟨L₁₀, g₁₀, e₁₀⟩ := grows_binEq_trans g₉.proof hAB_C hA_CB hAC_B e₉ (e₈.mono g₉.subset)
  obtain ⟨L₁₁, g₁₁, eD⟩ := grows_binEq_refl g₁₀.proof D hD2
  obtain ⟨L₁₂, g₁₂, e₁₂, -⟩ := grows_addBin_congr g₁₁.proof hAB_C hAC_B hD2 hD2
    (e₁₀.mono g₁₁.subset) eD
  obtain ⟨L₁₃, g₁₃, e₁₃⟩ := grows_addBin_assoc g₁₂.proof (addBin A C) B D hAC hB1 hD1
  obtain ⟨L₁₄, g₁₄, e₁₄⟩ := grows_binEq_trans g₁₃.proof h1s h2s h5s
    (e₂.mono fun _ h => g₁₃.subset _ (g₁₂.subset _ (g₁₁.subset _ (g₁₀.subset _ (g₉.subset _
      (g₈.subset _ (g₇.subset _ (g₆.subset _ (g₅.subset _ (g₄.subset _ (g₃.subset _ h)))))))))))
    (e₁₂.mono g₁₃.subset)
  obtain ⟨L₁₅, g₁₅, e₁₅⟩ := grows_binEq_trans g₁₄.proof h1s h5s h6s e₁₄ (e₁₃.mono g₁₄.subset)
  have h23 : W₂ ≤ W₃ := le_workSize
  have h13 : W₁ ≤ W₃ := le_workSize.trans h23
  have g := grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul
    (grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul
    (grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul g₁ g₂ le_rfl) g₃ h23)
    g₄ h13) g₅ h13) g₆ h23) g₇ h23) g₈ h23) g₉ h23) g₁₀ h23) g₁₁ h23) g₁₂ le_rfl) g₁₃ le_rfl)
    g₁₄ le_rfl) g₁₅ le_rfl
  exact ⟨L₁₅, g.mono (Nat.mul_le_mul_right _ (by omega)), e₁₅⟩

/-! ### Comparison laws (`congr`, `refl`, `zero_left`, `trans`, `add_left`, `add`) -/

/-- One-bit borrow-step template formula `(x ∧ ¬y) ∨ (bPrev ∧ (x ↔ y))`. -/
@[expose] def borrowStepF {U : Type*} (x y bPrev : Formula U) : Formula U :=
  .or (.and x (Proposition.neg y)) (.and bPrev (Formula.iff x y))

/-- Congruence of `leBin` under `BinEqIn`. -/
theorem grows_leBin_congr {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X X' Y Y' : BinVec V b} (hX : VecSizeLe X M) (hX' : VecSizeLe X' M)
    (hY : VecSizeLe Y M) (hY' : VecSizeLe Y' M) (hXX' : BinEqIn L X X') (hYY' : BinEqIn L Y Y')
    (hle : leBin X Y ∈ L) :
    ∃ L', GrowsSize Γ L L' ((b + 2) * (bitStepConst * (workSize b M + 1))) ∧ leBin X' Y' ∈ L' := by
  obtain ⟨L₁, g₁, hb⟩ := grows_inv_chain
    (fun m => Formula.iff (borrow X Y m) (borrow X' Y' m))
    (grows_iff_bot_self hL (workSize b M))
    fun r L₀ hL₀ hsub hb₁ => by
      let A : Fin 6 → Formula V :=
        ![X r, Y r, borrow X Y r.val, X' r, Y' r, borrow X' Y' r.val]
      obtain ⟨L₂, g₂, hb₂⟩ := grows_step hL₀
        [Formula.iff (var (0 : Fin 6)) (var 3), Formula.iff (var 1) (var 4),
          Formula.iff (var 2) (var 5)]
        (Formula.iff (borrowStepF (var 0) (var 1) (var 2))
          (borrowStepF (var 3) (var 4) (var 5)))
        (by decide) (by decide) A
        (vecSizeLe_congr6 hX hX' hY hY' (borrow_le_workSize hX hY r.isLt.le)
          (borrow_le_workSize hX' hY' r.isLt.le) r)
        (List.forall_mem_cons.2 ⟨hsub _ (hXX' r),
          List.forall_mem_cons.2 ⟨hsub _ (hYY' r),
            List.forall_mem_cons.2 ⟨hb₁, List.forall_mem_nil _⟩⟩⟩)
      exact ⟨L₂, g₂, by simpa [borrow, r.isLt, A, borrowStepF] using hb₂⟩
  obtain ⟨L₂, g₂, h₂⟩ := grows_neg_of_iff g₁.proof (borrow_le_workSize hX hY le_rfl)
    (borrow_le_workSize hX' hY' le_rfl) hb (g₁.subset _ hle)
  exact ⟨L₂, (g₁.trans g₂).mono (by ring_nf; omega), h₂⟩

/-- Reflexivity of `leBin`: `X ≤ X`. -/
theorem grows_leBin_refl {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X : BinVec V b) (hX : VecSizeLe X M) :
    ∃ L', GrowsSize Γ L L' ((b + 1) * (bitStepConst * (workSize b M + 1))) ∧ leBin X X ∈ L' :=
  grows_inv_chain (fun m => Proposition.neg (borrow X X m))
    (grows_neg_bot hL (workSize b M))
    fun r L₀ hL₀ _ hb₁ => by
      obtain ⟨L₂, g₂, hb₂⟩ := grows_step hL₀ [Proposition.neg (var (1 : Fin 2))]
        (Proposition.neg (borrowStepF (var 0) (var 0) (var 1))) (by decide) (by decide)
        ![X r, borrow X X r.val]
        (vecCons_le ((hX r).trans le_workSize) <|
          vecCons_le (borrow_le_workSize hX hX r.isLt.le) fun i => i.elim0)
        (by simp [hb₁])
      exact ⟨L₂, g₂, by simpa [borrow, r.isLt, borrowStepF] using hb₂⟩

/-- `zeroBin ≤ X` for every `X`. -/
theorem grows_leBin_zero_left {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} (X : BinVec V b) (hX : VecSizeLe X M) :
    ∃ L', GrowsSize Γ L L' ((b + 1) * (bitStepConst * (workSize b (max M 1) + 1))) ∧
      leBin (zeroBin b) X ∈ L' := by
  have hX' : VecSizeLe X (max M 1) := vecSizeLe_mono hX (le_max_left _ _)
  have hZ : VecSizeLe (zeroBin (V := V) b) (max M 1) := vecSizeLe_zeroBin b (le_max_right _ _)
  exact grows_inv_chain (fun m => Proposition.neg (borrow (zeroBin b) X m))
    (grows_neg_bot hL (workSize b (max M 1)))
    fun r L₀ hL₀ _ hb₁ => by
      obtain ⟨L₂, g₂, hb₂⟩ := grows_step hL₀ [Proposition.neg (var (1 : Fin 2))]
        (Proposition.neg (borrowStepF ⊥ (var 0) (var 1))) (by decide) (by decide)
        ![X r, borrow (zeroBin b) X r.val]
        (vecCons_le ((hX' r).trans le_workSize) <|
          vecCons_le (borrow_le_workSize hZ hX' r.isLt.le) fun i => i.elim0)
        (by simp [hb₁])
      exact ⟨L₂, g₂, by simpa [borrow, zeroBin, r.isLt, borrowStepF] using hb₂⟩

/-- Transitivity of `leBin`: from `X ≤ Y` and `Y ≤ Z`, derive `X ≤ Z`, via the 6-atom borrow
invariant `b_{XY} + b_{YZ} - b_{XZ} ∈ {0, 1}` (equivalently `b_{XZ} → b_{XY} ∨ b_{YZ}`). -/
theorem grows_leBin_trans {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X Y Z : BinVec V b} (hX : VecSizeLe X M) (hY : VecSizeLe Y M) (hZ : VecSizeLe Z M)
    (hXY : leBin X Y ∈ L) (hYZ : leBin Y Z ∈ L) :
    ∃ L', GrowsSize Γ L L' ((b + 2) * (bitStepConst * (workSize b M + 1))) ∧ leBin X Z ∈ L' := by
  let invF {k : ℕ} (b1 b2 b3 : Formula (Fin k)) : Formula (Fin k) :=
    .and (imp b3 (.or b1 b2)) (imp (.and b1 b2) b3)
  obtain ⟨L₁, g₁, hinv⟩ := grows_inv_chain
    (fun m => .and (imp (borrow X Z m) (.or (borrow X Y m) (borrow Y Z m)))
      (imp (.and (borrow X Y m) (borrow Y Z m)) (borrow X Z m)))
    (grows_step0 hL (invF (⊥ : Formula (Fin 0)) ⊥ ⊥) (by decide) (by decide) (workSize b M))
    fun r L₀ hL₀ _ hinv => by
      let A : Fin 6 → Formula V :=
        ![X r, Y r, Z r, borrow X Y r.val, borrow Y Z r.val, borrow X Z r.val]
      have hA : ∀ i, (A i).size ≤ workSize b M :=
        vecCons_le ((hX r).trans le_workSize) <| vecCons_le ((hY r).trans le_workSize) <|
          vecCons_le ((hZ r).trans le_workSize) <|
            vecCons_le (borrow_le_workSize hX hY r.isLt.le) <|
              vecCons_le (borrow_le_workSize hY hZ r.isLt.le) <|
                vecCons_le (borrow_le_workSize hX hZ r.isLt.le) fun i => i.elim0
      obtain ⟨L₂, g₂, h₂⟩ := grows_step hL₀ [invF (var (3 : Fin 6)) (var 4) (var 5)]
        (invF (borrowStepF (var 0) (var 1) (var 3))
              (borrowStepF (var 1) (var 2) (var 4))
              (borrowStepF (var 0) (var 2) (var 5)))
        (by decide) (by decide) A hA (by simp [A, invF, hinv])
      exact ⟨L₂, g₂, by simpa [borrow, r.isLt, A, invF, borrowStepF] using h₂⟩
  obtain ⟨L₂, g₂, h₂⟩ := grows_step g₁.proof
    [invF (var (0 : Fin 3)) (var 1) (var 2), Proposition.neg (var 0), Proposition.neg (var 1)]
    (Proposition.neg (var 2)) (by decide) (by decide)
    ![borrow X Y b, borrow Y Z b, borrow X Z b]
    (vecCons_le (borrow_le_workSize hX hY le_rfl) <|
      vecCons_le (borrow_le_workSize hY hZ le_rfl) <|
        vecCons_le (borrow_le_workSize hX hZ le_rfl) fun i => i.elim0)
    (List.forall_mem_cons.2 ⟨hinv, List.forall_mem_cons.2 ⟨g₁.subset _ hXY,
      List.forall_mem_cons.2 ⟨g₁.subset _ hYZ, List.forall_mem_nil _⟩⟩⟩)
  exact ⟨L₂, (g₁.trans g₂).mono (by ring_nf; omega), h₂⟩

/-- Additive monotonicity of `leBin` in the left argument (with no overflow): from `X ≤ X'` and
`¬addCarryOut X' Y`, derive BOTH `addBin X Y ≤ addBin X' Y` AND `¬addCarryOut X Y`, via the
7-atom invariant `c'(r) - c(r) - bS(r) + bX(r) ∈ {0, 1}`. -/
theorem grows_leBin_add_left {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X X' Y : BinVec V b} (hX : VecSizeLe X M) (hX' : VecSizeLe X' M)
    (hY : VecSizeLe Y M) (hle : leBin X X' ∈ L) (hno : Proposition.neg (addCarryOut X' Y) ∈ L) :
    ∃ L', GrowsSize Γ L L'
      ((b + 3) * (bitStepConst * (workSize b (workSize b M) + 1))) ∧
      leBin (addBin X Y) (addBin X' Y) ∈ L' ∧
      Proposition.neg (addCarryOut X Y) ∈ L' := by
  have hS := vecSizeLe_addBin_workSize hX hY
  have hS' := vecSizeLe_addBin_workSize hX' hY
  let W := workSize b (workSize b M)
  let deltaOk {k : ℕ} (c c' bX bS : Formula (Fin k)) : Formula (Fin k) :=
    .and (.and (imp (.or c bS) (.or c' bX)) (imp (.and c bS) (.and c' bX)))
         (imp (.and c' bX) (.or c bS))
  have h0 : ∃ L₀, GrowsSize Γ L L₀ (bitStepConst * (W + 1)) ∧
      Proposition.subst ![addCarry X Y 0, addCarry X' Y 0, borrow X X' 0,
        borrow (addBin X Y) (addBin X' Y) 0]
        (deltaOk (var (0 : Fin 4)) (var 1) (var 2) (var 3)) ∈ L₀ := by
    obtain ⟨L₀, g₀, h₀⟩ := grows_step0 hL (deltaOk (⊥ : Formula (Fin 0)) ⊥ ⊥ ⊥)
      (by decide) (by decide) W
    exact ⟨L₀, g₀, by simpa [addCarry, borrow, deltaOk] using h₀⟩
  obtain ⟨L₁, g₁, hinv⟩ := grows_inv_chain
    (fun m => Proposition.subst ![addCarry X Y m, addCarry X' Y m, borrow X X' m,
      borrow (addBin X Y) (addBin X' Y) m] (deltaOk (var (0 : Fin 4)) (var 1) (var 2) (var 3)))
    h0 fun r L₀ hL₀ _ hinv => by
      let A : Fin 7 → Formula V :=
        ![X r, X' r, Y r, addCarry X Y r.val, addCarry X' Y r.val,
          borrow X X' r.val, borrow (addBin X Y) (addBin X' Y) r.val]
      have hA : ∀ i, (A i).size ≤ W :=
        vecCons_le (((hX r).trans le_workSize).trans le_workSize) <|
          vecCons_le (((hX' r).trans le_workSize).trans le_workSize) <|
            vecCons_le (((hY r).trans le_workSize).trans le_workSize) <|
              vecCons_le ((addCarry_le_workSize hX hY r.isLt.le).trans le_workSize) <|
                vecCons_le ((addCarry_le_workSize hX' hY r.isLt.le).trans le_workSize) <|
                  vecCons_le ((borrow_le_workSize hX hX' r.isLt.le).trans le_workSize) <|
                    vecCons_le (borrow_le_workSize hS hS' r.isLt.le) fun i => i.elim0
      obtain ⟨L₂, g₂, h₂⟩ := grows_step hL₀
        [deltaOk (var (3 : Fin 7)) (var 4) (var 5) (var 6)]
        (deltaOk (maj3 (var 0) (var 2) (var 3))
                 (maj3 (var 1) (var 2) (var 4))
                 (borrowStepF (var 0) (var 1) (var 5))
                 (borrowStepF (xor3 (var 0) (var 2) (var 3))
                              (xor3 (var 1) (var 2) (var 4)) (var 6)))
        (by decide) (by decide) A hA (by simpa [A, deltaOk] using hinv)
      exact ⟨L₂, g₂, by simpa [addCarry, addBin, borrow, r.isLt, A, deltaOk, borrowStepF] using h₂⟩
  let A : Fin 4 → Formula V :=
    ![addCarry X Y b, addCarry X' Y b, borrow X X' b, borrow (addBin X Y) (addBin X' Y) b]
  have hA : ∀ i, (A i).size ≤ W :=
    vecCons_le ((addCarry_le_workSize hX hY le_rfl).trans le_workSize) <|
      vecCons_le ((addCarry_le_workSize hX' hY le_rfl).trans le_workSize) <|
        vecCons_le ((borrow_le_workSize hX hX' le_rfl).trans le_workSize) <|
          vecCons_le (borrow_le_workSize hS hS' le_rfl) fun i => i.elim0
  obtain ⟨L₂, g₂, hB₂, hC₂⟩ := grows_step2 g₁.proof
    [deltaOk (var (0 : Fin 4)) (var 1) (var 2) (var 3),
      Proposition.neg (var 2), Proposition.neg (var 1)]
    (Proposition.neg (var 3)) (Proposition.neg (var 0))
    (by decide) (by decide) (by decide) (by decide) A hA
    (List.forall_mem_cons.2 ⟨hinv, List.forall_mem_cons.2 ⟨g₁.subset _ hle,
      List.forall_mem_cons.2 ⟨g₁.subset _ hno, List.forall_mem_nil _⟩⟩⟩)
  exact ⟨L₂, (g₁.trans g₂).mono (by dsimp only [W]; ring_nf; omega),
    by simpa [A, leBin] using hB₂, by simpa [A, addCarryOut] using hC₂⟩

/-- Two-sided additive monotonicity of `leBin` (with no overflow): from `X ≤ X'`, `Y ≤ Y'`, and
`¬addCarryOut X' Y'`, derive `addBin X Y ≤ addBin X' Y'` and `¬addCarryOut X Y`. -/
theorem grows_leBin_add {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b M : ℕ} {X X' Y Y' : BinVec V b} (hX : VecSizeLe X M) (hX' : VecSizeLe X' M)
    (hY : VecSizeLe Y M) (hY' : VecSizeLe Y' M) (hXX' : leBin X X' ∈ L) (hYY' : leBin Y Y' ∈ L)
    (hno : Proposition.neg (addCarryOut X' Y') ∈ L) :
    ∃ L', GrowsSize Γ L L'
      ((12 * b + 15) * (bitStepConst * (workSize b (workSize b M) + 1))) ∧
      leBin (addBin X Y) (addBin X' Y') ∈ L' ∧
      Proposition.neg (addCarryOut X Y) ∈ L' := by
  let M₁ := workSize b M
  let M₂ := workSize b M₁
  have hM12 : M₁ ≤ M₂ := le_workSize
  obtain ⟨L₁, g₁, hcomm₁, hc₁⟩ := grows_addBin_comm hL X' Y' hX' hY'
  obtain ⟨L₂, g₂, hnoYX'⟩ := grows_neg_of_iff g₁.proof (addCarry_le_workSize hX' hY' le_rfl)
    (addCarry_le_workSize hY' hX' le_rfl) hc₁ (g₁.subset _ hno)
  obtain ⟨L₃, g₃, hleYX', hnoY_X'⟩ := grows_leBin_add_left g₂.proof hY hY' hX'
    (g₂.subset _ (g₁.subset _ hYY')) hnoYX'
  obtain ⟨L₄, g₄, hcomm₂, hc₂⟩ := grows_addBin_comm g₃.proof Y X' hY hX'
  obtain ⟨L₅, g₅, hnoX'Y⟩ := grows_neg_of_iff g₄.proof (addCarry_le_workSize hY hX' le_rfl)
    (addCarry_le_workSize hX' hY le_rfl) hc₂ (g₄.subset _ hnoY_X')
  have hS_YX' := vecSizeLe_addBin_workSize hY hX'
  have hS_X'Y := vecSizeLe_addBin_workSize hX' hY
  have hS_Y'X' := vecSizeLe_addBin_workSize hY' hX'
  have hS_X'Y' := vecSizeLe_addBin_workSize hX' hY'
  obtain ⟨L₆, g₆, hcomm₁s⟩ := grows_binEq_symm g₅.proof hS_X'Y' hS_Y'X'
    (hcomm₁.mono fun _ h => g₅.subset _ (g₄.subset _ (g₃.subset _ (g₂.subset _ h))))
  obtain ⟨L₇, g₇, hleX'Y_X'Y'⟩ := grows_leBin_congr g₆.proof hS_YX' hS_X'Y hS_Y'X' hS_X'Y'
    (hcomm₂.mono fun _ h => g₆.subset _ (g₅.subset _ h)) hcomm₁s
    (g₆.subset _ (g₅.subset _ (g₄.subset _ hleYX')))
  obtain ⟨L₈, g₈, hleXY_X'Y, hnoXY⟩ := grows_leBin_add_left g₇.proof hX hX' hY
    (g₇.subset _ (g₆.subset _ (g₅.subset _ (g₄.subset _ (g₃.subset _ (g₂.subset _ (g₁.subset _
      hXX')))))))
    (g₇.subset _ (g₆.subset _ hnoX'Y))
  obtain ⟨L₉, g₉, hleXY_X'Y'⟩ := grows_leBin_trans g₈.proof (vecSizeLe_addBin_workSize hX hY)
    hS_X'Y hS_X'Y' hleXY_X'Y (g₈.subset _ hleX'Y_X'Y')
  have g := grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul (grows_trans_mul
    (grows_trans_mul (grows_trans_mul (grows_trans_mul (g₁.mono (mul_bitStep_le hM12))
    (g₂.mono (by rw [one_mul])) hM12) g₃ le_rfl) g₄ hM12)
    (g₅.mono (by rw [one_mul])) hM12) g₆ hM12) g₇ le_rfl) g₈ le_rfl) g₉ le_rfl
  exact ⟨L₉, g.mono (Nat.mul_le_mul_right _ (by omega)), hleXY_X'Y', g₉.subset _ hnoXY⟩

/-! ### Exact constant arithmetic on `constBin` (compiled via 0-atom tautologies) -/

private theorem eval_constBin (b k : ℕ) (r : Fin b) (σ : Fin 0 → Bool) :
    (constBin (V := Fin 0) b k r).eval σ = k.testBit r.val := by
  dsimp only [constBin]
  split_ifs with h
  · rw [h]; rfl
  · simp [h]

private theorem subst_constBin {b k : ℕ} (r : Fin b) :
    Proposition.subst (Atom' := V) Fin.elim0 (constBin (V := Fin 0) b k r) = constBin b k r := by
  dsimp only [constBin]
  split_ifs <;> rfl

private theorem mod_two_pow_succ_eq (k m : ℕ) :
    k % 2 ^ (m + 1) = k % 2 ^ m + if k.testBit m then 2 ^ m else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 := Nat.div_add_mod k (2 ^ m)
  have h2 := Nat.div_add_mod (k / 2 ^ m) 2
  have hr : k % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ m) with hm | hm
  · simp only [hm, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hk : k = 2 ^ (m + 1) * (k / 2 ^ m / 2) + k % 2 ^ m := by
      calc k = 2 ^ m * (k / 2 ^ m) + k % 2 ^ m := h1.symm
        _ = 2 ^ m * (2 * (k / 2 ^ m / 2) + 0) + k % 2 ^ m := by rw [← hm, h2]
        _ = 2 ^ (m + 1) * (k / 2 ^ m / 2) + k % 2 ^ m := by rw [hpow]; ring
    conv_lhs => rw [hk]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · simp only [hm, decide_true, ↓reduceIte]
    have hk : k = 2 ^ (m + 1) * (k / 2 ^ m / 2) + (k % 2 ^ m + 2 ^ m) := by
      calc k = 2 ^ m * (k / 2 ^ m) + k % 2 ^ m := h1.symm
        _ = 2 ^ m * (2 * (k / 2 ^ m / 2) + 1) + k % 2 ^ m := by rw [← hm, h2]
        _ = 2 ^ (m + 1) * (k / 2 ^ m / 2) + (k % 2 ^ m + 2 ^ m) := by rw [hpow]; ring
    conv_lhs => rw [hk]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem subst_addCarry_constBin {b k₁ k₂ : ℕ} :
    ∀ m, Proposition.subst (Atom' := V) Fin.elim0
        (addCarry (constBin (V := Fin 0) b k₁) (constBin b k₂) m)
      = addCarry (constBin b k₁) (constBin b k₂) m
  | 0 => rfl
  | m + 1 => by
    dsimp only [addCarry]
    split_ifs with h
    · simp only [subst_maj3, subst_constBin, subst_addCarry_constBin m]
    · rfl

private theorem subst_borrow_constBin {b k₁ k₂ : ℕ} :
    ∀ m, Proposition.subst (Atom' := V) Fin.elim0
        (borrow (constBin (V := Fin 0) b k₁) (constBin b k₂) m)
      = borrow (constBin b k₁) (constBin b k₂) m
  | 0 => rfl
  | m + 1 => by
    dsimp only [borrow]
    split_ifs with h
    · simp only [subst_or, subst_and, subst_neg, subst_iff,
        subst_constBin, subst_borrow_constBin m]
    · rfl

private theorem eval_addCarry_constBin (b k₁ k₂ : ℕ) (σ : Fin 0 → Bool) :
    ∀ m ≤ b, (addCarry (constBin (V := Fin 0) b k₁) (constBin b k₂) m).eval σ =
      decide (2 ^ m ≤ k₁ % 2 ^ m + k₂ % 2 ^ m)
  | 0, _ => by simp [addCarry, Nat.mod_one]
  | m + 1, hm => by
    have ih := eval_addCarry_constBin b k₁ k₂ σ m (by omega)
    have hlt : m < b := by omega
    dsimp only [addCarry]
    rw [dite_eq_left_of_eq_true (eq_true hlt), eval_maj3, eval_constBin, eval_constBin, ih]
    have hm1 := mod_two_pow_succ_eq k₁ m
    have hm2 := mod_two_pow_succ_eq k₂ m
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have hr1 : k₁ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr2 : k₂ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases h1 : k₁.testBit m <;> cases h2 : k₂.testBit m <;>
      by_cases hc : 2 ^ m ≤ k₁ % 2 ^ m + k₂ % 2 ^ m <;>
      simp_all <;> omega

private theorem eval_addBin_constBin (b k₁ k₂ : ℕ) (r : Fin b) (σ : Fin 0 → Bool) :
    (addBin (constBin (V := Fin 0) b k₁) (constBin b k₂) r).eval σ = (k₁ + k₂).testBit r.val := by
  rw [addBin, eval_xor3, eval_constBin, eval_constBin,
      eval_addCarry_constBin b k₁ k₂ σ r.val r.isLt.le]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  have h1 := Nat.div_add_mod k₁ (2 ^ r.val)
  have h2 := Nat.div_add_mod k₂ (2 ^ r.val)
  have hr1 : k₁ % 2 ^ r.val < 2 ^ r.val := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr2 : k₂ % 2 ^ r.val < 2 ^ r.val := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpos : 0 < 2 ^ r.val := Nat.two_pow_pos _
  by_cases hc : 2 ^ r.val ≤ k₁ % 2 ^ r.val + k₂ % 2 ^ r.val
  · have hdiv : (k₁ + k₂) / 2 ^ r.val = k₁ / 2 ^ r.val + k₂ / 2 ^ r.val + 1 := by
      have hsum : k₁ + k₂ = 2 ^ r.val * (k₁ / 2 ^ r.val + k₂ / 2 ^ r.val + 1) +
          (k₁ % 2 ^ r.val + k₂ % 2 ^ r.val - 2 ^ r.val) := by
        rw [Nat.mul_add, Nat.mul_add, mul_one]; omega
      have hrem_lt : k₁ % 2 ^ r.val + k₂ % 2 ^ r.val - 2 ^ r.val < 2 ^ r.val := by omega
      rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (k₁ / 2 ^ r.val) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (k₂ / 2 ^ r.val) with hb | hb <;>
    simp [hc, ha, hb, Nat.add_mod]
  · have hdiv : (k₁ + k₂) / 2 ^ r.val = k₁ / 2 ^ r.val + k₂ / 2 ^ r.val := by
      have hsum : k₁ + k₂ = 2 ^ r.val * (k₁ / 2 ^ r.val + k₂ / 2 ^ r.val) +
          (k₁ % 2 ^ r.val + k₂ % 2 ^ r.val) := by
        rw [Nat.mul_add]; omega
      have hrem_lt : k₁ % 2 ^ r.val + k₂ % 2 ^ r.val < 2 ^ r.val := by omega
      rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem_lt, add_zero]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (k₁ / 2 ^ r.val) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (k₂ / 2 ^ r.val) with hb | hb <;>
    simp [hc, ha, hb, Nat.add_mod]

private theorem eval_borrow_constBin (b k₁ k₂ : ℕ) (σ : Fin 0 → Bool) :
    ∀ m ≤ b, (borrow (constBin (V := Fin 0) b k₁) (constBin b k₂) m).eval σ =
      decide (k₂ % 2 ^ m < k₁ % 2 ^ m)
  | 0, _ => by simp [borrow, Nat.mod_one]
  | m + 1, hm => by
    have ih := eval_borrow_constBin b k₁ k₂ σ m (by omega)
    have hlt : m < b := by omega
    dsimp only [borrow]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [Proposition.eval_or_bool, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      Proposition.eval_bot_bool, Formula.eval_iff, eval_constBin, ih]
    have hm1 := mod_two_pow_succ_eq k₁ m
    have hm2 := mod_two_pow_succ_eq k₂ m
    have hr1 : k₁ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr2 : k₂ % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases h1 : k₁.testBit m <;> cases h2 : k₂.testBit m <;>
      by_cases hc : k₂ % 2 ^ m < k₁ % 2 ^ m <;>
      simp_all <;> omega

private theorem grows_closed_taut {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {S : ℕ} (φ : Formula (Fin 0)) (ψ : Formula V)
    (heval : ∀ σ : Fin 0 → Bool, φ.eval σ = true) (hsz : φ.size ≤ S)
    (hsubst : Proposition.subst Fin.elim0 φ = ψ) :
    ∃ L', GrowsSize Γ L L' (tautBound 0 S) ∧ ψ ∈ L' := by
  obtain ⟨L', g', h'⟩ := GrowsSize.of_derivesIn hL
    (derivesIn_tautSubst φ heval (V := V) Fin.elim0 (M := 0) (fun i => i.elim0))
  have hmono : tautBound 0 φ.size ≤ tautBound 0 S := by
    unfold tautBound
    have hsq : (0 + φ.size + 3) ^ 2 ≤ (0 + S + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hm : φ.size * (6000 * (0 + φ.size + 3) ^ 2) ≤ S * (6000 * (0 + S + 3) ^ 2) :=
      Nat.mul_le_mul hsz (Nat.mul_le_mul_left _ hsq)
    omega
  exact ⟨L', g'.mono (by simpa using hmono), hsubst ▸ h'⟩

/-- Exact constant addition in Frege: for `k₁ + k₂ < 2^b`, derive
`addBin (constBin b k₁) (constBin b k₂) ≡ constBin b (k₁ + k₂)` and `¬addCarryOut`. -/
theorem grows_constBin_add {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b k₁ k₂ : ℕ} (hsum : k₁ + k₂ < 2 ^ b) :
    ∃ L', GrowsSize Γ L L' ((b + 1) * tautBound 0 (200 * (b + 2))) ∧
      BinEqIn L' (addBin (constBin b k₁) (constBin b k₂)) (constBin b (k₁ + k₂)) ∧
      Proposition.neg (addCarryOut (constBin b k₁) (constBin b k₂)) ∈ L' := by
  obtain ⟨L₁, g₁, hC₁⟩ := grows_closed_taut hL (S := 200 * (b + 2))
    (Proposition.neg (addCarryOut (constBin (V := Fin 0) b k₁) (constBin b k₂)))
    (Proposition.neg (addCarryOut (constBin b k₁) (constBin b k₂)))
    (fun σ => by
      simp [addCarryOut, eval_addCarry_constBin b k₁ k₂ σ b le_rfl,
        Nat.mod_eq_of_lt (by omega : k₁ < 2 ^ b), Nat.mod_eq_of_lt (by omega : k₂ < 2 ^ b),
        Nat.not_le.2 hsum])
    (by
      have hc := size_addCarry_le (X := constBin (V := Fin 0) b k₁) (Y := constBin b k₂)
        (size_constBin_le b k₁) (size_constBin_le b k₂) b
      simp only [addCarryOut, Proposition.size]; omega)
    (by simp [addCarryOut, subst_addCarry_constBin])
  obtain ⟨L₂, g₂, hB₂⟩ := grows_forall_fin (S := tautBound 0 (200 * (b + 2)))
    (fun r : Fin b => Formula.iff (addBin (constBin b k₁) (constBin b k₂) r)
      (constBin b (k₁ + k₂) r)) g₁.proof fun r L₀ hL₀ _ =>
    grows_closed_taut hL₀ (S := 200 * (b + 2))
      (Formula.iff (addBin (constBin (V := Fin 0) b k₁) (constBin b k₂) r)
        (constBin b (k₁ + k₂) r))
      (Formula.iff (addBin (constBin b k₁) (constBin b k₂) r) (constBin b (k₁ + k₂) r))
      (fun _ => by simp [eval_addBin_constBin, eval_constBin])
      (by
        have ha := vecSizeLe_addBin (X := constBin (V := Fin 0) b k₁) (Y := constBin b k₂)
          (size_constBin_le b k₁) (size_constBin_le b k₂) r
        have hb := size_constBin_le (V := Fin 0) b (k₁ + k₂) r
        simp only [Formula.size_iff]; omega)
      (by simp [addBin, subst_constBin, subst_addCarry_constBin])
  exact ⟨L₂, (g₁.trans g₂).mono (by ring_nf; omega), hB₂, g₂.subset _ hC₁⟩

/-- Contradiction on constant comparisons: for `k₂ < k₁ < 2^b`, derive
`¬leBin (constBin b k₁) (constBin b k₂)` in Frege. -/
theorem grows_not_leBin_constBin {Γ L : List (Formula V)} (hL : Frege.IsProof Γ L)
    {b k₁ k₂ : ℕ} (hlt : k₂ < k₁) (hk₁ : k₁ < 2 ^ b) :
    ∃ L', GrowsSize Γ L L' (tautBound 0 (100 * (b + 2))) ∧
      Proposition.neg (leBin (constBin b k₁) (constBin b k₂)) ∈ L' :=
  grows_closed_taut hL (S := 100 * (b + 2))
    (Proposition.neg (leBin (constBin (V := Fin 0) b k₁) (constBin b k₂)))
    (Proposition.neg (leBin (constBin b k₁) (constBin b k₂)))
    (fun σ => by
      simp [leBin, eval_borrow_constBin b k₁ k₂ σ b le_rfl,
        Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt (hlt.trans hk₁), hlt])
    (by
      have hb := size_leBin_le (X := constBin (V := Fin 0) b k₁) (Y := constBin b k₂)
        (size_constBin_le b k₁) (size_constBin_le b k₂)
      simp only [Proposition.size]; omega)
    (by simp [leBin, subst_borrow_constBin])

end CarrySave

end Cslib.Logic.PL.Frege
