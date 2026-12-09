/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.O2P
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Problems.SAT

import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.NP.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Tactic.PolyTime

/-!
# Chakaravarthy–Roy theorem: `NP ⊆ P/poly ↔ PH = O₂P ↔ SAT ∈ O₂P`

Venkatesan T. Chakaravarthy and Sambuddha Roy ([ChakaravarthyRoy2006]) sharpened both the
Karp–Lipton theorem (`PH = Σ₂`) and the Cai–Sengupta theorem (`PH = S₂P`) to an exact
biconditional with oblivious symmetric alternation `O₂P`:

* **`SigmaP_two_subset_O2P_of_SAT`**: under `SAT ∈ P/poly`, every problem in `Σ₂` (for any
  instance encoding `enc`) lies in `O₂P`. The proof constructs a self-proving 3-circuit oblivious
  verifier on bit strings (`(C₁, C₂, C₃)` deciding `SAT` on three nested `NP` predicates, with
  `C₃` checking `(C₁, C₂)` as a pair) and transfers to arbitrary encodings via a polynomial-time
  machine replay reduction.
* **`PH_eq_O2P_of_SAT`**: under `SAT ∈ P/poly`, `PH enc = O2P enc` for every encoding `enc`.
* **`NP_subset_PPolyOn_iff_PH_eq_O2P`**: `NP encBits ⊆ PPolyOn encBits ↔ PH encBits = O2P encBits`.
* **`SAT_mem_PPolyOn_iff_SAT_mem_O2P`**: `SAT ∈ PPolyOn encCNF ↔ SAT ∈ O2P encCNF`.

## Main results

* `Cslib.Complexity.SigmaP_two_subset_O2P_of_SAT`: `SAT ∈ P/poly ⇒ Σ₂ ⊆ O₂P`.
* `Cslib.Complexity.PH_eq_O2P_of_SAT`: `SAT ∈ P/poly ⇒ PH = O₂P`.
* `Cslib.Complexity.NP_subset_PPolyOn_iff_PH_eq_O2P`: `NP ⊆ P/poly ↔ PH = O₂P`.
* `Cslib.Complexity.SAT_mem_PPolyOn_iff_SAT_mem_O2P`: `SAT ∈ P/poly ↔ SAT ∈ O₂P`.

## References

* [V. T. Chakaravarthy and S. Roy, *Oblivious Symmetric Alternation*][ChakaravarthyRoy2006]
* [R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [J.-Y. Cai, *$S_2^p \subseteq \mathrm{ZPP}^{\mathrm{NP}}$*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM
  MultiTapePTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-! ### Self-proving 3-circuit oblivious verifier on bit strings -/

section BitStrings

/-- Run `SAT.search` on formula `φ` using advice circuits `w` (size `S.eval n`, width `W.eval n`)
and check the resulting assignment with `SAT.verifier`. -/
private def satAdviceCheck (S W : Polynomial ℕ) (n : ℕ) (w : List Bool) (φ : CNF ℕ) : Bool :=
  SAT.verifier (φ, SAT.search (fun ψ => evalAdvice (S.eval n) (W.eval n) w (encCNF ψ)) φ)

private theorem computableInPolyTime_satAdviceCheck {γ : Type} {encIn : γ ↪ List Bool}
    (S W : Polynomial ℕ) {n : γ → ℕ} {w : γ → List Bool} {φ : γ → CNF ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun a => satAdviceCheck S W (n a) (w a) (φ a)) encIn encBool := by
  unfold satAdviceCheck
  have hD : ComputableInPolyTime (fun p : γ × CNF ℕ =>
      evalAdvice (S.eval (n p.1)) (W.eval (n p.1)) (w p.1) (encCNF p.2))
      (encProd encIn encCNF) encBool :=
    computableInPolyTime_evalAdvice_eval S W (by polytime) (by polytime)
      ((ComputableInPolyTime.of_eq (f := encCNF) (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.snd encIn encCNF))
  exact SAT.computableInPolyTime_verifier.comp (hφ.prod (SAT.computableInPolyTime_search hD hφ))

/-- Self-verifying `NP` advice checker from `SAT ∈ P/poly`: any `B ∈ NP encγ` admits a
polynomial-time Cook–Levin reduction `f : γ → CNF ℕ` and oblivious SAT-search advice `α n` (of
length `P.eval n`) whose self-checking wrapper `satAdviceCheck S W n C (f a)` is always sound
(`= true → a ∈ B`) and complete for `C = α n` whenever `(encγ a).length ≤ L.eval n`. -/
private theorem exists_satAdviceChecker_of_mem_NP {γ : Type} {encγ : γ ↪ List Bool}
    {B : Set γ} (hSAT : SAT ∈ PPolyOn encCNF) (hB : B ∈ NP encγ) (L : Polynomial ℕ) :
    ∃ (S W P : Polynomial ℕ) (f : γ → CNF ℕ) (α : ℕ → List Bool),
      ComputableInPolyTime f encγ encCNF ∧
      (∀ n, (α n).length = P.eval n) ∧
      (∀ n C a, satAdviceCheck S W n C (f a) = true → a ∈ B) ∧
      (∀ n a, (encγ a).length ≤ L.eval n → (satAdviceCheck S W n (α n) (f a) = true ↔ a ∈ B)) := by
  obtain ⟨L_sat, hL_sat, hSAT_iff⟩ := hSAT
  obtain ⟨f, hf, hf_iff⟩ := CookLevin.SAT_npHard _ _ hB
  obtain ⟨c, d, hf_len⟩ := hf.polyBounded_length.exists_le
  let F : Polynomial ℕ := Polynomial.C c * (L + 1) ^ d
  let N : Polynomial ℕ := F + (F + 1) * (8 * F + 11)
  obtain ⟨S, W, P, α, hlen_α, -, heval_α⟩ := PPoly.exists_evalAdvice hL_sat N
  have hsound (n : ℕ) (C : List Bool) (a : γ) (h : satAdviceCheck S W n C (f a) = true) :
      a ∈ B := (hf_iff a).2 ⟨_, h⟩
  refine ⟨S, W, P, f, α, hf, hlen_α, hsound, fun n a ha => ⟨hsound n (α n) a, fun hmem => ?_⟩⟩
  have hF : (encCNF (f a)).length ≤ F.eval n :=
    (hf_len a).trans (by
      simpa only [F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one] using
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) d))
  have hN : N.eval n = SAT.queryBound (F.eval n) := by
    simp [N, SAT.queryBound, Polynomial.eval_add, Polynomial.eval_mul]
  refine SAT.verifier_search (fun ψ hψ => ?_) ((hf_iff a).1 hmem)
  exact (heval_α n (encCNF ψ) (hN ▸ hψ.trans (SAT.queryBound_mono hF))).trans (hSAT_iff ψ).symm

/-- The cheating-circuit predicate `B₃` for a pair of advice checkers `(check1, check2)` lies in
`NP` over `encProd encUnary (encProd encBits encBits)`. -/
private theorem mem_NP_cheatPair {p₁ p₂ : Polynomial ℕ} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    {check1 check2 : List Bool → List Bool → List Bool → Bool}
    (hchk1 : ∀ {γ : Type} {e : γ ↪ List Bool} {x c u : γ → List Bool},
      ComputableInPolyTime x e encBits → ComputableInPolyTime c e encBits →
      ComputableInPolyTime u e encBits →
      ComputableInPolyTime (fun a => check1 (x a) (c a) (u a)) e encBool)
    (hchk2 : ∀ {γ : Type} {e : γ ↪ List Bool} {x c₁ c₂ : γ → List Bool},
      ComputableInPolyTime x e encBits → ComputableInPolyTime c₁ e encBits →
      ComputableInPolyTime c₂ e encBits →
      ComputableInPolyTime (fun a => check2 (x a) (c₁ a) (c₂ a)) e encBool) :
    ({q : ℕ × (List Bool × List Bool) |
      ∃ (x u v : List Bool), x.length = q.1 ∧ u.length = p₁.eval q.1 ∧ v.length = p₂.eval q.1 ∧
        ((V (x, u ++ v) = false ∧ check1 x q.2.1 u = false) ∨
         (check1 x q.2.1 u = false ∧ check2 x q.2.1 q.2.2 = false))} :
      Set (ℕ × (List Bool × List Bool))) ∈
      NP (encProd encUnary (encProd encBits encBits)) := by
  let encIn3 := encProd encUnary (encProd encBits encBits)
  let P_wit : Polynomial ℕ := Polynomial.X + p₁ + p₂
  let V₃ : (ℕ × (List Bool × List Bool)) × List Bool → Bool := fun p =>
    let n := p.1.1
    let x := p.2.take n
    let u := (p.2.drop n).take (p₁.eval n)
    let v := (p.2.drop (n + p₁.eval n)).take (p₂.eval n)
    (!V (x, u ++ v) && !check1 x p.1.2.1 u) || (!check1 x p.1.2.1 u && !check2 x p.1.2.1 p.1.2.2)
  have hV₃ : ComputableInPolyTime V₃ (encProd encIn3 encBits) encBool := by
    let enc := encProd encIn3 encBits
    have hq : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1)
        enc encIn3 := by fun_prop
    have hw : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.2)
        enc encBits := by fun_prop
    have hn : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1.1)
        enc encUnary := (ComputableInPolyTime.fst encUnary _).comp hq
    have hC12 : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1.2)
        enc (encProd encBits encBits) := (ComputableInPolyTime.snd encUnary _).comp hq
    have hC₁ : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1.2.1)
        enc encBits := (ComputableInPolyTime.fst encBits encBits).comp hC12
    have hC₂ : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool => p.1.2.2)
        enc encBits := (ComputableInPolyTime.snd encBits encBits).comp hC12
    have hx : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool =>
        p.2.take p.1.1) enc encBits := by fun_prop
    have hu : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool =>
        (p.2.drop p.1.1).take (p₁.eval p.1.1)) enc encBits := by fun_prop
    have hv : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool =>
        (p.2.drop (p.1.1 + p₁.eval p.1.1)).take (p₂.eval p.1.1)) enc encBits := by fun_prop
    have hVapp : ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × List Bool =>
        V (p.2.take p.1.1, (p.2.drop p.1.1).take (p₁.eval p.1.1) ++
          (p.2.drop (p.1.1 + p₁.eval p.1.1)).take (p₂.eval p.1.1))) enc encBool := by fun_prop
    have h1 := hchk1 hx hC₁ hu
    have h2 := hchk2 hx hC₁ hC₂
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hVapp)
        (ComputableInPolyTime.bool_not.comp h1))
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp h1)
        (ComputableInPolyTime.bool_not.comp h2))
  refine mem_NP.2 ⟨P_wit, V₃, hV₃, fun ⟨n, C₁, C₂⟩ => ?_⟩
  have hP_le : n + p₁.eval n + p₂.eval n ≤
      P_wit.eval (encProd encUnary (encProd encBits encBits) (n, (C₁, C₂))).length := by
    have hn_le : n ≤ (encProd encUnary (encProd encBits encBits) (n, (C₁, C₂))).length := by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
    exact (by simp [P_wit] : n + p₁.eval n + p₂.eval n = P_wit.eval n).le.trans
      (P_wit.eval_mono hn_le)
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, u, v, hx, hu, hv, hcheat⟩ => ?_, fun ⟨w, hw, hV₃_true⟩ => ?_⟩
  · let w := x ++ u ++ v ++
      List.replicate (P_wit.eval (encProd encUnary (encProd encBits encBits) (n, (C₁, C₂))).length
        - (n + p₁.eval n + p₂.eval n)) false
    refine ⟨w, by
      simp only [w, List.length_append, hx, hu, hv, List.length_replicate, Nat.add_sub_of_le hP_le],
      ?_⟩
    have hwx : w.take n = x := by simp only [w, List.append_assoc, List.take_left' hx]
    have hwu : (w.drop n).take (p₁.eval n) = u := by
      simp only [w, List.append_assoc, List.drop_left' hx, List.take_left' hu]
    have hwv : (w.drop (n + p₁.eval n)).take (p₂.eval n) = v := by
      have hl : (x ++ u).length = n + p₁.eval n := by simp [hx, hu]
      simp only [w, List.append_assoc]
      rw [← List.append_assoc x u, List.drop_left' hl, List.take_left' hv]
    dsimp only [V₃]; rw [hwx, hwu, hwv]
    rcases hcheat with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · dsimp only [V₃] at hV₃_true
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hV₃_true
    exact ⟨w.take n, (w.drop n).take (p₁.eval n), (w.drop (n + p₁.eval n)).take (p₂.eval n),
      by rw [List.length_take, hw]; omega,
      by rw [List.length_take, List.length_drop, hw]; omega,
      by rw [List.length_take, List.length_drop, hw]; omega, hV₃_true⟩

/-- Self-proving oblivious `O₂P` verifier built from a pair of checkers `(check2, check3)` with
honest advice triple `(α₁, α₂, α₃)`: `check3` catches any cheating pair `(C₁, C₂)` while never
flagging `(α₁ n, α₂ n)`. -/
private theorem mem_O2P_of_selfProving_checkers {A : Set (List Bool)}
    {P₁ P₂ P₃ : Polynomial ℕ} {α₁ α₂ α₃ : ℕ → List Bool}
    (hlen₁ : ∀ n, (α₁ n).length = P₁.eval n) (hlen₂ : ∀ n, (α₂ n).length = P₂.eval n)
    (hlen₃ : ∀ n, (α₃ n).length = P₃.eval n)
    {check2 : List Bool → List Bool → List Bool → Bool}
    {check3 : ℕ → List Bool → List Bool → List Bool → Bool}
    (hchk2_pt : ∀ {γ : Type} {e : γ ↪ List Bool} {x c₁ c₂ : γ → List Bool},
      ComputableInPolyTime x e encBits → ComputableInPolyTime c₁ e encBits →
      ComputableInPolyTime c₂ e encBits →
      ComputableInPolyTime (fun a => check2 (x a) (c₁ a) (c₂ a)) e encBool)
    (hchk3_pt : ∀ {γ : Type} {e : γ ↪ List Bool} {n : γ → ℕ} {c₁ c₂ c₃ : γ → List Bool},
      ComputableInPolyTime n e encUnary → ComputableInPolyTime c₁ e encBits →
      ComputableInPolyTime c₂ e encBits → ComputableInPolyTime c₃ e encBits →
      ComputableInPolyTime (fun a => check3 (n a) (c₁ a) (c₂ a) (c₃ a)) e encBool)
    (hhonest : ∀ n C₃, check3 n (α₁ n) (α₂ n) C₃ = false)
    (hyes : ∀ x, x ∈ A → check2 x (α₁ x.length) (α₂ x.length) = true)
    (hno : ∀ x C₁ C₂, C₁.length = P₁.eval x.length → C₂.length = P₂.eval x.length →
      x ∉ A → check2 x C₁ C₂ = true → check3 x.length C₁ C₂ (α₃ x.length) = true) :
    A ∈ O2P encBits := by
  let P_tot : Polynomial ℕ := P₁ + P₂ + P₃
  let V_O2P : List Bool × List Bool → Bool := fun p =>
    let n := p.1.length
    let y := p.2.take (P_tot.eval n); let z := p.2.drop (P_tot.eval n)
    if check3 n (z.take (P₁.eval n)) ((z.drop (P₁.eval n)).take (P₂.eval n))
        (y.drop (P₁.eval n + P₂.eval n)) then true
    else if check3 n (y.take (P₁.eval n)) ((y.drop (P₁.eval n)).take (P₂.eval n))
        (z.drop (P₁.eval n + P₂.eval n)) then false
    else check2 p.1 (y.take (P₁.eval n)) ((y.drop (P₁.eval n)).take (P₂.eval n))
  have hV_O2P : ComputableInPolyTime V_O2P (encProd encBits encBits) encBool := by
    exact ComputableInPolyTime.ite'
      (hchk3_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite'
        (hchk3_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.const false)
        (hchk2_pt (by fun_prop) (by fun_prop) (by fun_prop)))
  refine ⟨P_tot, P_tot, V_O2P, hV_O2P, fun n => ?_⟩
  let wstar : List Bool := α₁ n ++ α₂ n ++ α₃ n
  have hwl : wstar.length = P_tot.eval n := by
    simp only [wstar, P_tot, List.length_append, hlen₁, hlen₂, hlen₃, Polynomial.eval_add]
  have hw1 : wstar.take (P₁.eval n) = α₁ n := by
    simp only [wstar, List.append_assoc, List.take_left' (hlen₁ n)]
  have hw2 : (wstar.drop (P₁.eval n)).take (P₂.eval n) = α₂ n := by
    simp only [wstar, List.append_assoc, List.drop_left' (hlen₁ n), List.take_left' (hlen₂ n)]
  have hw3 : wstar.drop (P₁.eval n + P₂.eval n) = α₃ n :=
    List.drop_left' (by simp [hlen₁, hlen₂])
  refine ⟨wstar, wstar, hwl, hwl, fun x hx => ?_⟩
  rw [encBits_apply] at hx
  refine ⟨fun hmem z' _ => ?_, fun hnot y' hy' => ?_⟩
  · dsimp only [V_O2P]
    rw [hx, ← hwl, List.take_left, List.drop_left, hw1, hw2, hw3]
    by_cases h1 : check3 n (z'.take (P₁.eval n)) ((z'.drop (P₁.eval n)).take (P₂.eval n))
        (α₃ n) = true
    · simp only [h1, ↓reduceIte]
    · simp only [Bool.eq_false_iff.2 h1, hhonest n _, Bool.false_eq_true, ↓reduceIte]
      exact hx ▸ hyes x hmem
  · dsimp only [V_O2P]
    rw [hx, ← hy', List.take_left, List.drop_left, hw1, hw2, hw3, hhonest n _]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set C₁ := y'.take (P₁.eval n); set C₂ := (y'.drop (P₁.eval n)).take (P₂.eval n)
    have hC₁ : C₁.length = P₁.eval n := by simp [C₁, hy', P_tot]; omega
    have hC₂ : C₂.length = P₂.eval n := by simp [C₂, hy', P_tot]; omega
    by_cases h2 : check3 n C₁ C₂ (α₃ n) = true
    · simp only [h2, ↓reduceIte]
    · simp only [Bool.eq_false_iff.2 h2, Bool.false_eq_true, ↓reduceIte]
      exact Bool.eq_false_iff.2 fun h2t => h2 (hx ▸ hno x C₁ C₂ (hx.symm ▸ hC₁) (hx.symm ▸ hC₂)
        hnot h2t)

/-- Core Chakaravarthy–Roy collapse on bit strings: `SAT ∈ P/poly ⇒ Σ₂ encBits ⊆ O₂P encBits`. -/
private theorem SigmaP_two_encBits_subset_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) :
    SigmaP 2 encBits ⊆ O2P encBits := by
  rintro A ⟨ps, V, hlen, hV, hA⟩
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.1 hlen
  have hA_iff (x : List Bool) :
      x ∈ A ↔ ∃ u : List Bool, u.length = p₁.eval x.length ∧
        ∀ v : List Bool, v.length = p₂.eval x.length → V (x, u ++ v) = true := by
    rw [hA x]
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil, encBits_apply]
  let B₁ : Set (List Bool × List Bool) :=
    {p | ∃ v : List Bool, v.length = p₂.eval p.1.length ∧ V (p.1, p.2 ++ v) = false}
  have hB₁_NP : B₁ ∈ NP (encProd encBits encBits) := by
    convert mem_NP_setOf_exists_append (enc := encBits) (by polytime : ComputableInPolyTime
      (fun p => !V p) (encProd encBits encBits) encBool) p₂ using 1
    ext ⟨x, u⟩; simp only [B₁, Set.mem_ofPred_eq, encBits_apply, Bool.not_eq_true']
  have hmk_pt {S W : Polynomial ℕ} {f : List Bool × List Bool → CNF ℕ}
      (hf : ComputableInPolyTime f (encProd encBits encBits) encCNF)
      {γ : Type} {e : γ ↪ List Bool} {x c u : γ → List Bool}
      (hx : ComputableInPolyTime x e encBits) (hc : ComputableInPolyTime c e encBits)
      (hu : ComputableInPolyTime u e encBits) :
      ComputableInPolyTime (fun a => satAdviceCheck S W (x a).length (c a) (f (x a, u a)))
        e encBool :=
    computableInPolyTime_satAdviceCheck S W (by polytime) hc (hf.comp (hx.prod hu))
  obtain ⟨S₁, W₁, P₁, f₁, α₁, hf₁, hlen_α₁, hchk1_s, hchk1_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT hB₁_NP (2 * Polynomial.X + 1 + p₁)
  let check1 (x C₁ u : List Bool) : Bool := satAdviceCheck S₁ W₁ x.length C₁ (f₁ (x, u))
  let B₂ : Set (List Bool × List Bool) :=
    {p | ∃ u : List Bool, u.length = p₁.eval p.1.length ∧ check1 p.1 p.2 u = false}
  have hB₂_NP : B₂ ∈ NP (encProd encBits encBits) := by
    have hchk : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        check1 q.1.1 q.1.2 (q.2.take (p₁.eval q.1.1.length)))
        (encProd (encProd encBits encBits) encBits) encBool :=
      hmk_pt hf₁ (by polytime) (by polytime) (by polytime)
    refine mem_NP.2 ⟨p₁, fun q => !check1 q.1.1 q.1.2 (q.2.take (p₁.eval q.1.1.length)),
      by polytime, fun ⟨x, C₁⟩ => ?_⟩
    have hle : p₁.eval x.length ≤ p₁.eval (encProd encBits encBits (x, C₁)).length :=
      p₁.eval_mono (by simp only [length_encProd, encBits_apply]; omega)
    simp only [B₂, Set.mem_ofPred_eq, Bool.not_eq_true']
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u ++ List.replicate (p₁.eval _ - u.length) false,
        by rw [List.length_append, List.length_replicate, hu, Nat.add_sub_of_le hle],
        by rwa [List.take_left' hu]⟩,
      fun ⟨u', hu', h⟩ => ⟨u'.take (p₁.eval x.length),
        by rw [List.length_take, hu', Nat.min_eq_left hle], h⟩⟩
  obtain ⟨S₂, W₂, P₂, f₂, α₂, hf₂, hlen_α₂, hchk2_s, hchk2_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT hB₂_NP (2 * Polynomial.X + 1 + P₁)
  let check2 (x C₁ C₂ : List Bool) : Bool := satAdviceCheck S₂ W₂ x.length C₂ (f₂ (x, C₁))
  obtain ⟨S₃, W₃, P₃, f₃, α₃, hf₃, hlen_α₃, hchk3_s, hchk3_c⟩ :=
    exists_satAdviceChecker_of_mem_NP hSAT
      (mem_NP_cheatPair (p₁ := p₁) (check1 := check1) (check2 := check2) hV
        (fun hx hc hu => hmk_pt hf₁ hx hc hu) (fun hx hc₁ hc₂ => hmk_pt hf₂ hx hc₂ hc₁))
      (2 * Polynomial.X + 2 * P₁ + P₂ + 2)
  let check3 (n : ℕ) (C₁ C₂ C₃ : List Bool) : Bool := satAdviceCheck S₃ W₃ n C₃ (f₃ (n, (C₁, C₂)))
  refine mem_O2P_of_selfProving_checkers (check2 := check2) (check3 := check3)
    hlen_α₁ hlen_α₂ hlen_α₃ (fun hx hc₁ hc₂ => hmk_pt hf₂ hx hc₂ hc₁)
    (fun hn hc₁ hc₂ hc₃ => computableInPolyTime_satAdviceCheck S₃ W₃ hn hc₃
      (hf₃.comp (hn.prod (hc₁.prod hc₂)))) (fun n C₃ => ?_) (fun x hmem => ?_)
    (fun x C₁ C₂ hC₁ hC₂ hnot h2t => ?_)
  · refine Bool.eq_false_iff.2 fun ht => ?_
    rcases hchk3_s _ _ _ ht with ⟨x, u, v, hx, hu, hv, (⟨hVf, h1f⟩ | ⟨h1f, h2f⟩)⟩
    · dsimp only at hx hu hv
      have h1t : check1 x (α₁ n) u = true := by
        rw [← hx]
        exact (hchk1_c x.length (x, u) (by simp [hx, hu])).2 ⟨v, hx ▸ hv, hVf⟩
      exact Bool.false_ne_true (h1f.symm.trans h1t)
    · dsimp only at hx hu hv
      have h2t : check2 x (α₁ n) (α₂ n) = true := by
        rw [← hx]
        exact (hchk2_c x.length (x, α₁ x.length) (by simp [hlen_α₁])).2 ⟨u, hx ▸ hu, hx ▸ h1f⟩
      exact Bool.false_ne_true (h2f.symm.trans h2t)
  · obtain ⟨u, hu, hVu⟩ := (hA_iff x).1 hmem
    have hB₂ : (x, α₁ x.length) ∈ B₂ := ⟨u, hu, Bool.eq_false_iff.2 fun ht =>
      let ⟨v, hv, hVf⟩ := hchk1_s _ _ _ ht; Bool.false_ne_true (hVf.symm.trans (hVu v hv))⟩
    exact (hchk2_c x.length (x, α₁ x.length) (by simp [hlen_α₁])).2 hB₂
  · obtain ⟨u, hu, h1f⟩ := hchk2_s _ _ _ h2t
    have hex_v : ∃ v : List Bool, v.length = p₂.eval x.length ∧ V (x, u ++ v) = false := by
      by_contra hall; push Not at hall
      exact hnot ((hA_iff x).2 ⟨u, hu, fun v hv => Bool.eq_true_of_not_eq_false (hall v hv)⟩)
    obtain ⟨v, hv, hVf⟩ := hex_v
    exact (hchk3_c x.length (x.length, (C₁, C₂)) (by simp [hC₁, hC₂]; omega)).2
      ⟨x, u, v, rfl, hu, hv, Or.inl ⟨hVf, h1f⟩⟩

end BitStrings

/-! ### Transfer from `encBits` to arbitrary encodings `enc` -/

/-- Every problem in `Σ₂ enc` reduces in polynomial time (via `enc`) to a problem in
`Σ₂ encBits` by clocked deterministic replay of its verifier machine. -/
private theorem exists_SigmaP_two_encBits_of_mem {A : Set α} (hA : A ∈ SigmaP 2 enc) :
    ∃ B : Set (List Bool), B ∈ SigmaP 2 encBits ∧ PolyTimeReducible enc encBits A B := by
  obtain ⟨ps, V, hlen, hV, hA_spec⟩ := hA
  obtain ⟨p₁, p₂, rfl⟩ := List.length_eq_two.1 hlen
  obtain ⟨V_bits, hV_bits, hV_agree⟩ := ComputableInPolyTime.exists_pair_bool_extension hV
  let B : Set (List Bool) :=
    {w | ∃ u : List Bool, u.length = p₁.eval w.length ∧
      ∀ v : List Bool, v.length = p₂.eval w.length → V_bits (w, u ++ v) = true}
  have hB : B ∈ SigmaP 2 encBits := by
    refine ⟨[p₁, p₂], V_bits, rfl, hV_bits, fun w => ?_⟩
    simp only [B, Set.mem_ofPred_eq, List.map_cons, List.map_nil, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil, encBits_apply]
  refine ⟨B, hB, enc, ComputableInPolyTime.of_eq fun _ => rfl, fun a => ?_⟩
  rw [hA_spec a]
  simp only [B, Set.mem_ofPred_eq, List.map_cons, List.map_nil, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
    forall_congr' fun _ => ?_
  rw [hV_agree]

/-! ### Headline Chakaravarthy–Roy theorems -/

/-- **Chakaravarthy–Roy collapse (`SAT ∈ P/poly ⇒ Σ₂ ⊆ O₂P`)** [ChakaravarthyRoy2006]:
if `SAT` has polynomial-size circuits, then `Σ₂ ⊆ O₂P` for every instance encoding `enc`. -/
theorem SigmaP_two_subset_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) (enc : α ↪ List Bool) :
    SigmaP 2 enc ⊆ O2P enc := by
  intro A hA
  obtain ⟨B, hB, hred⟩ := exists_SigmaP_two_encBits_of_mem hA
  exact hred.mem_O2P (SigmaP_two_encBits_subset_O2P_of_SAT hSAT hB)

/-- **Chakaravarthy–Roy collapse (`SAT ∈ P/poly ⇒ PH = O₂P`)** [ChakaravarthyRoy2006]:
if `SAT` has polynomial-size circuits, then `PH = O₂P` for every instance encoding `enc`. -/
theorem PH_eq_O2P_of_SAT (hSAT : SAT ∈ PPolyOn encCNF) : PH enc = O2P enc := by
  rw [PH_eq_SigmaP_two_of_SAT hSAT]
  exact Set.Subset.antisymm (SigmaP_two_subset_O2P_of_SAT hSAT enc)
    (O2P_subset_S2P.trans S2P_subset_SigmaP_two)

/-- **Chakaravarthy–Roy exact biconditional (`NP ⊆ P/poly ↔ PH = O₂P`)** [ChakaravarthyRoy2006]:
`NP encBits ⊆ PPolyOn encBits` holds if and only if the polynomial hierarchy collapses to
oblivious symmetric alternation `O₂P`. -/
theorem NP_subset_PPolyOn_iff_PH_eq_O2P :
    NP encBits ⊆ PPolyOn encBits ↔ PH encBits = O2P encBits := by
  constructor
  · intro hNP
    exact PH_eq_O2P_of_SAT (NP_subset_PPolyOn_iff_SAT.1 hNP)
  · intro hPH
    have hNP_PH : NP encBits ⊆ PH encBits := by
      rw [← SigmaP_one]
      exact SigmaP_subset_PH 1
    exact (hPH ▸ hNP_PH).trans O2P_subset_PPolyOn

/-- **Chakaravarthy–Roy `SAT` biconditional (`SAT ∈ P/poly ↔ SAT ∈ O₂P`)** [ChakaravarthyRoy2006]:
`SAT` has polynomial-size circuits if and only if `SAT` lies in `O₂P`. -/
theorem SAT_mem_PPolyOn_iff_SAT_mem_O2P :
    SAT ∈ PPolyOn encCNF ↔ SAT ∈ O2P encCNF := by
  constructor
  · intro hSAT
    rw [← PH_eq_O2P_of_SAT hSAT]
    exact SigmaP_subset_PH 1 (SigmaP_one (enc := encCNF) ▸ SAT.mem_NP)
  · exact fun h => O2P_subset_PPolyOn h

end Cslib.Complexity
