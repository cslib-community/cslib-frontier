/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.Programs

/-! # Deferring an almost-commuting measurement

A closed program `Y : ProbOracleComp (ClosedPorts V) α` runs on the register `ClosedDev V Ref` of
its wires, next to a reference. Let `M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ` be a
projective measurement (`IsProjectiveMeas`). This file bounds what it costs to move `M` from the
start of the program to its end, when `M` almost commutes with the program's steps. It knows
nothing about oracles: the steps are those of `CslibFrontier.Crypto.Protocols.UC.Quantum.PureState`,
and the semantics is through the histories `h` of `Y`, their Kraus operators `K_h`
(`placedKraus`, next to the reference) and their weights.

For a vector `φ`, a history `h` and an outcome `ξ`, measuring first gives
`a_{h,ξ} = K_h (M ξ φ)` (`measureFirst`), and measuring last gives `b_{h,ξ} = M ξ (K_h φ)`
(`measureLast`). The swap functional is `Σ_h weight h Σ_ξ ‖a_{h,ξ} - b_{h,ξ}‖²` (`swapMass`).

**The predicate.** `AlmostCommuting M c q Y`: along every branch, `Y`'s samples, measurements and
gates commute with every `M ξ`, except at most `q` *costly* gates `G`, each with
`Σ_ξ ‖[G, M ξ] φ‖² ≤ c² ‖φ‖²` for every `φ`. A classical read of an oracle is a costly gate
followed by a commuting measurement and a commuting reset, so it needs no constructor of its own.

**The bound** (`AlmostCommuting.sqrt_swapMass_le`): `√(swapMass M Y φ) ≤ q c ‖φ‖` for every `φ`.
The proof is a forward induction on the predicate that never matches histories across steps. It
carries the functional `swapGap M Y u v = Σ_h weight h Σ_ξ ‖K_h u_ξ - M ξ (K_h v)‖²` of a family
`u` and a vector `v` (so `swapMass M Y φ = swapGap M Y (M · φ) φ`), and the invariant
(`SwapBound`)
`√(swapGap M Y u v) ≤ √(Σ_ξ ‖u_ξ - M ξ v‖²) + q |c| ‖v‖`.
A step `S` with continuation `Y'` has the recursion `[K' S, M] = K' [S, M] + [K', M] S`: a
commuting step splits the functional over its outcomes and keeps the bound by Minkowski's inequality
over the outcomes and Kraus completeness; a costly gate adds `|c| ‖v‖` by Minkowski's inequality
over `ξ`. Minkowski's inequality is never used over the positions of the steps in a history, which
branch.

**The consequences.** The total masses of the two orders agree with `‖φ‖²`
(`massFirst_one`, `massLast_one`). So the gaps `‖a‖² - ‖b‖²` sum to zero, and with
`|‖a‖² - ‖b‖²| ≤ ‖a - b‖ (‖a‖ + ‖b‖)` and Cauchy–Schwarz their weighted `ℓ¹` norm is at most
`2 q c ‖φ‖²` (`AlmostCommuting.sum_abs_sub_le`). For a score `f` with values in `[0, 1]` the two
orders differ by at most half of that, `q c ‖φ‖²` (`AlmostCommuting.abs_massFirst_sub_massLast_le`).

**The runs.** Measuring first is `Σ_ξ histMass Y (M ξ φ)`, the path functional of `Y` from the
post-measurement vectors (`massFirst_eq_sum_histMass`). Measuring last, with a score that does
not look at `ξ`, is the path functional of `Y` from `φ` (`massLast_const`), hence the expected
score of the run `runWith (closedHandler V) Y` from a unit vector
(`massLast_const_eq_sum_runWith`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.IsProjectiveMeas`: projective measurements.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.placedKraus`: the Kraus operator of a history,
  next to the reference.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.measureFirst`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.measureLast`: the vectors of the two orders.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.swapMass`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.swapGap`: the swap functional, and its
  generalization that the induction carries.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massFirst`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massLast`: the scored masses of the two orders.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting`: programs whose steps commute
  with `M`, except at most `q` costly gates.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.SwapBound`: the induction invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting.swapBound`: the invariant holds.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting.swapMass_le`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting.sqrt_swapMass_le`: the swap
  bound `√(swapMass M Y φ) ≤ q c ‖φ‖`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massFirst_one`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massLast_one`: both orders have total mass `‖φ‖²`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting.sum_abs_sub_le`: the `ℓ¹` form.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.AlmostCommuting.abs_massFirst_sub_massLast_le`:
  the event form.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massFirst_eq_sum_histMass`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.massLast_const_eq_sum_runWith`: the link to the
  path functional and to the runs.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.IsProjectiveMeas.sum_norm_sq_commutator_le`: an
  operator of norm at most `a` is costly with `c = 2 a`.
* `Cslib.Crypto.Protocols.UC.Quantum.Extraction.isProjectiveMeas_placedOutcome`,
  `Cslib.Crypto.Protocols.UC.Quantum.Extraction.commute_placedOutcome`: computational-basis
  measurements of wires are projective and commute.

## References

* [J. Don, S. Fehr, C. Majenz, C. Schaffner, *Online-Extractability in the Quantum
  Random-Oracle Model*][DonFehrMajenzSchaffner2022]: moving a measurement that almost commutes
  with the queries to the end of the run. The forward induction over the histories of a closed
  program, which never matches histories across steps, is original.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Extraction

open Cslib.Quantum Cslib.Quantum.PurifiedOracle Cslib.Crypto.Protocols.UC.Quantum.FreshPair
  Matrix Finset
open scoped Kronecker

/-! ### Projective measurements -/

section Projective

variable {ι Ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype Ξ]

/-- **A projective measurement** with outcomes `Ξ` on the space indexed by `ι`: Hermitian,
idempotent and pairwise orthogonal projectors that sum to `1`. -/
structure IsProjectiveMeas (M : Ξ → Matrix ι ι ℂ) : Prop where
  isHermitian : ∀ ξ, (M ξ).IsHermitian
  mul_self : ∀ ξ, M ξ * M ξ = M ξ
  mul_of_ne : ∀ ξ ξ', ξ ≠ ξ' → M ξ * M ξ' = 0
  sum_eq_one : ∑ ξ, M ξ = 1

namespace IsProjectiveMeas

variable {M : Ξ → Matrix ι ι ℂ}

/-- The outcome projectors of a projective measurement split the squared norm. -/
theorem sum_norm_sq (hM : IsProjectiveMeas M) (φ : EuclideanSpace ℂ ι) :
    ∑ ξ, ‖(M ξ).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 :=
  sum_norm_sq_of_kraus M (by
    simp only [fun ξ => (hM.isHermitian ξ).eq, hM.mul_self]
    exact hM.sum_eq_one) φ

/-- **The commutator with a projective measurement**: an operator `A` of norm at most `a` has
`Σ_ξ ‖[A, M ξ] φ‖² ≤ (2 a)² ‖φ‖²`. So every gate is costly with `c = 2`. -/
theorem sum_norm_sq_commutator_le (hM : IsProjectiveMeas M) {A : Matrix ι ι ℂ} {a : ℝ}
    (hA : ∀ φ : EuclideanSpace ℂ ι, ‖A.toEuclideanLin φ‖ ≤ a * ‖φ‖) (φ : EuclideanSpace ℂ ι) :
    ∑ ξ, ‖(A * M ξ - M ξ * A).toEuclideanLin φ‖ ^ 2 ≤ (2 * a) ^ 2 * ‖φ‖ ^ 2 := by
  have hsq : ∀ ψ : EuclideanSpace ℂ ι, ‖A.toEuclideanLin ψ‖ ^ 2 ≤ a ^ 2 * ‖ψ‖ ^ 2 := fun ψ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA ψ) 2
  have h1 : ∀ ξ, ‖(A * M ξ - M ξ * A).toEuclideanLin φ‖ ^ 2 ≤
      2 * ‖A.toEuclideanLin ((M ξ).toEuclideanLin φ)‖ ^ 2 +
        2 * ‖(M ξ).toEuclideanLin (A.toEuclideanLin φ)‖ ^ 2 := by
    intro ξ
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (A.toEuclideanLin ((M ξ).toEuclideanLin φ))
        ((M ξ).toEuclideanLin (A.toEuclideanLin φ))) 2
    nlinarith [sq_nonneg (‖A.toEuclideanLin ((M ξ).toEuclideanLin φ)‖ -
      ‖(M ξ).toEuclideanLin (A.toEuclideanLin φ)‖)]
  have h2 : ∑ ξ, ‖A.toEuclideanLin ((M ξ).toEuclideanLin φ)‖ ^ 2 ≤ a ^ 2 * ‖φ‖ ^ 2 := by
    rw [← hM.sum_norm_sq φ, Finset.mul_sum]
    exact Finset.sum_le_sum fun ξ _ => hsq _
  calc ∑ ξ, ‖(A * M ξ - M ξ * A).toEuclideanLin φ‖ ^ 2
      ≤ ∑ ξ, (2 * ‖A.toEuclideanLin ((M ξ).toEuclideanLin φ)‖ ^ 2 +
          2 * ‖(M ξ).toEuclideanLin (A.toEuclideanLin φ)‖ ^ 2) :=
        Finset.sum_le_sum fun ξ _ => h1 ξ
    _ = 2 * ∑ ξ, ‖A.toEuclideanLin ((M ξ).toEuclideanLin φ)‖ ^ 2 +
          2 * ‖A.toEuclideanLin φ‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.sum_norm_sq]
    _ ≤ 2 * (a ^ 2 * ‖φ‖ ^ 2) + 2 * (a ^ 2 * ‖φ‖ ^ 2) := by linarith [hsq φ]
    _ = (2 * a) ^ 2 * ‖φ‖ ^ 2 := by ring

end IsProjectiveMeas

end Projective

/-! ### Computational-basis measurements of wires -/

section Placed

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A placed outcome projector is the outcome projector of the wires read off the register. -/
theorem placedOutcome_eq {k : ℕ} (w : Fin k ↪ V) (x : Fin k → Bool) :
    placedOutcome Ref w x = outcomeProjection
      ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘ Prod.fst) x := by
  rw [placedOutcome, outcomeProjection_comp_fst]

/-- **A computational-basis measurement of wires is projective.** -/
theorem isProjectiveMeas_placedOutcome {k : ℕ} (w : Fin k ↪ V) :
    IsProjectiveMeas (placedOutcome Ref w) where
  isHermitian x := by
    rw [placedOutcome_eq]
    exact outcomeProjection_conjTranspose _ _
  mul_self x := by
    rw [placedOutcome_eq]
    exact outcomeProjection_mul_self _ _
  mul_of_ne x y hxy := by
    rw [placedOutcome_eq, placedOutcome_eq, outcomeProjection_eq_diagonal,
      outcomeProjection_eq_diagonal, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext i
    by_cases h : ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘
        Prod.fst) i = x
    · have h' : ¬ ((fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) ∘
          Prod.fst) i = y := fun h' => hxy (h.symm.trans h')
      rw [ite_eq_left h, ite_eq_right h', mul_zero]
    · rw [ite_eq_right h, zero_mul]
  sum_eq_one := by
    simp only [placedOutcome_eq]
    exact sum_outcomeProjection _

/-- **Computational-basis measurements of wires commute**, on any wires. -/
theorem commute_placedOutcome {k l : ℕ} (w : Fin k ↪ V) (w' : Fin l ↪ V) (x : Fin k → Bool)
    (y : Fin l → Bool) : Commute (placedOutcome Ref w x) (placedOutcome Ref w' y) := by
  rw [placedOutcome_eq, placedOutcome_eq, outcomeProjection_eq_diagonal,
    outcomeProjection_eq_diagonal]
  change _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  ring

/-- A unitary placed on a closed program's register preserves norms. -/
theorem norm_placedGate {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ‖(placedGate Ref w U).toEuclideanLin u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_placedGate w U u)

end Placed

/-! ### Real inequalities -/

section Real

/-- Minkowski's inequality in `ℓ²`. -/
theorem sqrt_sum_add_sq_le {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    √(∑ i, (f i + g i) ^ 2) ≤ √(∑ i, f i ^ 2) + √(∑ i, g i ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ ι) (WithLp.toLp 2 g)
  rw [← WithLp.toLp_add, norm_toLp_real, norm_toLp_real, norm_toLp_real] at h
  simpa only [Pi.add_apply] using h

/-- Minkowski's inequality in `ℓ²` of a normed group. -/
private theorem sqrt_sum_norm_add_sq_le {ι E : Type} [Fintype ι] [SeminormedAddCommGroup E]
    (x y : ι → E) :
    √(∑ i, ‖x i + y i‖ ^ 2) ≤ √(∑ i, ‖x i‖ ^ 2) + √(∑ i, ‖y i‖ ^ 2) :=
  (Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)).trans
    (sqrt_sum_add_sq_le (fun i => ‖x i‖) fun i => ‖y i‖)

/-- `|‖a‖² - ‖b‖²| ≤ ‖a - b‖ (‖a‖ + ‖b‖)`. -/
private theorem abs_norm_sq_sub_norm_sq_le {E : Type} [SeminormedAddCommGroup E] (a b : E) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

/-- **The `ℓ¹` distance of two families of equal total mass**: if `Σ w ‖a‖² = Σ w ‖b‖² = S` and
`√(Σ w ‖a - b‖²) ≤ D`, then `Σ w |‖a‖² - ‖b‖²| ≤ 2 D √S`, by Cauchy–Schwarz. -/
private theorem sum_mul_abs_sq_sub_sq_le {ι E : Type} [Fintype ι] [SeminormedAddCommGroup E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ι → E) {S D : ℝ}
    (hD : √(∑ i, w i * ‖a i - b i‖ ^ 2) ≤ D) (ha : ∑ i, w i * ‖a i‖ ^ 2 = S)
    (hb : ∑ i, w i * ‖b i‖ ^ 2 = S) :
    ∑ i, w i * |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤ 2 * D * √S := by
  have hD0 : 0 ≤ D := (Real.sqrt_nonneg _).trans hD
  have hsq : ∀ (i : ι) (t : ℝ), (√(w i) * t) ^ 2 = w i * t ^ 2 := fun i t => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  calc ∑ i, w i * |‖a i‖ ^ 2 - ‖b i‖ ^ 2|
      ≤ ∑ i, (√(w i) * ‖a i - b i‖) * (√(w i) * (‖a i‖ + ‖b i‖)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]
        exact mul_le_mul_of_nonneg_left (abs_norm_sq_sub_norm_sq_le _ _) (hw i)
    _ ≤ √(∑ i, (√(w i) * ‖a i - b i‖) ^ 2) * √(∑ i, (√(w i) * (‖a i‖ + ‖b i‖)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ D * √(4 * S) := by
        refine mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hD0
        · simpa only [hsq] using hD
        · calc ∑ i, (√(w i) * (‖a i‖ + ‖b i‖)) ^ 2
              = ∑ i, w i * (‖a i‖ + ‖b i‖) ^ 2 := by simp only [hsq]
            _ ≤ ∑ i, (2 * (w i * ‖a i‖ ^ 2) + 2 * (w i * ‖b i‖ ^ 2)) :=
                Finset.sum_le_sum fun i _ => by
                  nlinarith [mul_nonneg (hw i) (sq_nonneg (‖a i‖ - ‖b i‖))]
            _ = 4 * S := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
                ring
    _ = 2 * D * √S := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-- **A score in `[0, 1]` against two families of equal total mass**: the scored masses differ by
at most half the `ℓ¹` distance. -/
private theorem abs_sum_mul_sub_le {ι : Type} [Fintype ι] (w f x y : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hxy : ∑ i, w i * x i = ∑ i, w i * y i) :
    |∑ i, w i * (f i * x i) - ∑ i, w i * (f i * y i)| ≤ (∑ i, w i * |x i - y i|) / 2 := by
  have h2 : ∑ i, w i * (f i * x i) - ∑ i, w i * (f i * y i) =
      ∑ i, w i * ((f i - 1 / 2) * (x i - y i)) +
        1 / 2 * (∑ i, w i * x i - ∑ i, w i * y i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hxy, sub_self, mul_zero, add_zero, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hw i)]
  have hf : |f i - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hf0 i], by linarith [hf1 i]⟩
  nlinarith [mul_nonneg (mul_nonneg (hw i) (abs_nonneg (x i - y i))) (sub_nonneg.2 hf)]

end Real

/-! ### The functionals of the two orders -/

section Functionals

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {Ξ : Type} [Fintype Ξ]
  {α : Type}

omit [Fintype Ref] in
variable (Ref) in
/-- The Kraus operator of a history, next to the reference: `K_h ⊗ 1`. -/
@[expose] noncomputable def placedKraus (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)

omit [Fintype Ref] in
theorem placedKraus_pure (a : α) :
    placedKraus Ref (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () = 1 := by
  change History.kraus (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) () ⊗ₖ
    (1 : Matrix Ref Ref ℂ) = 1
  rw [History.kraus_pure, one_kronecker_one]

omit [Fintype Ref] in
theorem placedKraus_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (i : Fin (k + 1)) (h : History (cont i)) :
    placedKraus Ref (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α)
      ⟨i, h⟩ = placedKraus Ref (cont i) h :=
  rfl

theorem placedKraus_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : History (cont ())) :
    placedKraus Ref (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h = placedKraus Ref (cont ()) h * placedGate Ref w U := by
  change History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) h ⊗ₖ (1 : Matrix Ref Ref ℂ) =
    History.kraus (cont ()) h ⊗ₖ (1 : Matrix Ref Ref ℂ) * placedGate Ref w U
  rw [History.kraus_unitary, placedGate, ← mul_kronecker_mul, Matrix.mul_one]

theorem placedKraus_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α) (x : Fin k → Bool)
    (h : History (cont x)) :
    placedKraus Ref (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ =
      placedKraus Ref (cont x) h * placedOutcome Ref w x := by
  change History.kraus (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) ⟨x, h⟩ ⊗ₖ (1 : Matrix Ref Ref ℂ) =
    History.kraus (cont x) h ⊗ₖ (1 : Matrix Ref Ref ℂ) * placedOutcome Ref w x
  rw [History.kraus_measure, placedOutcome, ← mul_kronecker_mul, Matrix.mul_one]

/-- **Measure first**: `a_{h,ξ} = K_h (M ξ φ)`. -/
@[expose] noncomputable def measureFirst (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) (ξ : Ξ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : EuclideanSpace ℂ (ClosedDev V Ref) :=
  (placedKraus Ref Y h).toEuclideanLin ((M ξ).toEuclideanLin φ)

/-- **Measure last**: `b_{h,ξ} = M ξ (K_h φ)`. -/
@[expose] noncomputable def measureLast (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (h : History Y) (ξ : Ξ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : EuclideanSpace ℂ (ClosedDev V Ref) :=
  (M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin φ)

/-- **The swap functional**: `Σ_h weight h Σ_ξ ‖K_h M ξ φ - M ξ K_h φ‖²`, the weighted squared
norm of the commutators `[K_h, M ξ] φ`. -/
@[expose] noncomputable def swapMass (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, ‖measureFirst M Y h ξ φ - measureLast M Y h ξ φ‖ ^ 2

/-- **The scored mass of measuring first**: `Σ_h weight h Σ_ξ f (output h) ξ ‖K_h M ξ φ‖²`. -/
@[expose] noncomputable def massFirst (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, f (History.output Y h) ξ * ‖measureFirst M Y h ξ φ‖ ^ 2

/-- **The scored mass of measuring last**: `Σ_h weight h Σ_ξ f (output h) ξ ‖M ξ K_h φ‖²`. -/
@[expose] noncomputable def massLast (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (φ : EuclideanSpace ℂ (ClosedDev V Ref))
    (f : α → Ξ → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, f (History.output Y h) ξ * ‖measureLast M Y h ξ φ‖ ^ 2

/-- **The functional the induction carries**: `Σ_h weight h Σ_ξ ‖K_h u_ξ - M ξ K_h v‖²`, for a
family `u` and a vector `v`. At `u = (M · φ)`, `v = φ` it is the swap functional
(`swapMass_eq_swapGap`). -/
@[expose] noncomputable def swapGap (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (Y : ProbOracleComp (ClosedPorts V) α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) : ℝ :=
  ∑ h : History Y, History.weight Y h *
    ∑ ξ, ‖(placedKraus Ref Y h).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedKraus Ref Y h).toEuclideanLin v)‖ ^ 2

variable {M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}

theorem swapMass_eq_swapGap (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapMass M Y φ = swapGap M Y (fun ξ => (M ξ).toEuclideanLin φ) φ :=
  rfl

theorem swapGap_nonneg (Y : ProbOracleComp (ClosedPorts V) α)
    (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    0 ≤ swapGap M Y u v :=
  Finset.sum_nonneg fun h _ => mul_nonneg (History.weight_nonneg Y h)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! #### The step equations of `swapGap` -/

theorem swapGap_pure (a : α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) u v =
      ∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2 := by
  rw [swapGap, History.sum_pure, History.weight_pure, one_mul, placedKraus_pure]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

theorem swapGap_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) u v =
      ∑ i, ((k : ℝ) + 1)⁻¹ * swapGap M (cont i) u v := by
  rw [swapGap, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [swapGap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_sample, placedKraus_sample, mul_assoc]

theorem swapGap_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref))
    (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u v =
      swapGap M (cont ()) (fun ξ => (placedGate Ref w U).toEuclideanLin (u ξ))
        ((placedGate Ref w U).toEuclideanLin v) := by
  rw [swapGap, History.sum_unitary, swapGap]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_unitary, placedKraus_unitary]
  simp only [toEuclideanLin_mul_apply]

theorem swapGap_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapGap M (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u v =
      ∑ x, swapGap M (cont x) (fun ξ => (placedOutcome Ref w x).toEuclideanLin (u ξ))
        ((placedOutcome Ref w x).toEuclideanLin v) := by
  rw [swapGap, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [swapGap]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.weight_measure, placedKraus_measure]
  simp only [toEuclideanLin_mul_apply]

/-! #### Total masses -/

/-- **Measuring first has total mass `‖φ‖²`**, by `Σ_ξ M ξ = 1` and Kraus completeness. -/
theorem sum_norm_sq_measureFirst (hM : IsProjectiveMeas M) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, ‖measureFirst M Y h ξ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [measureFirst, Finset.mul_sum]
  rw [Finset.sum_comm, ← hM.sum_norm_sq φ]
  exact Finset.sum_congr rfl fun ξ _ => History.sum_weight_mul_norm_sq Y _

/-- **Measuring last has total mass `‖φ‖²`**, by Kraus completeness and `Σ_ξ M ξ = 1`. -/
theorem sum_norm_sq_measureLast (hM : IsProjectiveMeas M) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, ‖measureLast M Y h ξ φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [measureLast, hM.sum_norm_sq]
  exact History.sum_weight_mul_norm_sq Y φ

theorem massFirst_one (hM : IsProjectiveMeas M) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : massFirst M Y φ (fun _ _ => 1) = ‖φ‖ ^ 2 := by
  simp only [massFirst, one_mul]
  exact sum_norm_sq_measureFirst hM Y φ

theorem massLast_one (hM : IsProjectiveMeas M) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) : massLast M Y φ (fun _ _ => 1) = ‖φ‖ ^ 2 := by
  simp only [massLast, one_mul]
  exact sum_norm_sq_measureLast hM Y φ

/-! #### The runs -/

/-- **Measuring first is the path functional from the post-measurement vectors.** -/
theorem massFirst_eq_sum_histMass (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → Ξ → ℝ) :
    massFirst M Y φ f = ∑ ξ, histMass Y ((M ξ).toEuclideanLin φ) fun a => f a ξ := by
  simp only [massFirst, measureFirst, histMass, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun ξ _ =>
    Finset.sum_congr rfl fun h _ => ?_)
  rw [placedKraus]
  ring

/-- **Measuring last, with a score blind to the outcome, is the path functional of the
program.** -/
theorem massLast_const (hM : IsProjectiveMeas M) (Y : ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (f : α → ℝ) :
    massLast M Y φ (fun a _ => f a) = histMass Y φ f := by
  simp only [massLast, measureLast, histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, hM.sum_norm_sq, placedKraus]
  ring

/-- **Measuring last, with a score blind to the outcome, is the expected score of the run** from
a unit vector. -/
theorem massLast_const_eq_sum_runWith [Fintype α] (hM : IsProjectiveMeas M)
    (Y : ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (hψ : ‖ψ‖ = 1) (f : α → ℝ) :
    massLast M Y ψ (fun a _ => f a) = ∑ b, f b *
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  rw [massLast_const hM, histMass_eq_sum_runWith]

end Functionals

/-! ### Almost-commuting programs -/

section AlmostCommuting

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {Ξ : Type} [Fintype Ξ]
  {α : Type}

/-- `AlmostCommuting M c q Y`: along every branch of the closed program `Y`, every sample,
measurement and gate commutes with every outcome of `M`, except at most `q` *costly* gates `G`,
each with `Σ_ξ ‖[G, M ξ] φ‖² ≤ c² ‖φ‖²` for every vector `φ` of the register and the reference.
The commuting steps are free.

A classical read of an oracle is a costly gate followed by a commuting measurement and a commuting
reset, so it needs no constructor of its own. -/
inductive AlmostCommuting (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) (c : ℝ) :
    ℕ → ProbOracleComp (ClosedPorts V) α → Prop
  /-- A returned value. -/
  | pure {q : ℕ} (a : α) : AlmostCommuting M c q (PFunctor.FreeM.pure a)
  /-- At most `q` costly gates are at most `q'`, for `q ≤ q'`. -/
  | mono {q q' : ℕ} {Y : ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : AlmostCommuting M c q Y) : AlmostCommuting M c q' Y
  /-- A uniform sample. -/
  | sample {q : ℕ} (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, AlmostCommuting M c q (cont i)) :
      AlmostCommuting M c q (PFunctor.FreeM.liftBind (Sum.inl k) cont)
  /-- A measurement of the wires `w` whose outcomes commute with `M`. -/
  | measure {q k : ℕ} (w : Fin k ↪ V) (hw : ∀ x ξ, Commute (placedOutcome Ref w x) (M ξ))
      (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, AlmostCommuting M c q (cont x)) :
      AlmostCommuting M c q (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont)
  /-- A gate that commutes with `M`. -/
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k) (hU : ∀ ξ, Commute (placedGate Ref w U) (M ξ))
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : AlmostCommuting M c q (cont ())) :
      AlmostCommuting M c q
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)
  /-- A costly gate, of cost 1. -/
  | costly {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (hU : ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref),
        ∑ ξ, ‖(placedGate Ref w U * M ξ - M ξ * placedGate Ref w U).toEuclideanLin φ‖ ^ 2 ≤
          c ^ 2 * ‖φ‖ ^ 2)
      (cont : Unit → ProbOracleComp (ClosedPorts V) α) (h : AlmostCommuting M c q (cont ())) :
      AlmostCommuting M c (q + 1)
        (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont)

/-- **The invariant of the forward induction**: for every family `u` and vector `v`,
`√(swapGap M Y u v) ≤ √(Σ_ξ ‖u_ξ - M ξ v‖²) + q |c| ‖v‖`. -/
@[expose] def SwapBound (M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ) (c : ℝ) (q : ℕ)
    (Y : ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ (u : Ξ → EuclideanSpace ℂ (ClosedDev V Ref)) (v : EuclideanSpace ℂ (ClosedDev V Ref)),
    √(swapGap M Y u v) ≤ √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖

variable {M : Ξ → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} {c : ℝ}

private theorem swapBound_pure {q : ℕ} (a : α) :
    SwapBound M c q (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) := by
  intro u v
  rw [swapGap_pure]
  have : 0 ≤ (q : ℝ) * |c| * ‖v‖ := by positivity
  linarith

private theorem swapBound_mono {q q' : ℕ} (hq : q ≤ q') {Y : ProbOracleComp (ClosedPorts V) α}
    (h : SwapBound M c q Y) : SwapBound M c q' Y := fun u v =>
  (h u v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 hq) (abs_nonneg c)) (norm_nonneg v)))

private theorem swapBound_sample {q : ℕ} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α) (ih : ∀ i, SwapBound M c q (cont i)) :
    SwapBound M c q (PFunctor.FreeM.liftBind (Sum.inl k) cont) := by
  intro u v
  have hR : 0 ≤ √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖ := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_le_left hR, swapGap_sample]
  calc ∑ i, ((k : ℝ) + 1)⁻¹ * swapGap M (cont i) u v
      ≤ ∑ _i : Fin (k + 1), ((k : ℝ) + 1)⁻¹ *
          (√(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_left hR).1 (ih i u v)) (inv_nonneg.2 hk.le)
    _ = (√(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ hk.ne', one_mul]

/-- **A step that commutes with `M`**: an instrument `G r` that splits the functional over its
outcomes keeps the bound, by Minkowski's inequality over the outcomes. -/
private theorem swapBound_of_split {q : ℕ} {R : Type} [Fintype R]
    (G : R → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (hG : ∀ x : EuclideanSpace ℂ (ClosedDev V Ref), ∑ r, ‖(G r).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2)
    (hGM : ∀ r ξ, Commute (G r) (M ξ)) {Y : ProbOracleComp (ClosedPorts V) α}
    {Y' : R → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ u v, swapGap M Y u v = ∑ r, swapGap M (Y' r)
      (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v))
    (ih : ∀ r, SwapBound M c q (Y' r)) : SwapBound M c q Y := by
  intro u v
  have he : ∀ r ξ, (G r).toEuclideanLin (u ξ) - (M ξ).toEuclideanLin ((G r).toEuclideanLin v) =
      (G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v) := fun r ξ => by
    rw [map_sub, toEuclideanLin_comm_apply (hGM r ξ)]
  have hstep : ∀ r, swapGap M (Y' r) (fun ξ => (G r).toEuclideanLin (u ξ))
      ((G r).toEuclideanLin v) ≤
      (√(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) +
        q * |c| * ‖(G r).toEuclideanLin v‖) ^ 2 := by
    intro r
    have h := ih r (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v)
    simp only [he] at h
    exact (Real.sqrt_le_left (by positivity)).1 h
  have hA : ∑ r, √(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) ^ 2 =
      ∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun r _ => Real.sq_sqrt (Finset.sum_nonneg fun ξ _ =>
      sq_nonneg ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖), Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ => hG _
  have hB : ∑ r, ((q : ℝ) * |c| * ‖(G r).toEuclideanLin v‖) ^ 2 = ((q : ℝ) * |c| * ‖v‖) ^ 2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, hG]
  rw [hY]
  calc √(∑ r, swapGap M (Y' r) (fun ξ => (G r).toEuclideanLin (u ξ)) ((G r).toEuclideanLin v))
      ≤ √(∑ r, (√(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) +
          q * |c| * ‖(G r).toEuclideanLin v‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => hstep r)
    _ ≤ √(∑ r, √(∑ ξ, ‖(G r).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v)‖ ^ 2) ^ 2) +
          √(∑ r, ((q : ℝ) * |c| * ‖(G r).toEuclideanLin v‖) ^ 2) :=
        sqrt_sum_add_sq_le _ _
    _ = √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + q * |c| * ‖v‖ := by
        rw [hA, hB, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ q * |c| * ‖v‖)]

/-- **A costly gate** adds `|c| ‖v‖`: `G u_ξ - M ξ G v = G (u_ξ - M ξ v) + [G, M ξ] v`, and
Minkowski's inequality over `ξ`. -/
private theorem swapBound_costly {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (hU : ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref),
      ∑ ξ, ‖(placedGate Ref w U * M ξ - M ξ * placedGate Ref w U).toEuclideanLin φ‖ ^ 2 ≤
        c ^ 2 * ‖φ‖ ^ 2)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (ih : SwapBound M c q (cont ())) :
    SwapBound M c (q + 1)
      (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont) := by
  intro u v
  rw [swapGap_unitary]
  refine (ih _ _).trans ?_
  have hsplit : ∀ ξ, (placedGate Ref w U).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedGate Ref w U).toEuclideanLin v) =
      (placedGate Ref w U).toEuclideanLin (u ξ - (M ξ).toEuclideanLin v) +
        (placedGate Ref w U * M ξ - M ξ * placedGate Ref w U).toEuclideanLin v := fun ξ => by
    rw [map_sub, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    abel
  have h1 : √(∑ ξ, ‖(placedGate Ref w U).toEuclideanLin (u ξ) -
      (M ξ).toEuclideanLin ((placedGate Ref w U).toEuclideanLin v)‖ ^ 2) ≤
      √(∑ ξ, ‖u ξ - (M ξ).toEuclideanLin v‖ ^ 2) + |c| * ‖v‖ := by
    simp only [hsplit]
    refine (sqrt_sum_norm_add_sq_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · congr 1
      exact Finset.sum_congr rfl fun ξ _ => norm_sq_placedGate w U _
    · rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ |c| * ‖v‖), mul_pow, sq_abs]
      exact hU v
  rw [norm_placedGate]
  push_cast
  have e : ((q : ℝ) + 1) * |c| * ‖v‖ = q * |c| * ‖v‖ + |c| * ‖v‖ := by ring
  rw [e]
  linarith

/-- **The invariant holds for every almost-commuting program.** -/
theorem AlmostCommuting.swapBound {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) : SwapBound M c q Y := by
  induction h with
  | pure a => exact swapBound_pure a
  | mono hq _ ih => exact swapBound_mono hq ih
  | sample k cont _ ih => exact swapBound_sample k cont ih
  | measure w hw cont _ ih =>
    exact swapBound_of_split (placedOutcome Ref w) (sum_norm_sq_placedOutcome w) hw
      (fun u v => swapGap_measure w cont u v) ih
  | same w U hU cont _ ih =>
    refine swapBound_of_split (fun _ : Unit => placedGate Ref w U)
      (fun x => by rw [Fintype.sum_unique, norm_sq_placedGate]) (fun _ => hU)
      (Y' := fun _ => cont ()) (fun u v => ?_) fun _ => ih
    rw [swapGap_unitary, Fintype.sum_unique]
  | costly w U hU cont _ ih => exact swapBound_costly w U hU cont ih

/-- **The swap bound**, squared: `swapMass M Y φ ≤ (q c)² ‖φ‖²` for every vector `φ`. -/
theorem AlmostCommuting.swapMass_le {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    swapMass M Y φ ≤ (q * c) ^ 2 * ‖φ‖ ^ 2 := by
  have h1 := h.swapBound (fun ξ => (M ξ).toEuclideanLin φ) φ
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, Real.sqrt_zero, zero_add] at h1
  rw [swapMass_eq_swapGap]
  calc swapGap M Y (fun ξ => (M ξ).toEuclideanLin φ) φ ≤ ((q : ℝ) * |c| * ‖φ‖) ^ 2 :=
        (Real.sqrt_le_left (by positivity)).1 h1
    _ = (q * c) ^ 2 * ‖φ‖ ^ 2 := by simp only [mul_pow, sq_abs]

/-- **The swap bound**: `√(swapMass M Y φ) ≤ q c ‖φ‖` for every vector `φ`. -/
theorem AlmostCommuting.sqrt_swapMass_le {q : ℕ} {Y : ProbOracleComp (ClosedPorts V) α}
    (h : AlmostCommuting M c q Y) (hc : 0 ≤ c) (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    √(swapMass M Y φ) ≤ q * c * ‖φ‖ := by
  rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (Nat.cast_nonneg q) hc) (norm_nonneg φ))]
  exact (h.swapMass_le φ).trans_eq (by ring)

omit [Wires V] in
/-- A double sum over histories and outcomes, weighted by the histories, as one sum over pairs. -/
private theorem sum_weight_mul_sum (Y : ProbOracleComp (ClosedPorts V) α)
    (g : History Y → Ξ → ℝ) :
    ∑ h : History Y, History.weight Y h * ∑ ξ, g h ξ =
      ∑ p : History Y × Ξ, History.weight Y p.1 * g p.1 p.2 := by
  simp only [Finset.mul_sum]
  exact (Fintype.sum_prod_type' (fun h ξ => History.weight Y h * g h ξ)).symm

/-- **The `ℓ¹` form**: `Σ_h weight h Σ_ξ |‖a_{h,ξ}‖² - ‖b_{h,ξ}‖²| ≤ 2 q c ‖φ‖²`. -/
theorem AlmostCommuting.sum_abs_sub_le (hM : IsProjectiveMeas M) {q : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : AlmostCommuting M c q Y) (hc : 0 ≤ c)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ h : History Y, History.weight Y h *
      ∑ ξ, |‖measureFirst M Y h ξ φ‖ ^ 2 - ‖measureLast M Y h ξ φ‖ ^ 2| ≤
      2 * q * c * ‖φ‖ ^ 2 := by
  have hD := h.sqrt_swapMass_le hc φ
  have ha := sum_norm_sq_measureFirst hM Y φ
  have hb := sum_norm_sq_measureLast hM Y φ
  rw [swapMass, sum_weight_mul_sum] at hD
  rw [sum_weight_mul_sum] at ha hb
  rw [sum_weight_mul_sum]
  refine (sum_mul_abs_sq_sub_sq_le (fun p : History Y × Ξ => History.weight Y p.1)
    (fun p => History.weight_nonneg Y p.1) _ _ hD ha hb).trans_eq ?_
  rw [Real.sqrt_sq (norm_nonneg φ)]
  ring

/-- **The event form**: for a score `f` with values in `[0, 1]`, measuring first and measuring last
differ by at most `q c ‖φ‖²`:
`|Σ_h weight h Σ_ξ f (output h) ξ (‖a_{h,ξ}‖² - ‖b_{h,ξ}‖²)| ≤ q c ‖φ‖²`. -/
theorem AlmostCommuting.abs_massFirst_sub_massLast_le (hM : IsProjectiveMeas M) {q : ℕ}
    {Y : ProbOracleComp (ClosedPorts V) α} (h : AlmostCommuting M c q Y) (hc : 0 ≤ c)
    (f : α → Ξ → ℝ) (hf0 : ∀ a ξ, 0 ≤ f a ξ) (hf1 : ∀ a ξ, f a ξ ≤ 1)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    |massFirst M Y φ f - massLast M Y φ f| ≤ q * c * ‖φ‖ ^ 2 := by
  have hl1 := h.sum_abs_sub_le hM hc φ
  have ha := sum_norm_sq_measureFirst hM Y φ
  have hb := sum_norm_sq_measureLast hM Y φ
  rw [sum_weight_mul_sum] at hl1 ha hb
  rw [massFirst, massLast, sum_weight_mul_sum, sum_weight_mul_sum]
  refine (abs_sum_mul_sub_le (fun p : History Y × Ξ => History.weight Y p.1)
    (fun p : History Y × Ξ => f (History.output Y p.1) p.2) _ _
    (fun p => History.weight_nonneg Y p.1) (fun p => hf0 _ _) (fun p => hf1 _ _)
    (ha.trans hb.symm)).trans ?_
  linarith

end AlmostCommuting

end Cslib.Crypto.Protocols.UC.Quantum.Extraction
