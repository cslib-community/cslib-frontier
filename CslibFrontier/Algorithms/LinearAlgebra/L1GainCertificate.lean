/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Kernel-checked `L¹` bounds on an impulse response

For a rational model `G` (`Cslib.LinearAlgebra.RatLTI`, no direct feedthrough), an output `o` and
an input `j`, `Cslib.LinearAlgebra.L1Cert.check` checks rational bounds
`lo ≤ ∫₀^∞ |h t| dt ≤ hi` on the entry `h t = (C exp (t A) B) o j` of the response kernel. The
upper bound is the peak-to-peak gain that `LTISystem.abs_zeroStateOutput_apply_le` turns into
`|y t| ≤ (|D| + hi) sup |u|`; the lower bound shows how far the upper bound is from `‖h‖₁`.

## The certificate

The impulse response is the output of the free response `z t = exp (t A) b` from `b = B eⱼ`. An
untrusted tool supplies a decay certificate (`Cslib.LinearAlgebra.DecayCert`: `P`, `α`, `γ` with
`Cᵀ C ⪯ γ P`), a gain `g ≥ 0` with `γ ≤ g²`, and grid points `tₖ` (`t₀ = 0`) with centers `cₖ`
and radii `rₖ`. As in the step-band checker (`Cslib.LinearAlgebra.StepBandCert`), the checker
proves by induction that `‖z tₖ - cₖ‖_P ≤ rₖ`, where `‖w‖_P = √(wᵀ P w)`: it starts from
`c₀ = b` and, for the step `H = tₖ₊₁ - tₖ > 0`, checks `2 (dᵀ P d + qᵀ P q) ≤ (rₖ₊₁ - rₖ)²` for
the exact Taylor sum `T`, its first omitted term `q = (H ^ K / K!) A ^ K cₖ` and `d = T - cₖ₊₁`.

On `[tₖ, tₖ₊₁]` the response is then within `g rₖ₊₁` of the Taylor polynomial
`p s = ∑_{i < K} (s / H) ^ i yᵢ`, `yᵢ = (C (H ^ i / i!) A ^ i cₖ)_o`, for `s = t - tₖ`: the
flow does not increase `‖·‖_P`, and the Taylor remainder at `s ≤ H` is at most `‖q‖_P`
(`Matrix.dotProduct_mulVec_exp_smul_sub_sum_le`). Integrating,

* `∫_{tₖ}^{tₖ₊₁} |h| ≤ ∑ᵢ |yᵢ| H / (i + 1) + H g rₖ₊₁`;
* `∫_{tₖ}^{tₖ₊₁} |h| ≤ |∑ᵢ yᵢ H / (i + 1)| + H g rₖ₊₁` when `∑ᵢ |yᵢ| ≤ 2 |y₀|`, since `p` then
  keeps one sign on the step;
* `∫_{tₖ}^{tₖ₊₁} |h| ≥ |∑ᵢ yᵢ H / (i + 1)| - H g rₖ₊₁`.

The second bound is exact up to `H g rₖ₊₁`, so the upper and lower bounds differ only on the
steps where `p` may change sign; a generator takes short steps near the zeros of `h`.

After the last grid time `t_N`, `|h (t_N + s)| ≤ g e^{-α s} ‖z t_N‖_P`, so the tail is at most
`g (‖c_N‖_P + r_N) / α`, which the checker compares with a rational `τ` through squares. The
upper bound sums the first bounds and `τ`, the lower bound the positive parts of the second.

The lower bound is `∑ₖ |∫_{Iₖ} h|` up to the enclosure errors, and its signs `σₖ` describe a
near-worst input: the input equal to `σₖ` where `t - s ∈ [tₖ, tₖ₊₁]` has output at time
`t ≥ t_N` equal to `∑ₖ |∫_{Iₖ} h|`. That input is discontinuous; that bounded continuous inputs
approach the gain is not formalized here.

**Integer steps.** The Taylor recurrence runs on integer vectors over the shared denominator
`K! eᴷ D` (`Cslib.LinearAlgebra.taylorZ` of the step-band checker) for `A = Â / a`, `P = P̂ / p`
and centers `ĉ / D`. `Cslib.LinearAlgebra.taylorOutZAux` also records the integer outputs
`⟨ĉₒ, uᵢ⟩` of the terms for the integer output row `C_o = ĉₒ / c_d`. The polynomial bounds
are integer weighted sums of these outputs (`Cslib.LinearAlgebra.polyMid`,
`Cslib.LinearAlgebra.polyAbs`, `Cslib.LinearAlgebra.polySignOk`), with one rational division
per step.

Every check is exact arithmetic that the kernel evaluates (`decide +kernel`). A rejected
certificate proves nothing.

## Main definitions

* `Cslib.LinearAlgebra.TaylorOut`, `Cslib.LinearAlgebra.taylorOutZAux`,
  `Cslib.LinearAlgebra.idxSum`, `Cslib.LinearAlgebra.polyMid`, `Cslib.LinearAlgebra.polyAbs`,
  `Cslib.LinearAlgebra.polySignOk`.
* `Cslib.LinearAlgebra.L1Point`, `Cslib.LinearAlgebra.L1Cert`, `Cslib.LinearAlgebra.L1Cert.check`.

## Main results

* `Cslib.LinearAlgebra.L1Cert.sound`: an accepted certificate proves that the kernel entry is
  integrable on `(0, ∞)` and `lo ≤ ∫₀^∞ |h t| dt ≤ hi`.
-/

public section

open Set Matrix NormedSpace Filter Topology MeasureTheory Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### Taylor terms with their outputs -/

/-- The result of the integer Taylor recurrence with outputs: the sum and the first omitted
term of `taylorZAux`, and the integer outputs of the terms in order. -/
structure TaylorOut where
  /-- The integer Taylor sum. -/
  sum : List ℤ
  /-- The integer first omitted term. -/
  term : List ℤ
  /-- The integer outputs `⟨ĉₒ, uᵢ⟩` of the terms `uᵢ`, in order. -/
  outs : List ℤ

/-- `taylorZAux` that also records the output `⟨co, u⟩` of each term `u`, for the integer
output row `co`. -/
@[expose] def taylorOutZAux (n : ℕ) (A : List (List ℤ)) (e hn : ℤ) (co : List ℤ) :
    ℕ → ℕ → List ℤ → List ℤ → TaylorOut
  | _, 0, u, σ => ⟨σ, u, []⟩
  | j, K + 1, u, σ =>
    let r := taylorOutZAux n A e hn co (j + 1) K ((rowsMulVec n n A u).map (hn * ·))
      (zLin ((j + 1) * e) ((j + 1) * e) σ u)
    ⟨r.sum, r.term, rowDot (co.take n) u :: r.outs⟩

section TaylorOut

variable {n : ℕ} {A : List (List ℤ)} {e hn : ℤ} {co : List ℤ}

/-- The sum of `taylorOutZAux` is that of `taylorZAux`. -/
theorem taylorOutZAux_sum : ∀ (K j : ℕ) (u σ : List ℤ),
    (taylorOutZAux n A e hn co j K u σ).sum = (taylorZAux n A e hn j K u σ).1
  | 0, _, _, _ => rfl
  | K + 1, j, _, _ => taylorOutZAux_sum K (j + 1) _ _

/-- The term of `taylorOutZAux` is that of `taylorZAux`. -/
theorem taylorOutZAux_term : ∀ (K j : ℕ) (u σ : List ℤ),
    (taylorOutZAux n A e hn co j K u σ).term = (taylorZAux n A e hn j K u σ).2
  | 0, _, _, _ => rfl
  | K + 1, j, _, _ => taylorOutZAux_term K (j + 1) _ _

/-- `taylorOutZAux` records one output per term. -/
theorem length_outs_taylorOutZAux : ∀ (K j : ℕ) (u σ : List ℤ),
    (taylorOutZAux n A e hn co j K u σ).outs.length = K
  | 0, _, _, _ => rfl
  | K + 1, j, u, σ => by
    simp only [taylorOutZAux, List.length_cons, length_outs_taylorOutZAux K (j + 1)]

/-- The `i`-th recorded output is the output of the term after `i` steps. -/
theorem getD_outs_taylorOutZAux : ∀ (K j : ℕ) (u σ : List ℤ) (i : ℕ), i < K →
    (taylorOutZAux n A e hn co j K u σ).outs.getD i 0 =
      rowDot (co.take n) (taylorZAux n A e hn j i u σ).2
  | K + 1, j, u, σ, 0, _ => by simp [taylorOutZAux, taylorZAux]
  | K + 1, j, u, σ, i + 1, hi => by
    simp only [taylorOutZAux, List.getD_cons_succ, taylorZAux]
    exact getD_outs_taylorOutZAux K (j + 1) _ _ i (by omega)

end TaylorOut

/-- The sum `∑ₖ f (i + k) xₖ` over the entries `xₖ` of a list, computed by recursion. -/
@[expose] def idxSum {β : Type*} [AddCommMonoid β] (f : ℕ → ℤ → β) : ℕ → List ℤ → β
  | _, [] => 0
  | i, x :: xs => f i x + idxSum f (i + 1) xs

/-- `idxSum` is a finite sum. -/
theorem idxSum_eq {β : Type*} [AddCommMonoid β] (f : ℕ → ℤ → β) : ∀ (l : List ℤ) (i : ℕ),
    idxSum f i l = ∑ k ∈ Finset.range l.length, f (i + k) (l.getD k 0)
  | [], _ => by simp [idxSum]
  | x :: xs, i => by
    rw [idxSum, idxSum_eq f xs (i + 1), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => by rw [add_assoc, add_comm 1 k])

/-- The integer weighted sum `∑ᵢ oᵢ (K! / (i + 1)!) e^{K - 1 - i}` of the outputs `oᵢ` of the
Taylor terms: `∑ᵢ yᵢ H / (i + 1)` over the denominator `c_d D K! e^{K - 1}` and times `H`. -/
@[expose] def polyMid (K : ℕ) (e : ℤ) (outs : List ℤ) : ℤ :=
  idxSum (fun i o => o * (((K.factorial / (i + 1).factorial : ℕ) : ℤ) * e ^ (K - 1 - i))) 0 outs

/-- `polyMid` with `|oᵢ|` in place of `oᵢ`. -/
@[expose] def polyAbs (K : ℕ) (e : ℤ) (outs : List ℤ) : ℤ :=
  idxSum (fun i o => |o| * (((K.factorial / (i + 1).factorial : ℕ) : ℤ) * e ^ (K - 1 - i))) 0
    outs

/-- Whether `∑ᵢ |yᵢ| ≤ 2 |y₀|`, so that the Taylor polynomial keeps one sign on the step:
`∑ᵢ |oᵢ| (K! / i!) e^{K - i} ≤ 2 |o₀| K! e^K`. -/
@[expose] def polySignOk (K : ℕ) (e : ℤ) (outs : List ℤ) : Bool :=
  decide (idxSum (fun i o => |o| * (((K.factorial / i.factorial : ℕ) : ℤ) * e ^ (K - i))) 0 outs ≤
    2 * |outs.getD 0 0| * (K.factorial * e ^ K))

/-! ### Certificates -/

/-- A grid point of an `L¹` certificate: its time `t`, the center `ĉ / D` of the state of the
free response at `t`, and a radius `r` with `‖z t - ĉ / D‖_P ≤ r`. -/
structure L1Point where
  /-- The grid time. -/
  t : ℚ
  /-- The integer center `ĉ`. -/
  c : List ℤ
  /-- The denominator `D` of the center. -/
  D : ℕ
  /-- The radius. -/
  r : ℚ

/-- An untrusted certificate for `L¹` bounds on one entry of the response kernel. -/
structure L1Cert where
  /-- The decay certificate: `P`, `α`, `γ` and their witnesses. -/
  decay : DecayCert
  /-- A gain `g ≥ 0` with `γ ≤ g²`. -/
  g : ℚ
  /-- The integer forms `A = Â / a` and `P = P̂ / p`. -/
  z : StepBandCert.IntData
  /-- The integer output row `ĉₒ` with `C_o = ĉₒ / c_d`. -/
  co : List ℤ
  /-- The denominator `c_d` of the output row. -/
  cd : ℕ
  /-- The Taylor order `K`. -/
  order : ℕ
  /-- The claimed bound `τ` on the tail after the last grid time. -/
  tail : ℚ
  /-- The grid points, the first at time `0`. -/
  points : List L1Point

/-- The partial result of the `L¹` checker over a run of grid points: whether the steps are
accepted, and the upper and lower bounds on the integral that they give. -/
structure L1Sums where
  /-- Whether the steps are accepted. -/
  ok : Bool
  /-- The upper bound. -/
  up : ℚ
  /-- The lower bound. -/
  low : ℚ

namespace L1Cert

variable {n m p : ℕ} (c : L1Cert)

/-- The check of one step from `q` to `q'` (the integer Taylor check of `tayOkZ`) and its
contributions to the bounds: the upper bound `|∑ᵢ yᵢ H / (i + 1)| + H g r'` when `polySignOk`
holds and `∑ᵢ |yᵢ| H / (i + 1) + H g r'` otherwise, and the lower bound
`max 0 (|∑ᵢ yᵢ H / (i + 1)| - H g r')`. -/
@[expose] def stepZ (n : ℕ) (q q' : L1Point) : L1Sums :=
  let H := q'.t - q.t
  let e : ℤ := c.z.a * H.den
  let tz := taylorOutZAux n c.z.A e H.num c.co 0 c.order q.c []
  let M : ℤ := c.order.factorial * e ^ c.order * q.D
  let dz := zLin q'.D (-M) tz.sum q'.c
  let δ := q'.r - q.r
  let err := H * c.g * q'.r
  let den : ℚ := c.cd * q.D * c.order.factorial * e ^ (c.order - 1)
  let mid : ℚ := polyMid c.order e tz.outs * H / den
  let up := if polySignOk c.order e tz.outs then |mid| else polyAbs c.order e tz.outs * H / den
  ⟨decide (0 < H) && decide (0 ≤ δ) && decide (0 < q.D) && decide (0 < q'.D) &&
      decide (2 * (((quadForm n c.z.P dz : ℤ) : ℚ) +
          ((quadForm n c.z.P tz.term : ℤ) : ℚ) * q'.D ^ 2) ≤
        δ ^ 2 * c.z.p * ((M * q'.D : ℤ) : ℚ) ^ 2),
    up + err, max 0 (|mid| - err)⟩

/-- The check of the tail after the last grid point `q`: `g (‖c‖_P + r) ≤ α τ`, through
squares. -/
@[expose] def tailOk (n : ℕ) (q : L1Point) : Bool :=
  let e := c.decay.α * c.tail - c.g * q.r
  decide (0 ≤ e) && decide (c.g ^ 2 * quadForm n c.decay.P (ratOfZ q.D q.c) ≤ e ^ 2)

/-- The checks of consecutive grid points and of the tail, with the bounds they give. -/
@[expose] def rows (n : ℕ) : List L1Point → L1Sums
  | [] => ⟨false, 0, 0⟩
  | [q] => ⟨c.tailOk n q, c.tail, 0⟩
  | q :: q' :: qs =>
    match c.stepZ n q q', rows n (q' :: qs) with
    | ⟨a, u, l⟩, ⟨a', u', l'⟩ => ⟨a && a', u + u', l + l'⟩

/-- The check of the first grid point: time `0`, center `B eⱼ` exactly, radius `r₀ ≥ 0`. -/
@[expose] def headOk (G : RatLTI n m p) (j : Fin m) : List L1Point → Bool
  | [] => false
  | q :: _ => q.t == 0 && decide (0 ≤ q.r) &&
      decide (ratOfZ q.D q.c = List.ofFn fun i : Fin n => (G.B.getD i []).getD j 0)

/-- Whether the integer data scale the model and the certificate: `a, p, c_d > 0`,
`A = Â / a`, `P = P̂ / p` and row `o` of `C` is `ĉₒ / c_d`. -/
@[expose] def intOk (G : RatLTI n m p) (o : Fin p) : Bool :=
  decide (0 < c.z.a) && decide (0 < c.z.p) && decide (0 < c.cd) &&
    decide (G.A = ratRowsOfZ c.z.a c.z.A) && decide (c.decay.P = ratRowsOfZ c.z.p c.z.P) &&
    decide (G.C.getD o [] = ratOfZ c.cd c.co)

/-- Whether the summed result is accepted and within the claimed bounds. -/
@[expose] def sumsOk (s : L1Sums) (lo hi : ℚ) : Bool :=
  match s with
  | ⟨a, u, l⟩ => a && decide (u ≤ hi) && decide (lo ≤ l)

/-- Whether `c` certifies `lo ≤ ∫₀^∞ |h t| dt ≤ hi` for the entry `h t = (C exp (t A) B) o j` of
the response kernel of `G`: the decay certificate is accepted (so `G` has no direct
feedthrough), `g ≥ 0` with `γ ≤ g²`, the integer data scale the model, and the first point, the
steps, the tail and the sums are accepted. -/
@[expose] def check (G : RatLTI n m p) (o : Fin p) (j : Fin m) (lo hi : ℚ) : Bool :=
  c.decay.check G && decide (0 ≤ c.g) && decide (c.decay.γ ≤ c.g ^ 2) && c.intOk G o &&
    headOk G j c.points && sumsOk (c.rows n c.points) lo hi

/-! ### Real analysis of one step -/

/-- The polynomial bounds on one step: if `|f s - ∑_{i < K} (s / H) ^ i Y i| ≤ E` on `[0, H]`,
then `∫₀ᴴ |f|` lies between `|∑ᵢ Y i H / (i + 1)| - H E` and `∑ᵢ |Y i| H / (i + 1) + H E`. -/
private theorem integral_abs_bounds {f : ℝ → ℝ} (hf : Continuous f) {H E : ℝ} (hH : 0 < H)
    {K : ℕ} (Y : ℕ → ℝ)
    (hfp : ∀ s ∈ Icc 0 H, |f s - ∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤ E) :
    ∫ s in 0..H, |f s| ≤ ∑ i ∈ Finset.range K, |Y i| * (H / (i + 1)) + H * E ∧
      |∑ i ∈ Finset.range K, Y i * (H / (i + 1))| - H * E ≤ ∫ s in 0..H, |f s| ∧
      (∑ i ∈ Finset.range K, |Y i| ≤ 2 * |Y 0| →
        ∫ s in 0..H, |f s| ≤ |∑ i ∈ Finset.range K, Y i * (H / (i + 1))| + H * E) := by
  have hpow : ∀ i : ℕ, ∫ s in 0..H, (s / H) ^ i = H / (i + 1) := fun i => by
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero i), sub_zero]
    have : H ^ i ≠ 0 := pow_ne_zero _ hH.ne'
    field_simp
    ring
  have hcp : ∀ i : ℕ, Continuous fun s : ℝ => (s / H) ^ i := fun i =>
    (continuous_id.div_const H).pow i
  have hpoly : ∫ s in 0..H, ∑ i ∈ Finset.range K, (s / H) ^ i * Y i =
      ∑ i ∈ Finset.range K, Y i * (H / (i + 1)) := by
    rw [intervalIntegral.integral_finsetSum (f := fun i s => (s / H) ^ i * Y i) fun i _ =>
      ((hcp i).mul continuous_const).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const, hpow, mul_comm]
  have hpc : Continuous fun s : ℝ => ∑ i ∈ Finset.range K, (s / H) ^ i * Y i :=
    continuous_finsetSum _ fun i _ => (hcp i).mul continuous_const
  have hpa : Continuous fun s : ℝ => ∑ i ∈ Finset.range K, (s / H) ^ i * |Y i| :=
    continuous_finsetSum _ fun i _ => (hcp i).mul continuous_const
  have hfE : ∫ s in 0..H, |f s| ≤
      (∫ s in 0..H, |∑ i ∈ Finset.range K, (s / H) ^ i * Y i|) + H * E := by
    calc ∫ s in 0..H, |f s| ≤ ∫ s in 0..H, (|∑ i ∈ Finset.range K, (s / H) ^ i * Y i| + E) := by
          refine intervalIntegral.integral_mono_on hH.le (hf.abs.intervalIntegrable _ _)
            ((hpc.abs.add continuous_const).intervalIntegrable _ _) fun s hs => ?_
          have h3 := abs_sub_abs_le_abs_sub (f s) (∑ i ∈ Finset.range K, (s / H) ^ i * Y i)
          linarith [hfp s hs]
      _ = _ := by
          rw [intervalIntegral.integral_add (hpc.abs.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
            smul_eq_mul, sub_zero]
  refine ⟨?_, ?_, fun hY => hfE.trans ?_⟩
  rotate_left 2
  · -- the polynomial keeps one sign on `[0, H]`
    suffices key : ∫ s in 0..H, |∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤
        |∑ i ∈ Finset.range K, Y i * (H / (i + 1))| by linarith
    have hsign : (∀ s ∈ Icc 0 H, 0 ≤ ∑ i ∈ Finset.range K, (s / H) ^ i * Y i) ∨
        (∀ s ∈ Icc 0 H, ∑ i ∈ Finset.range K, (s / H) ^ i * Y i ≤ 0) := by
      cases K with
      | zero => simp
      | succ K =>
        have hrest : ∀ s ∈ Icc 0 H,
            |∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1)| ≤ |Y 0| := fun s hs => by
          have hY' := hY
          rw [Finset.sum_range_succ'] at hY'
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
            (by linarith))
          rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (pow_le_one₀ (div_nonneg hs.1 hH.le) ((div_le_one hH).2 hs.2))
        simp_rw [Finset.sum_range_succ' _ K, pow_zero, one_mul]
        rcases le_total 0 (Y 0) with h0 | h0
        · left
          intro s hs
          have := hrest s hs
          rw [abs_of_nonneg h0] at this
          linarith [neg_abs_le (∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1))]
        · right
          intro s hs
          have := hrest s hs
          rw [abs_of_nonpos h0] at this
          linarith [le_abs_self (∑ i ∈ Finset.range K, (s / H) ^ (i + 1) * Y (i + 1))]
    rw [← hpoly]
    rcases hsign with h | h
    · rw [intervalIntegral.integral_congr fun s hs => abs_of_nonneg (h s (by
        rwa [uIcc_of_le hH.le] at hs))]
      exact le_abs_self _
    · rw [intervalIntegral.integral_congr fun s hs => abs_of_nonpos (h s (by
        rwa [uIcc_of_le hH.le] at hs)), intervalIntegral.integral_neg]
      exact neg_le_abs _
  · calc ∫ s in 0..H, |f s| ≤
          ∫ s in 0..H, (∑ i ∈ Finset.range K, (s / H) ^ i * |Y i| + E) := by
          refine intervalIntegral.integral_mono_on hH.le (hf.abs.intervalIntegrable _ _)
            ((continuous_finsetSum _ fun i _ => (hcp i).mul continuous_const).add
              continuous_const |>.intervalIntegrable _ _) fun s hs => ?_
          have h1 := hfp s hs
          have h2 : |∑ i ∈ Finset.range K, (s / H) ^ i * Y i| ≤
              ∑ i ∈ Finset.range K, (s / H) ^ i * |Y i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)])
          have h3 := abs_sub_abs_le_abs_sub (f s) (∑ i ∈ Finset.range K, (s / H) ^ i * Y i)
          linarith
      _ = ∑ i ∈ Finset.range K, |Y i| * (H / (i + 1)) + H * E := by
          rw [intervalIntegral.integral_add (hpa.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
            intervalIntegral.integral_finsetSum (f := fun i s => (s / H) ^ i * |Y i|) fun i _ =>
              ((hcp i).mul continuous_const).intervalIntegrable _ _, smul_eq_mul, sub_zero]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_mul_const, hpow, mul_comm]
  · have hd : ‖∫ s in 0..H, (∑ i ∈ Finset.range K, (s / H) ^ i * Y i - f s)‖ ≤ E * |H - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      rw [uIoc_of_le hH.le] at hs
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hfp s (Ioc_subset_Icc_self hs)
    rw [intervalIntegral.integral_sub (hpc.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), hpoly, sub_zero, abs_of_pos hH, Real.norm_eq_abs] at hd
    have ha := intervalIntegral.abs_integral_le_integral_abs (f := f) (a := 0) (b := H)
      (μ := volume) hH.le
    have hs := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range K, Y i * (H / (i + 1)))
      (∫ s in 0..H, f s)
    linarith

/-- `∫₀ᵀ e^{-α s} ds ≤ 1 / α`. -/
private theorem integral_exp_neg_le {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∫ s in 0..T, Real.exp (-α * s) ≤ 1 / α := by
  have hd : ∀ x ∈ uIcc 0 T, HasDerivAt (fun s => -Real.exp (-α * s) / α)
      (Real.exp (-α * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun s => -α * s) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    convert h1.exp.neg.div_const α using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have := Real.exp_pos (-α * T)
  rw [mul_zero, Real.exp_zero, show -Real.exp (-α * T) / α - -1 / α = (1 - Real.exp (-α * T)) / α
    by ring]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

/-! ### Soundness -/

variable {c} {G : RatLTI n m p} {o : Fin p} {j : Fin m}

/-- The free response `z t = exp (t A) (B eⱼ)` whose output is the kernel entry. -/
private noncomputable abbrev zf (G : RatLTI n m p) (j : Fin m) (t : ℝ) : Fin n → ℝ :=
  exp (t • G.toSystem.A) *ᵥ (G.toSystem.B *ᵥ Pi.single j 1)

/-- The kernel entry, as the output of the free response. -/
private noncomputable abbrev hk (G : RatLTI n m p) (o : Fin p) (j : Fin m) (t : ℝ) : ℝ :=
  (G.toSystem.C *ᵥ zf G j t) o

private theorem responseKernel_apply (t : ℝ) : G.toSystem.responseKernel t o j = hk G o j t := by
  rw [LTISystem.responseKernel_eq, hk, zf, mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl

private theorem continuous_hk : Continuous (hk G o j) := by
  have h := G.toSystem.continuous_responseKernel_apply o j
  simp only [responseKernel_apply] at h
  exact h

private theorem zf_add (t s : ℝ) : zf G j (t + s) = exp (s • G.toSystem.A) *ᵥ zf G j t := by
  rw [zf, zf, mulVec_mulVec (M := exp (s • G.toSystem.A)), ← Matrix.exp_add_of_commute _ _
    (((Commute.refl G.toSystem.A).smul_left s).smul_right t), ← add_smul, add_comm s t]

/-- The energy seminorm `‖w‖_P`, through a factor `F` of `P`. -/
private noncomputable abbrev nrm (F : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ w)‖

private theorem nrm_add_le (F : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    nrm F (a + b) ≤ nrm F a + nrm F b := by
  simp only [nrm, mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem nrm_smul (F : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (w : Fin n → ℝ) :
    nrm F (a • w) = |a| * nrm F w := by
  simp only [nrm, mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- The output `yᵢ = (C (H ^ i / i!) A ^ i c)_o` of the Taylor term of index `i` at the center
`c`. -/
private noncomputable abbrev yt (G : RatLTI n m p) (o : Fin p) (H : ℝ) (cq : Fin n → ℝ) (i : ℕ) :
    ℝ :=
  (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cq))) o

section Sound

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g)
include hF hI

omit hF in
private theorem posSemidef_lyap :
    (-(G.toSystem.Aᵀ * realOfRows n n c.decay.P +
      realOfRows n n c.decay.P * G.toSystem.A)).PosSemidef := by
  have h := hI.decay.add (hI.posSemidef.smul (by
    have := hI.α_pos; positivity : (0 : ℝ) ≤ 2 * (c.decay.α : ℝ)))
  convert h using 1
  abel

omit hI in
private theorem nrm_le_of_quad {v w : Fin n → ℝ}
    (h : v ⬝ᵥ realOfRows n n c.decay.P *ᵥ v ≤ w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w) :
    nrm F v ≤ nrm F w := by
  rw [hF, hF] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

private theorem nrm_exp_le (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nrm F (exp (t • G.toSystem.A) *ᵥ w) ≤ nrm F w :=
  nrm_le_of_quad hF (dotProduct_mulVec_exp_smul_le (posSemidef_lyap hI) w ht)

/-- The decay of the seminorm at rate `α`. -/
private theorem nrm_exp_le_exp (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nrm F (exp (t • G.toSystem.A) *ᵥ w) ≤ Real.exp (-(c.decay.α : ℝ) * t) * nrm F w := by
  have h := dotProduct_mulVec_le_exp_neg_mul (hasDerivWithinAt_exp_smul_mulVec G.toSystem.A w)
    hI.decay ht
  simp only [zero_smul, NormedSpace.exp_zero, one_mulVec] at h
  rw [hF, hF, show Real.exp (-(2 * (c.decay.α : ℝ)) * t) =
    Real.exp (-(c.decay.α : ℝ) * t) ^ 2 by rw [← Real.exp_natCast_mul]; ring_nf, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

include hγ hg

/-- **The pointwise enclosure on one step.** -/
private theorem abs_sub_poly_le {t₀ H : ℝ} (hH : 0 < H) (K : ℕ) {cq : Fin n → ℝ} {r δ : ℝ}
    (hz : nrm F (zf G j t₀ - cq) ≤ r)
    (hq : nrm F ((H ^ K / K.factorial) • (G.toSystem.A ^ K *ᵥ cq)) ≤ δ) {s : ℝ}
    (hs : s ∈ Icc 0 H) :
    |hk G o j (t₀ + s) - ∑ i ∈ Finset.range K, (s / H) ^ i *
        (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cq))) o| ≤
      c.g * (r + δ) := by
  set Am := G.toSystem.A
  set T := ∑ i ∈ Finset.range K, (s ^ i / i.factorial) • (Am ^ i *ᵥ cq)
  have hT : ∑ i ∈ Finset.range K, (s / H) ^ i *
      (G.toSystem.C *ᵥ ((H ^ i / i.factorial) • (Am ^ i *ᵥ cq))) o = (G.toSystem.C *ᵥ T) o := by
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [div_pow]
    field_simp
  have hrem : nrm F (exp (s • Am) *ᵥ cq - T) ≤ δ := by
    refine (nrm_le_of_quad hF (dotProduct_mulVec_exp_smul_sub_sum_le hI.posSemidef
      (posSemidef_lyap hI) cq K hs.1)).trans (le_trans ?_ hq)
    rw [show (s ^ K / K.factorial) • (Am ^ K *ᵥ cq) =
        (s / H) ^ K • ((H ^ K / K.factorial) • (Am ^ K *ᵥ cq)) by
      rw [smul_smul, div_pow]; congr 1; field_simp, nrm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [abs_of_nonneg (pow_nonneg (div_nonneg hs.1 hH.le) _)]
    exact pow_le_one₀ (div_nonneg hs.1 hH.le) ((div_le_one hH).2 hs.2)
  have hw : nrm F (zf G j (t₀ + s) - T) ≤ r + δ := by
    rw [zf_add, show exp (s • Am) *ᵥ zf G j t₀ - T =
      exp (s • Am) *ᵥ (zf G j t₀ - cq) + (exp (s • Am) *ᵥ cq - T) by rw [mulVec_sub]; abel]
    exact (nrm_add_le F _ _).trans (add_le_add ((nrm_exp_le hF hI _ hs.1).trans hz) hrem)
  rw [hT]
  have h := abs_output_le_nrm hF hI (o := o) hγ hg (zf G j (t₀ + s) - T)
  rw [mulVec_sub, Pi.sub_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw (by exact_mod_cast hg))

/-- **The bounds on one step.** -/
private theorem step_bounds {t₀ H : ℝ} (hH : 0 < H) (K : ℕ) {cq : Fin n → ℝ} {r δ : ℝ}
    (hz : nrm F (zf G j t₀ - cq) ≤ r)
    (hq : nrm F ((H ^ K / K.factorial) • (G.toSystem.A ^ K *ᵥ cq)) ≤ δ) :
    ∫ t in t₀..t₀ + H, |hk G o j t| ≤ ∑ i ∈ Finset.range K, |yt G o H cq i| * (H / (i + 1)) +
        H * (c.g * (r + δ)) ∧
      |∑ i ∈ Finset.range K, yt G o H cq i * (H / (i + 1))| - H * (c.g * (r + δ)) ≤
        ∫ t in t₀..t₀ + H, |hk G o j t| ∧
      (∑ i ∈ Finset.range K, |yt G o H cq i| ≤ 2 * |yt G o H cq 0| →
        ∫ t in t₀..t₀ + H, |hk G o j t| ≤
          |∑ i ∈ Finset.range K, yt G o H cq i * (H / (i + 1))| + H * (c.g * (r + δ))) := by
  have hshift : ∫ t in t₀..t₀ + H, |hk G o j t| = ∫ s in 0..H, |hk G o j (t₀ + s)| := by
    rw [intervalIntegral.integral_comp_add_left (fun t => |hk G o j t|) t₀, add_zero]
  rw [hshift]
  exact integral_abs_bounds (continuous_hk.comp (continuous_const.add continuous_id)) hH _
    fun s hs => abs_sub_poly_le hF hI hγ hg hH K hz hq hs

/-- **The tail bound.** -/
private theorem tail_bound {tN R : ℝ} (hR : nrm F (zf G j tN) ≤ R) {T : ℝ} (hT : tN ≤ T) :
    ∫ t in tN..T, |hk G o j t| ≤ c.g * R / c.decay.α := by
  have hα : (0 : ℝ) < c.decay.α := by exact_mod_cast hI.α_pos
  have hg' : (0 : ℝ) ≤ c.g := by exact_mod_cast hg
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hpt : ∀ s ∈ Icc 0 (T - tN), |hk G o j (tN + s)| ≤
      c.g * R * Real.exp (-(c.decay.α : ℝ) * s) := fun s hs => by
    rw [hk, zf_add]
    refine (abs_output_le_nrm hF hI hγ hg _).trans ?_
    have := (nrm_exp_le_exp hF hI (zf G j tN) hs.1).trans
      (mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le)
    nlinarith
  have hshift : ∫ t in tN..T, |hk G o j t| = ∫ s in 0..T - tN, |hk G o j (tN + s)| := by
    rw [intervalIntegral.integral_comp_add_left (fun t => |hk G o j t|) tN, add_zero,
      add_sub_cancel]
  rw [hshift]
  calc ∫ s in 0..T - tN, |hk G o j (tN + s)|
      ≤ ∫ s in 0..T - tN, c.g * R * Real.exp (-(c.decay.α : ℝ) * s) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_hk.comp (continuous_const.add continuous_id)).abs.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _) hpt
    _ = c.g * R * ∫ s in 0..T - tN, Real.exp (-(c.decay.α : ℝ) * s) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ c.g * R * (1 / c.decay.α) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_le hα _) (by positivity)
    _ = c.g * R / c.decay.α := by ring

end Sound

/-- The output `yᵢ = o / (c_d i! eⁱ D)` of the term of index `i` from its integer output `o`. -/
private def outVal (e : ℤ) (D : ℕ) (i : ℕ) (o : ℤ) : ℚ :=
  (o : ℚ) / (c.cd * i.factorial * e ^ i * D)

private theorem factorial_div_mul {K i : ℕ} (h : i ≤ K) :
    ((K.factorial / i.factorial : ℕ) : ℚ) * i.factorial = K.factorial := by
  rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)]

/-- The integer sums of a step in terms of the outputs `yᵢ`. -/
private theorem polySums_eq {K : ℕ} {e : ℤ} (he : 0 < e) {D : ℕ} (hD : 0 < D) (hcd : 0 < c.cd)
    {outs : List ℤ} (hlen : outs.length = K) (H : ℚ) :
    (polyMid K e outs : ℚ) * H / (c.cd * D * K.factorial * e ^ (K - 1)) =
        idxSum (fun i o => c.outVal e D i o * (H / (i + 1))) 0 outs ∧
      (polyAbs K e outs : ℚ) * H / (c.cd * D * K.factorial * e ^ (K - 1)) =
        idxSum (fun i o => |c.outVal e D i o| * (H / (i + 1))) 0 outs ∧
      (polySignOk K e outs = true ↔
        idxSum (fun i o => |c.outVal e D i o|) 0 outs ≤ 2 * |c.outVal e D 0 (outs.getD 0 0)|) := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hcd' : (0 : ℚ) < c.cd := by exact_mod_cast hcd
  have hf : ∀ {a b : ℕ}, b ≤ a → ((a.factorial / b.factorial : ℕ) : ℚ) ≠ 0 := fun h =>
    Nat.cast_ne_zero.2 (Nat.div_pos (Nat.factorial_le h) (Nat.factorial_pos _)).ne'
  have hK : ∀ k ∈ Finset.range K, ((K.factorial / (k + 1).factorial : ℕ) : ℚ) * (k + 1) *
      k.factorial = K.factorial ∧ (e : ℚ) ^ (K - 1 - k) * e ^ k = e ^ (K - 1) ∧
      ((K.factorial / k.factorial : ℕ) : ℚ) * k.factorial = K.factorial ∧
      (e : ℚ) ^ (K - k) * e ^ k = e ^ K := fun k hk => by
    have hk := Finset.mem_range.1 hk
    refine ⟨?_, by rw [← pow_add]; congr 1; omega, factorial_div_mul hk.le,
      by rw [← pow_add]; congr 1; omega⟩
    rw [mul_assoc, ← factorial_div_mul (K := K) (i := k + 1) hk]
    push_cast [Nat.factorial_succ]
    ring
  have hk0 : (k : ℕ) → (k.factorial : ℚ) ≠ 0 := fun k => by positivity
  simp only [polyMid, polyAbs, polySignOk, idxSum_eq, hlen, decide_eq_true_eq, outVal, zero_add,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2, -, -⟩ := hK k hk
    have := hf (a := K) (b := k + 1) (Finset.mem_range.1 hk)
    rw [← h1, ← h2]
    field_simp
  · rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2, -, -⟩ := hK k hk
    have := hf (a := K) (b := k + 1) (Finset.mem_range.1 hk)
    rw [← h1, ← h2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < c.cd * k.factorial * e ^ k * D)]
    field_simp
  · have hpos : (0 : ℚ) < c.cd * D * K.factorial * (e : ℚ) ^ K := by positivity
    rw [← Int.cast_le (R := ℚ)]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_abs,
      Int.cast_ofNat]
    rw [← mul_le_mul_iff_of_pos_right (inv_pos.2 hpos), Finset.sum_mul]
    have hl : ∀ k ∈ Finset.range K, |((outs.getD k 0 : ℤ) : ℚ)| *
        (((K.factorial / k.factorial : ℕ) : ℚ) * (e : ℚ) ^ (K - k)) *
          ((c.cd : ℚ) * D * K.factorial * (e : ℚ) ^ K)⁻¹ =
        |((outs.getD k 0 : ℤ) : ℚ) / (c.cd * (k.factorial : ℚ) * (e : ℚ) ^ k * D)| := by
      intro k hk
      obtain ⟨-, -, h3, h4⟩ := hK k hk
      have := hf (a := K) (b := k) (Finset.mem_range.1 hk).le
      rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < c.cd * k.factorial * e ^ k * D), ← h3,
        ← h4]
      field_simp
    rw [Finset.sum_congr rfl hl, abs_div,
      abs_of_pos (by positivity : (0 : ℚ) < c.cd * ((0 : ℕ).factorial : ℚ) * e ^ 0 * D)]
    have : (K.factorial : ℚ) ≠ 0 := hk0 K
    rw [show 2 * |((outs.getD 0 0 : ℤ) : ℚ)| * (K.factorial * (e : ℚ) ^ K) *
        ((c.cd : ℚ) * D * K.factorial * (e : ℚ) ^ K)⁻¹ =
        2 * (|((outs.getD 0 0 : ℤ) : ℚ)| / (c.cd * ((0 : ℕ).factorial : ℚ) * e ^ 0 * D)) by
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      field_simp]

/-- The real center of a grid point. -/
private noncomputable abbrev cen (q : L1Point) : Fin n → ℝ := realOfList n (ratOfZ q.D q.c)

/-- The real output of the term of index `i` of the step from `q`, from the recorded integer
output. -/
private theorem outVal_eq (hc : c.intOk G o = true) {q : L1Point} (hD : 0 < q.D) {H : ℚ}
    {i : ℕ} (hi : i < c.order) :
    ((c.outVal (c.z.a * H.den) q.D i
      ((taylorOutZAux n c.z.A (c.z.a * H.den) H.num c.co 0 c.order q.c []).outs.getD i 0) : ℚ)
        : ℝ) = yt G o H (cen q) i := by
  simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha, -⟩, hcd⟩, hA⟩, -⟩, hC⟩ := hc
  set e : ℤ := c.z.a * H.den
  have he : (0 : ℝ) < e := by simp only [e]; push_cast; positivity
  have hAq : G.toSystem.A = realOfRows n n (ratRowsOfZ c.z.a c.z.A) := by
    rw [← hA]; rfl
  have hcq : realOfZ n q.c = (q.D : ℝ) • cen q := by
    rw [cen, realOfList_ratOfZ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  obtain ⟨-, hU⟩ := taylorZ_spec n G.toSystem.A c.z.A e H.num H q.D (cen q) q.c i
    (fun w => by rw [hAq]; exact num_smul_realOfZRows_mulVec ha H w) hcq
  rw [getD_outs_taylorOutZAux _ _ _ _ _ hi]
  set U := (taylorZAux n c.z.A e H.num 0 i q.c []).2
  change realOfZ n (taylorZ n c.z.A e H.num i q.c).2 = _ at hU
  have hU' : realOfZ n U = _ := hU
  set yv := ((H : ℝ) ^ i / i.factorial) • (G.toSystem.A ^ i *ᵥ cen q)
  -- the output row
  have hrow : ∀ w : Fin n → ℝ, (G.toSystem.C *ᵥ w) o =
      (c.cd : ℝ)⁻¹ * ∑ k : Fin n, (c.co.getD k 0 : ℝ) * w k := by
    intro w
    simp only [RatLTI.toSystem, mulVec, dotProduct, Matrix.map_apply, ofLists_apply, hC,
      ratOfZ, Finset.mul_sum, ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases c.co[(k : ℕ)]? <;> simp
    ring
  have hdot : ((rowDot (c.co.take n) U : ℤ) : ℝ) =
      ∑ k : Fin n, (c.co.getD k 0 : ℝ) * realOfZ n U k := by
    rw [rowDot_eq_sum _ (List.length_take_le _ _), Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [realOfZ, ofList_apply, List.getD_eq_getElem?_getD, k.is_lt]
  have hdot' : ((rowDot (c.co.take n) U : ℤ) : ℝ) = ((i.factorial : ℝ) * (e : ℝ) ^ i * q.D) *
      ∑ k : Fin n, (c.co.getD k 0 : ℝ) * yv k := by
    rw [hdot, hU', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul, yv]; ring
  rw [yt, hrow, outVal]
  push_cast
  rw [hdot']
  have : (q.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have : (c.cd : ℝ) ≠ 0 := by exact_mod_cast hcd.ne'
  have : (e : ℝ) ≠ 0 := he.ne'
  field_simp
  rfl

private theorem rows_cons (q q' : L1Point) (qs : List L1Point) :
    c.rows n (q :: q' :: qs) = ⟨(c.stepZ n q q').ok && (c.rows n (q' :: qs)).ok,
      (c.stepZ n q q').up + (c.rows n (q' :: qs)).up,
      (c.stepZ n q q').low + (c.rows n (q' :: qs)).low⟩ := rfl

/-- What an accepted step gives: the step is positive, the denominators are positive, the radius
does not decrease, and the rational Taylor check of the step-band checker holds. -/
private theorem stepZ_spec (hc : c.intOk G o = true) {q q' : L1Point}
    (hok : (c.stepZ n q q').ok = true) :
    0 < q'.t - q.t ∧ 0 < q.D ∧ 0 ≤ q'.r - q.r ∧
      2 * (quadForm n c.decay.P (vecLin n 1 (-1)
          (taylor n G.A (q'.t - q.t) c.order (ratOfZ q.D q.c)).1 (ratOfZ q'.D q'.c)) +
        quadForm n c.decay.P (taylor n G.A (q'.t - q.t) c.order (ratOfZ q.D q.c)).2) ≤
        (q'.r - q.r) ^ 2 := by
  simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha, hp⟩, -⟩, hA⟩, hP⟩, -⟩ := hc
  simp only [stepZ, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hH, hδ⟩, hD⟩, hD'⟩, hchk⟩ := hok
  have ht : tayOkZ n c.z.A c.z.a c.z.P c.z.p c.order (q'.t - q.t) q.c q.D q'.c q'.D
      (q'.r - q.r) = true := by
    rw [tayOkZ]
    simp only [taylorZ, taylorOutZAux_sum, taylorOutZAux_term] at hchk ⊢
    exact decide_eq_true hchk
  refine ⟨hH, hD, hδ, ?_⟩
  rw [hA, hP]
  exact tayOkZ_sound ha hp hD hD' ht

section Rows

variable {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ w, w ⬝ᵥ realOfRows n n c.decay.P *ᵥ w = ‖WithLp.toLp 2 (F *ᵥ w)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n c.decay.P) c.decay.toDecayConstants τ)
  (hγ : c.decay.γ ≤ c.g ^ 2) (hg : 0 ≤ c.g) (hc : c.intOk G o = true)
include hF hI hγ hg hc

omit hI hγ hg hc in
private theorem nrm_sq_eq (x : List ℚ) :
    ((quadForm n c.decay.P x : ℚ) : ℝ) = nrm F (realOfList n x) ^ 2 := by
  rw [cast_quadForm, hF]

/-- **The induction along the grid.** -/
private theorem rows_sound : ∀ (qs : List L1Point) (q : L1Point),
    (c.rows n (q :: qs)).ok = true → (0 : ℝ) ≤ q.t → nrm F (zf G j q.t - cen q) ≤ q.r →
    ∃ tN : ℝ, (q.t : ℝ) ≤ tN ∧
      (∀ T, tN ≤ T → ∫ t in (q.t : ℝ)..T, |hk G o j t| ≤ (c.rows n (q :: qs)).up) ∧
      ((c.rows n (q :: qs)).low : ℝ) ≤ ∫ t in (q.t : ℝ)..tN, |hk G o j t|
  | [], q, hok, _, hz => by
    refine ⟨q.t, le_rfl, fun T hT => ?_, by simp [rows]⟩
    change (c.tailOk n q) = true at hok
    simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨he, hsq⟩ := hok
    have hα : (0 : ℝ) < c.decay.α := by exact_mod_cast hI.α_pos
    have hg' : (0 : ℝ) ≤ c.g := by exact_mod_cast hg
    have hR : nrm F (zf G j q.t) ≤ nrm F (cen q) + q.r := by
      calc nrm F (zf G j q.t) = nrm F ((zf G j q.t - cen q) + cen q) := by rw [sub_add_cancel]
        _ ≤ _ := (nrm_add_le F _ _).trans (by linarith)
    have hgc : (c.g : ℝ) * nrm F (cen q) ≤ c.decay.α * c.tail - c.g * q.r := by
      have h : ((c.g ^ 2 * quadForm n c.decay.P (ratOfZ q.D q.c) : ℚ) : ℝ) ≤
          (((c.decay.α * c.tail - c.g * q.r) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
      push_cast at h
      rw [nrm_sq_eq hF, ← mul_pow] at h
      have he' : (0 : ℝ) ≤ c.decay.α * c.tail - c.g * q.r := by exact_mod_cast he
      exact (pow_le_pow_iff_left₀ (by positivity) he' two_ne_zero).1 h
    refine (tail_bound hF hI hγ hg hR hT).trans ?_
    change _ ≤ ((c.tail : ℚ) : ℝ)
    rw [div_le_iff₀ hα]
    nlinarith
  | q' :: qs, q, hok, hq0, hz => by
    rw [rows_cons, Bool.and_eq_true] at hok
    obtain ⟨hs, hr⟩ := hok
    obtain ⟨hH, hD, hδ, hchk⟩ := stepZ_spec hc hs
    set H := q'.t - q.t with hHdef
    have hH' : (0 : ℝ) < H := by exact_mod_cast hH
    have htt : (q.t : ℝ) + H = q'.t := by rw [hHdef]; push_cast; ring
    -- the next enclosure
    have hz' : nrm F (zf G j q'.t - cen q') ≤ q'.r := by
      have := taylorStep_nrm_le hF hI c.order hH.le hz hδ hchk
      rw [← zf_add, htt] at this
      have h2 : (q.r : ℝ) + ((q'.r - q.r : ℚ) : ℝ) = q'.r := by push_cast; ring
      exact this.trans h2.le
    -- the omitted term
    have hq : nrm F (((H : ℝ) ^ c.order / c.order.factorial) •
        (G.toSystem.A ^ c.order *ᵥ cen q)) ≤ ((q'.r - q.r : ℚ) : ℝ) := by
      have hQ := (realOfList_taylor n G.A H c.order (ratOfZ q.D q.c)).2
      have hd0 := hI.posSemidef.dotProduct_mulVec_nonneg (realOfList n (vecLin n 1 (-1)
        (taylor n G.A H c.order (ratOfZ q.D q.c)).1 (ratOfZ q'.D q'.c)))
      rw [star_trivial, ← cast_quadForm] at hd0
      have h : ((quadForm n c.decay.P (taylor n G.A H c.order (ratOfZ q.D q.c)).2 : ℚ) : ℝ) ≤
          (((q'.r - q.r) ^ 2 : ℚ) : ℝ) := by
        have : quadForm n c.decay.P (taylor n G.A H c.order (ratOfZ q.D q.c)).2 ≤
            (q'.r - q.r) ^ 2 := by
          have h0 : (0 : ℚ) ≤ quadForm n c.decay.P (vecLin n 1 (-1)
              (taylor n G.A H c.order (ratOfZ q.D q.c)).1 (ratOfZ q'.D q'.c)) := by
            exact_mod_cast hd0
          nlinarith [hchk, h0]
        exact_mod_cast this
      rw [nrm_sq_eq hF, hQ] at h
      have hδ' : (0 : ℝ) ≤ ((q'.r - q.r : ℚ) : ℝ) := by exact_mod_cast hδ
      rw [Rat.cast_pow] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ' two_ne_zero).1 h
    obtain ⟨hup, hlow, hup'⟩ := step_bounds (o := o) hF hI hγ hg hH' c.order hz hq
    rw [htt] at hup hlow hup'
    have hr' : (q.r : ℝ) + ((q'.r - q.r : ℚ) : ℝ) = q'.r := by push_cast; ring
    rw [hr'] at hup hlow hup'
    obtain ⟨tN, htN, hT, hL⟩ := rows_sound qs q' hr (by linarith) hz'
    -- the sums of the step
    set outs := (taylorOutZAux n c.z.A (c.z.a * H.den) H.num c.co 0 c.order q.c []).outs
    set y := c.outVal (c.z.a * H.den) q.D
    have hlen : outs.length = c.order := length_outs_taylorOutZAux c.order 0 q.c []
    have hpos : 0 < c.z.a ∧ 0 < c.cd := by
      simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1.1.1.1, hc.1.1.1.2⟩
    have hepos : (0 : ℤ) < c.z.a * H.den := by
      have := hpos.1; have := H.den_pos; positivity
    obtain ⟨b1, b2, b3⟩ := c.polySums_eq hepos hD hpos.2 hlen H
    have hy : ∀ i ∈ Finset.range c.order, (y i (outs.getD i 0) : ℝ) = yt G o H (cen q) i :=
      fun i hi => outVal_eq hc hD (Finset.mem_range.1 hi)
    have hmid : ((idxSum (fun i o => y i o * (H / (i + 1))) 0 outs : ℚ) : ℝ) =
        ∑ i ∈ Finset.range c.order, yt G o H (cen q) i * (H / (i + 1)) := by
      rw [idxSum_eq, hlen]
      push_cast
      exact Finset.sum_congr rfl fun i hi => by simp only [zero_add]; rw [hy i hi]
    have habs : ((idxSum (fun i o => |y i o| * (H / (i + 1))) 0 outs : ℚ) : ℝ) =
        ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| * (H / (i + 1)) := by
      rw [idxSum_eq, hlen]
      push_cast
      exact Finset.sum_congr rfl fun i hi => by simp only [zero_add]; rw [hy i hi]
    have hs1 : ((idxSum (fun i o => |y i o|) 0 outs : ℚ) : ℝ) =
        ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| := by
      rw [idxSum_eq, hlen]
      push_cast
      exact Finset.sum_congr rfl fun i hi => by simp only [zero_add]; rw [hy i hi]
    have hupS : (((c.stepZ n q q').up : ℚ) : ℝ) ≥ ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| := by
      simp only [stepZ]
      rw [← hHdef]
      split_ifs with hcond
      · rw [b3] at hcond
        rw [b1]
        have hcond' : ∑ i ∈ Finset.range c.order, |yt G o H (cen q) i| ≤
            2 * |yt G o H (cen q) 0| := by
          rcases Nat.eq_zero_or_pos c.order with h0 | h0
          · simp only [h0, Finset.range_zero, Finset.sum_empty]; positivity
          · have := hy 0 (Finset.mem_range.2 h0)
            have hc' : ((idxSum (fun i o => |y i o|) 0 outs : ℚ) : ℝ) ≤
                ((2 * |y 0 (outs.getD 0 0)| : ℚ) : ℝ) := by exact_mod_cast hcond
            push_cast at hc'
            rw [this] at hc'
            rw [← hs1]
            exact_mod_cast hc'
        push_cast
        rw [hmid]
        linarith [hup' hcond']
      · rw [b2]
        push_cast
        rw [habs]
        linarith [hup]
    have hlowS : (((c.stepZ n q q').low : ℚ) : ℝ) ≤ ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| := by
      have hnn : 0 ≤ ∫ t in (q.t : ℝ)..q'.t, |hk G o j t| :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
      simp only [stepZ]
      rw [← hHdef, b1]
      push_cast
      rw [hmid]
      exact max_le hnn (by linarith [hlow])
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => |hk G o j t|) volume a b :=
      fun a b => continuous_hk.abs.intervalIntegrable a b
    refine ⟨tN, by linarith, fun T hTN => ?_, ?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ q'.t) (hint _ T), rows_cons]
      push_cast
      linarith [hT T hTN]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ q'.t) (hint _ tN), rows_cons]
      push_cast
      linarith [hlowS]

end Rows

/-- The real center of an accepted first point is `B eⱼ`. -/
private theorem cen_head {q : L1Point}
    (h : ratOfZ q.D q.c = List.ofFn fun i : Fin n => (G.B.getD i []).getD j 0) :
    cen q = G.toSystem.B *ᵥ Pi.single j 1 := by
  funext i
  rw [cen, h, mulVec_single_one]
  simp [realOfList, ofList_apply, RatLTI.toSystem, ofLists_apply, List.getD_eq_getElem?_getD]

/-- **Soundness of the `L¹` checker.** If the kernel accepts `c` for the model `G`, the output
`o`, the input `j` and the bounds `lo`, `hi`, then the entry `h t = (C exp (t A) B) o j` of the
response kernel of the real system of `G` is integrable on `(0, ∞)`, and
`lo ≤ ∫₀^∞ |h t| dt ≤ hi`. -/
theorem sound {lo hi : ℚ} (h : c.check G o j lo hi = true) :
    IntegrableOn (fun t => G.toSystem.responseKernel t o j) (Ioi 0) ∧
      (lo : ℝ) ≤ ∫ t in Ioi 0, |G.toSystem.responseKernel t o j| ∧
      ∫ t in Ioi 0, |G.toSystem.responseKernel t o j| ≤ hi := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hg⟩, hγ⟩, hc⟩, hhead⟩, hsums⟩ := h
  have hI := DecayCert.decayInequalities hd
  obtain ⟨F, hF⟩ := hI.posSemidef.exists_dotProduct_mulVec_eq_norm_sq
  cases hp : c.points with
  | nil => rw [hp] at hhead; simp [headOk] at hhead
  | cons q qs =>
    rw [hp] at hhead hsums
    simp only [headOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhead
    obtain ⟨⟨ht0, hr0⟩, hcen⟩ := hhead
    obtain ⟨hok, hup, hlo⟩ : (c.rows n (q :: qs)).ok = true ∧ (c.rows n (q :: qs)).up ≤ hi ∧
        lo ≤ (c.rows n (q :: qs)).low := by
      revert hsums
      cases c.rows n (q :: qs)
      simp only [sumsOk, Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => ⟨h.1.1, h.1.2, h.2⟩
    have hz : nrm F (zf G j q.t - cen q) ≤ q.r := by
      rw [cen_head hcen, ht0]
      simp [zf, nrm, hr0]
    obtain ⟨tN, htN, hT, hL⟩ := rows_sound hF hI hγ hg hc qs q hok (by simp [ht0]) hz
    rw [ht0, Rat.cast_zero] at htN hT hL
    have hfun : (fun t => |G.toSystem.responseKernel t o j|) = fun t => |hk G o j t| := by
      funext t; rw [responseKernel_apply]
    obtain ⟨hint, hle⟩ := integrableOn_Ioi_and_integral_le_of_intervalIntegral_le
      (g := fun t => |hk G o j t|) (fun _ => abs_nonneg _)
      (fun T => continuous_hk.abs.integrableOn_Ioc) (I := (c.rows n (q :: qs)).up)
      (eventually_ge_atTop tN |>.mono hT)
    have hint' : IntegrableOn (fun t => G.toSystem.responseKernel t o j) (Ioi 0) := by
      refine hint.mono' (G.toSystem.continuous_responseKernel_apply o j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, responseKernel_apply]
    refine ⟨hint', ?_, ?_⟩
    · rw [hfun]
      refine le_trans (by exact_mod_cast hlo) (hL.trans ?_)
      rw [intervalIntegral.integral_of_le htN]
      exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        Ioc_subset_Ioi_self.eventuallySubset
    · rw [hfun]
      exact hle.trans (by exact_mod_cast hup)

end L1Cert

end Cslib.LinearAlgebra
