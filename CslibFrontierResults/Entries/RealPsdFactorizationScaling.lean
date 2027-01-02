/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PsdFactorizationScaling

/-!
# Real PSD factorization scaling and low-degree matrix square approximation

## Attribution

Registers theorems from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.PsdFactorizationScaling` (Samuel Schlesinger)
using `CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
-/

register_result "lrs-psd-factorization-rescaling" where
  title := "Factorization rescaling for real positive semidefinite factorizations"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Lemma 2.1 (Factorization rescaling)",
      locator := "arXiv:1411.6317v1, Section 2.2, p. 14 (and proof of Theorem 3.3, Section 3.1, \
        p. 18)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_balanced_realPsdFactorization
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "Real symmetric r x r PSD factorizations (RealPsdFactorization M r, \
    HasRealPsdFactorization M r) for finite row index m ([Finite m]), arbitrary column index n, \
    and any B >= 0 with M i j <= B for all i, j (entrywise nonnegativity 0 <= M i j follows from \
    HasRealPsdFactorization M r; instantiating B = ||M||_infty recovers the finite-matrix bound, \
    and r = 0 or B = 0 are handled uniformly). Produces a size-r real PSD factorization G with \
    G.left i <= (r^2 * B) • 1 (equivalent to Euclidean operator norm ||G.left i|| <= r^2 * B via \
    posSemidef_opNorm_le_iff) and Tr(G.right j) <= 1 (equivalent to trace norm ||G.right j||_* \
    <= 1 for PSD matrices). Formalizes the normalized existence statement used in the proof of \
    Theorem 3.3 (p. 18), avoiding the typographical sup (for inf) and N_{ij} (for M_{ij}) in the \
    printed inline definition of gamma_r(M) on p. 14. LeeRaghavendraSteurer2015 attributes \
    Lemma 2.1 to Briet, Dadush, and Pokutta ([BDP13]; not separately inspected here)."

register_result "lrs-psd-factorization-scaling" where
  title := "Approximate scaling of real positive semidefinite factorizations"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Theorem 3.3 (psd factorization scaling)",
      locator := "arXiv:1411.6317v1, Section 3.1, pp. 18-19" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_scaledRealPsdFactorization
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.ScaledRealPsdFactorization.opNorm_left_le,
    Cslib.ForMathlib.Matrix.ScaledRealPsdFactorization.right_le_smul_uniform
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "Real symmetric r x r PSD matrices (Matrix (Fin r) (Fin r) R), matching \
    LeeRaghavendraSteurer2015 Definition 1.7 (p. 8) and Section 3.1 (p. 18, A_i, B_j in \
    R^{r x r}). Assumes [Fintype m] [Nonempty m] (matching [p] with p >= 1 so the uniform row \
    E_i P_i is defined), arbitrary column index n (including empty n), HasRealPsdFactorization \
    M r (which implies 0 <= M i j), any upper bound B with M i j <= B for all i, j (0 <= B is \
    derived internally whenever n is nonempty), and 0 < eta <= 1. Returns Nonempty \
    (ScaledRealPsdFactorization M r B eta) giving PSD families P_i = S.left i and Q_j = S.right j \
    satisfying all four items of Theorem 3.3: (1) M i j <= Tr(P_i Q_j) <= M i j + eta * B \
    (le_trace_mul, trace_mul_le); (2) E_i P_i = 1 (expect_left); (3) P_i <= (2 * r^2 / eta) • 1 \
    (left_le), whence ||toEuclideanCLM P_i|| <= 2 * r^2 / eta \
    (ScaledRealPsdFactorization.opNorm_left_le); (4) Tr(Q_j) <= B * (eta + r^2) (trace_right_le, \
    strictly stronger than printed Item 4), whence Q_j <= (B * (eta + r^2) * r) • \
    uniformDensityMatrix (Fin r) (ScaledRealPsdFactorization.right_le_smul_uniform). Variant \
    relative to printed Theorem 3.3: parameterized by any factorization size r witnessing \
    HasRealPsdFactorization M r rather than fixing r = rk_psd(M) (instantiating at r = \
    (realPsdRank M).toNat for any finite nonnegative matrix M recovers rk_psd(M) verbatim) and by \
    any upper bound B rather than fixing ||M||_infty (instantiating B = ||M||_infty recovers the \
    printed statement verbatim); also handles r = 0, B = 0, and empty n uniformly."

register_result "lrs-single-test-density-matrix-approx" where
  title := "Single-test low-degree polynomial-square approximation of real density matrices"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Theorem 3.4 (Density matrix approximation)",
      locator := "arXiv:1411.6317v1, Section 3.1, p. 20" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_poly_trace_mul_polySqState_le
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.isRealDensityMatrix_polySqState
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "Finite-dimensional real inner-product space indexed by [Fintype i] [DecidableEq i], \
    real symmetric test matrix F (F.IsHermitian), real density matrix Q (IsRealDensityMatrix Q, \
    which forces Nonempty i), natural-logarithm relative entropy realRelativeEntropy Q \
    (uniformDensityMatrix i) (using Real.log 0 = 0 off-support, matching pp. 11-12), and \
    Euclidean operator norm ||toEuclideanCLM F||. For every epsilon > 0, produces a univariate \
    polynomial p : Polynomial R with p.natDegree <= Nat.ceil (44 * (1 + S(Q || U)) * (||F|| / \
    epsilon)), (aeval F p).PosDef, 0 < Tr(p(F)^2) (so polySqState p F = Tr(p(F)^2)^{-1} • \
    (p(F) * p(F)) is a real density matrix by isRealDensityMatrix_polySqState), and \
    Tr(F * polySqState p F) <= Tr(F * Q) + epsilon. Variant relative to printed Theorem 3.4: \
    replaces k <= O((1 + S(Q || U)) * ||F|| / epsilon) with the explicit constant 44 wrapped in \
    Nat.ceil (equal to 0 at ||F|| = 0, giving 1 when 0 < 44 * (1 + S(Q || U)) * (||F|| / \
    epsilon) < 1 even though the proof selects degree 0 whenever 4 * ||F|| <= epsilon, and at \
    most 88 * (1 + S(Q || U)) * (||F|| / epsilon) once that product is at least 1). Establishes \
    Theorem 3.4 (p. 20) only; Theorem 4.1 (Section 4.1, p. 24), which sharpens the additive term \
    to O(log(1 / epsilon) / log log(1 / epsilon)) for epsilon in (0, 1/2) and asserts uniform \
    dependence of p on (epsilon, ||F||, S(Q || U)), remains open."

register_result "lrs-gibbs-variational-single-test" where
  title := "Gibbs-state single-test variational upper bound for real density matrices"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Lemma 4.2",
      locator := "arXiv:1411.6317v1, Section 4.1, p. 24" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.trace_mul_gibbsState_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "For [Fintype i] [DecidableEq i], any real symmetric matrix F (F.IsHermitian), any \
    real density matrix Q (IsRealDensityMatrix Q), and any lam > 0, proves \
    Tr(F * gibbsState ((-lam) • F)) <= Tr(F * Q) + realRelativeEntropy Q (uniformDensityMatrix \
    i) / lam. Makes explicit the lam > 0 positivity used in the printed proof on p. 24 and \
    states the sharper S(Q || U) / lam bound directly, immediately implying the printed + \
    epsilon bound whenever epsilon > 0 and lam >= S(Q || U) / epsilon."

register_result "lrs-gibbs-poly-square-trace-norm" where
  title := "Trace-norm error of polynomial-square Gibbs approximations from scalar error"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Lemma 4.3",
      locator := "arXiv:1411.6317v1, Section 4.1, pp. 24-25" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.traceNorm_gibbsState_sub_polySqState_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "For [Fintype i] [DecidableEq i] [Nonempty i], any real symmetric matrix F \
    (F.IsHermitian) whose eigenvalues lie in Set.Icc a b, any univariate polynomial p, and any \
    delta < 1 with |exp(x / 2) - p.eval x| <= delta * exp(x / 2) on Set.Icc a b (0 <= delta is \
    derived internally), proves (aeval F p).PosDef, 0 < Tr(p(F)^2), and \
    ((gibbsState F - polySqState p F).map Complex.ofReal).traceNorm <= 6 * delta (the complex \
    trace norm of a real symmetric matrix equals the real Schatten-1 norm sum |lambda_i|). \
    Variants relative to printed Lemma 4.3: (a) requires strict delta < 1 rather than printed \
    delta in (0, 1], correcting the boundary case delta = 1 where p = 0 satisfies (4.1) while \
    Tr(p(F / 2)^2) = 0 leaves (4.2) undefined; (b) generalizes [-tau, tau] to an arbitrary \
    eigenvalue interval [a, b]; (c) absorbs the factor 1/2 into p so p approximates exp(x / 2) \
    directly rather than evaluating p(F / 2). The companion Corollary 4.4 (p. 25, with degree \
    3e(||F|| + log(1 / epsilon) / log log(1 / epsilon)) and nonnegative coefficients) is not \
    registered here; exists_poly_traceNorm_gibbsState_sub_polySqState_le is a weaker-degree \
    variant omitting the 1 / log log(1 / epsilon) factor and coefficient-nonnegativity clause."

register_result "lrs-sparse-mirror-descent-gibbs-approx" where
  title := "Sparse Gibbs approximation of real density matrices by matrix mirror descent"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Lemma 4.6 (Sparse approximation by mirror descent, with sign matching \
        Corollary 4.7 eq. (4.20))",
      locator := "arXiv:1411.6317v1, Section 4.2, pp. 27-29 (sign matching p. 30, eq. (4.20))" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_mirrorDescent_gibbs_approx
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "For [Fintype i] [DecidableEq i], Delta > 0, epsilon > 0, any set T of real symmetric \
    matrices (A.IsHermitian) with uniform operator-norm bound ||toEuclideanCLM A|| <= Delta, any \
    real density matrix Q (IsRealDensityMatrix Q), and any positive-definite unit-trace matrix \
    Q_0 (Q_0.PosDef, Q_0.trace = 1), produces t <= Nat.floor ((4 * Delta^2 / epsilon^2) * \
    S(Q || Q_0)) and A : Fin t -> T such that for all B in T, Tr(B * (Q - gibbsState (cfc \
    Real.log Q_0 + min (epsilon / (2 * Delta^2)) (1 / Delta) • sum s, A s))) <= epsilon \
    (equivalent to dual gauge [Q - Q_tilde]_T <= epsilon on nonempty T). Corrections and \
    variants relative to printed Lemma 4.6 (pp. 27-29): (a) corrects the printed minus sign in \
    eq. (4.12) and eq. (4.15) to + (matching Corollary 4.7 eq. (4.20), p. 30), since d/dt \
    S(Q || Q_t) = -Tr(Q d/dt log Q_t); (b) produces a stopping step t <= floor((4 * Delta^2 / \
    epsilon^2) * S(Q || Q_0)) (matching p. 29 stopping at some i in {0, ..., h} with tighter \
    constant 4 vs printed 8) and step size min (epsilon / (2 * Delta^2)) (1 / Delta) (equal to \
    epsilon / (2 * Delta^2) whenever epsilon < 2 * Delta, while t = 0 suffices for 2 * Delta \
    <= epsilon); (c) requires Q_0.PosDef so cfc Real.log Q_0 and S(Q || Q_0) are finite; (d) \
    drops compactness of T in favor of the explicit bound Delta and fixes the printed C typo \
    for T."

register_result "lrs-convex-family-poly-square-approx" where
  title := "Approximation of real density matrices by a polynomial square against convex tests"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Theorem 4.5 (Approximation by a low-degree square)",
      locator := "arXiv:1411.6317v1, Section 4.2, pp. 26 and 29" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_poly_convex_approx
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "For [Fintype i] [DecidableEq i], epsilon > 0, a nonempty convex set T of real \
    symmetric matrices (T.Nonempty, Convex R T, A.IsHermitian) with uniform Euclidean \
    operator-norm bound ||toEuclideanCLM A|| <= Delta for all A in T, and any real density \
    matrix Q (IsRealDensityMatrix Q, forcing Nonempty i), produces F in T and p : Polynomial R \
    with p.natDegree <= Nat.ceil (44 * (1 + realRelativeEntropy Q (uniformDensityMatrix i)) * \
    (Delta / epsilon)), (aeval F p).PosDef, 0 < Tr(p(F)^2), and Tr(B * (Q - polySqState p F)) \
    <= epsilon for all B in T (equivalent to [Q - polySqState p F]_T <= epsilon since \
    T.Nonempty). Variants relative to printed Theorem 4.5 (p. 26): (a) generalizes epsilon in \
    (0, 1/2) to all epsilon > 0 and drops compactness of T in favor of explicit T.Nonempty and \
    uniform bound Delta (setting Delta = Delta(T) = sup_{A in T} ||A|| recovers the printed \
    parameter); (b) writes the normalized square state as polySqState p F = Tr(p(F)^2)^{-1} • \
    (p(F) * p(F)) with proved 0 < Tr(p(F)^2) (matching the proof on p. 29) rather than \
    absorbing Tr(p(F)^2)^{-1/2} into p to assert Tr(p(F)^2) = 1 (scalar rescaling of p \
    preserves natDegree and PosDef and yields Tr(p_tilde(F)^2) = 1 identically); (c) replaces \
    k <= O((1 + S(Q || U)) * Delta(T) / epsilon) with explicit constant 44 inside Nat.ceil \
    (equal to 0 at Delta = 0, giving 1 when 0 < 44 * (1 + S(Q || U)) * (Delta / epsilon) < 1 \
    even though the proof chooses degree 0 whenever 4 * Delta <= epsilon, and at most \
    88 * (1 + S(Q || U)) * (Delta / epsilon) whenever that product is at least 1)."

register_result "lrs-hypercube-low-degree-square-approx" where
  title := "Low-degree matrix-square approximation on the Boolean hypercube"
  topic := "matrix analysis"
  sources := [
    { paper := LeeRaghavendraSteurer2015,
      theorem := "Theorem 2.2 (Approximation by a low-degree square)",
      locator := "arXiv:1411.6317v1, Section 2.2, p. 15" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.exists_lowDegree_square_hypercube_approx
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check \
    (not human review) passed (SOURCE PASS) at commit 21c57e61e87c94eb6127fd4751b0eeaf6c6d7423 \
    against LeeRaghavendraSteurer2015 arXiv:1411.6317v1 (SHA-256 \
    df6ea7e760c17f439588d384e6432f3491961f5ba55948388cf8556d26c970be) on \
    https://github.com/cslib-community/cslib-frontier/pull/25975."
  scope := "Matrix-valued functions on the Boolean hypercube (Fin n -> Bool) -> Matrix (Fin r) \
    (Fin r) R, with entrywise multilinear degree membership Cslib.BitString.lowDegree R (Fin n) \
    D (equivalent to multilinear polynomial degree <= D on {0, 1}^n or {-1, 1}^n, matching \
    Section 2.1 p. 12), Euclidean operator norm ||toEuclideanCLM (Lambda x)||, and quantum-\
    classical density matrix qcDensityMatrix Q = (2^n)^{-1} • blockDiagonal Q on Fin r x (Fin n \
    -> Bool) (equal to U_Q = E_x (e_x e_x^T otimes Q(x)) on p. 15 up to Kronecker-factor order \
    (a, x) <-> (x, a), preserving eigenvalues, uniformDensityMatrix, and realRelativeEntropy). \
    For arbitrary n, r, kappa : Nat (r >= 1 is forced by E_x Tr(Q x) = 1, matching printed \
    k >= 1), Q with (Q x).PosSemidef and E_x Tr(Q x) = 1, any omega : R, and any epsilon > 0, \
    produces a single uniform approximator R (quantified before all tests Lambda) with \
    (R x).PosSemidef, E_x Tr(R x * R x) = 1, entrywise degree in lowDegree R (Fin n) (Nat.ceil \
    (44 * (1 + S(qcDensityMatrix Q || U)) * (omega / epsilon)) * kappa), such that every real \
    symmetric test family Lambda ((Lambda x).IsHermitian, ||toEuclideanCLM (Lambda x)|| <= \
    omega, entrywise degree in lowDegree R (Fin n) kappa) satisfies |E_x Tr(Lambda x * (Q x - \
    R x * R x))| <= epsilon. Variants relative to printed Theorem 2.2 (p. 15): (a) strictly \
    strengthens the test family from PSD matrices S^k_+ to all real symmetric matrices \
    (IsHermitian), subsuming every test in T_{kappa, omega}; (b) generalizes kappa >= 1 and \
    omega > 0 to all kappa : Nat and omega : R; (c) gives the explicit degree bound Nat.ceil \
    (44 * (1 + S(U_Q || U)) * (omega / epsilon)) * kappa (at most (44 * (1 + S(U_Q || U)) * \
    (omega / epsilon) + 1) * kappa) for printed deg(R) / kappa <= O((1 + S(U_Q || U)) * omega / \
    epsilon). Later SDP and PSD-rank lower-bound endpoints (Theorems 1.8, 2.3, 3.1, and 3.2) \
    are outside this module and remain open."
