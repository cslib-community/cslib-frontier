<a id="barakdvirwigdersonyehudayoff2011"></a>
## barakdvirwigdersonyehudayoff2011

Boaz Barak, Zeev Dvir, Avi Wigderson, and Amir Yehudayoff.
"Rank Bounds for Design Matrices with Applications to Combinatorial Geometry and Locally Correctable Codes."
*Proceedings of the Forty-Third Annual ACM Symposium on Theory of Computing (STOC 2011)*, 519--528, 2011.
BibTeX key `BarakDvirWigdersonYehudayoff2011`.
Cited via [Dvir, Saraf, and Wigderson](#dvirsarafwigderson2014) (arXiv:1211.0330v1, Section 2, Corollary 2.4, p. 8, and Section 3.1, Lemmas 3.1 and 3.3, pp. 9--10) for the `ℓ₂`-norm matrix scaling corollary and the cover-based design-matrix scaling framework; the STOC 2011 proceedings text itself was not separately inspected.
`CslibFrontier/Foundations/LinearAlgebra/Matrix/MatrixScaling.lean` proves squared `ℓ₂` norm bounds for real matrices with Property-S and a positive column count (`Cslib.LinearAlgebra.MatrixScaling.exists_l2_scaling_of_propertyS`), with Corollary 2.4 as historical background.
The proof applies `exists_scaling_of_propertyS` to the entrywise squares and takes square roots of the positive scaling factors.

<a id="brakensiekconlonguruswamiheniesankar2026"></a>
## brakensiekconlonguruswamiheniesankar2026

Joshua Brakensiek, David Conlon, Venkatesan Guruswami, Xiaoyu He, Jiaxi Nie, Maya Sankar, and Hung-Hsun Hans Yu.
"Upper Bounds for CSP Non-redundancy via Locally Decodable Codes." arXiv:2610.38664v1 [cs.DM], 28 October 2026, https://arxiv.org/abs/2610.38664 . BibTeX key `BrakensiekConlonGuruswamiHeNieSankar2026`.
Checked directly against arXiv:2610.38664v1 on 2026-12-20: Section 2.2 (pp. 6--9), covering Definition 2.7 (simple 2-query linear LDC, p. 6), Definition 2.8 (simple 2-query linear LCC, p. 7), Lemma 2.9 (`k ≤ log₂ n / δ`, pp. 7--8), Lemma 2.10 (`(3, k, 3)`-design rank bound `n - 18 n / k`, p. 9), and Lemma 2.11 (`k ≤ 36 / δ` over `ℝ`, p. 9).
`CslibFrontier/Foundations/Data/Code/TwoQueryLinearLDC.lean` formalizes Definitions 2.7--2.8 (`SimpleTwoQueryLinearLDC`, `SimpleTwoQueryLinearLCC`) and proves Lemma 2.9 over arbitrary fields (`messageLength_le_log_div_delta_of_simpleTwoQueryLinearLDC`) and Lemma 2.11 over `ℝ` (`messageLength_le_of_simpleTwoQueryLinearLCC_real`).
In `SimpleTwoQueryLinearLDC`, the formalization omits the unused self-avoidance restriction `i ∉ e` on `M_i`, strictly strengthening Lemma 2.9 and directly admitting the exact `δ = 1` Hadamard tightness witness on `𝔽₂^k` remarked on p. 8.
In the proof of Lemma 2.9 on p. 8, the preprint invokes concavity of `log₂` in the wrong direction for `∑ |V_{ℓ_i}| log₂ |V_{ℓ_i}|` (which is convex, not concave); the formalization repairs the `t ≥ 2` component-merging step via a two-case binary-entropy argument (`max_i a_i ≤ A / 2` versus `max_i a_i > A / 2`, using `Real.convexOn_mul_log` and the fact that no edge of `M_s` stays within a single `G_{s-1}`-component), preserving Eq. (1) and Lemma 2.9 verbatim.
`CslibFrontier/Foundations/LinearAlgebra/Matrix/DesignMatrixRank.lean` formalizes Lemma 2.10 as `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_of_isDesignMatrix_three_three`.

<a id="dvirsarafwigderson2014"></a>
## dvirsarafwigderson2014

Zeev Dvir, Shubhangi Saraf, and Avi Wigderson.
"Improved Rank Bounds for Design Matrices and a New Proof of Kelly's Theorem."
*Forum of Mathematics, Sigma* 2, Paper No. e4, 24 pp., 2014; arXiv:1211.0330v1 [math.CO], 2 November 2012, https://arxiv.org/abs/1211.0330 . BibTeX key `DvirSarafWigderson2014`.
Checked directly against arXiv:1211.0330v1 on 2026-12-20: Section 1.1 (Definition 1.1, Theorem 1.3, and Corollary 1.4, p. 2), Section 2 (Definitions 2.1--2.2, Theorem 2.3, and Corollary 2.4, pp. 7--8), and Section 3 (Lemmas 3.1, 3.3, 3.4, and 3.5, and the proof of Theorem 1.3, pp. 9--12).
`CslibFrontier/Foundations/LinearAlgebra/Matrix/MatrixScaling.lean` develops diagonal scaling and Property-S (Definitions 2.1--2.2) and proves `exists_scaling_of_propertyS`, an approximate scaling result with Theorem 2.3 as historical background, giving positive row and column factors with row sums at most `1 + ε` and column sums at least `m / n - ε` for every `ε > 0` and every nonnegative real `m × n` matrix with Property-S and `n > 0`.
With the complex result in Corollary 2.4 as historical background, `exists_l2_scaling_of_propertyS` gives positive row and column factors for every `ε > 0` and every real `m × n` matrix with Property-S and `n > 0`, with scaled squared row `ℓ₂` norms at most `1 + ε` and squared column `ℓ₂` norms at least `m / n - ε`.
`CslibFrontier/Foundations/LinearAlgebra/Matrix/DesignMatrixRank.lean` formalizes Definition 1.1 (`IsDesignMatrix`), Lemma 3.1 (`exists_qCover_propertyS`), Lemma 3.3 (`exists_l2_scaling_of_cover_propertyS`), Lemma 3.4 (`sum_offDiag_gram_sq_le`, `sum_offDiag_gram_sq_le_of_row_support_le`), Lemma 3.5 for real Gram matrices (`rank_ge_of_gram_diag_ge`, reusing `Cslib.ForMathlib.Matrix.sq_trace_le_rank_mul_trace_sq`), Theorem 1.3 (`rank_ge_div_of_isDesignMatrix_mt`, `rank_ge_of_isDesignMatrix_mt`), and Corollary 1.4 (`rank_ge_div_of_isDesignMatrix`, `rank_ge_of_isDesignMatrix`) over `ℝ`.

<a id="dvirshpilka2005"></a>
## dvirshpilka2005

Zeev Dvir and Amir Shpilka.
"Locally Decodable Codes with 2 Queries and Polynomial Identity Testing for Depth 3 Circuits."
*Proceedings of the Thirty-Seventh Annual ACM Symposium on Theory of Computing (STOC 2005)*, 592--601, 2005.
BibTeX key `DvirShpilka2005`.
Cited via [Brakensiek, Conlon, Guruswami, He, Nie, Sankar, and Yu](#brakensiekconlonguruswamiheniesankar2026) (arXiv:2610.38664v1, Section 2.2, pp. 6--7) as the origin of the reduction to simple 2-query linear LDCs and the logarithmic message-length bound over arbitrary fields; the STOC 2005 text itself was not separately inspected.

<a id="rothblumschneider1989"></a>
## rothblumschneider1989

Uriel G. Rothblum and Hans Schneider.
"Scaling of Matrices Which Have Prespecified Row Sums and Column Sums via Optimization."
*Linear Algebra and its Applications* 114--115, 737--764, 1989.
BibTeX key `RothblumSchneider1989`.
Cited via [Dvir, Saraf, and Wigderson](#dvirsarafwigderson2014) (arXiv:1211.0330v1, Section 2, Theorem 2.3, p. 8) for the connection between Property-S scaling and approximate scaling with prescribed row and column sums in Theorem 3 of the original paper.
The original source check for this entry used the secondary account.
`CslibFrontier/Foundations/LinearAlgebra/Matrix/MatrixScaling.lean` proves exact positive-matrix scaling (`Cslib.LinearAlgebra.MatrixScaling.exists_exact_scaling_of_pos`) and, with Rothblum and Schneider's Theorem 3 as historical background, proves approximate scaling (`Cslib.LinearAlgebra.MatrixScaling.exists_scaling_of_propertyS`) for nonnegative real matrices with Property-S and a positive column count using Farkas's lemma (`Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff`), finite layer-cake summation, and positive regularization with exact scaling obtained by minimizing the exponential potential.
