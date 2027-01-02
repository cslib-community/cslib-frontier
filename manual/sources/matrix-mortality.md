# Matrix mortality in dimension two

<a id="anthropiccryptonotes2026matrixmortality"></a>
## anthropiccryptonotes2026matrixmortality

Anthropic, *Mortality of 2 × 2 Integer Matrices Is Undecidable*, crypto-notes note 000191 at commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` (bibliography key `AnthropicCryptoNotes2026MatrixMortality`).
The PDF SHA-256 is `0b38cd8d0ae193d7dac09c5278d6e6c835b554c0ce3bad93f62a265cbc7bc919`.
Theorem 1.1 (p. 1) states that some finite set `S` of 2 × 2 integer matrices of positive determinant makes it undecidable, given a 2 × 2 integer matrix `R` of rank one, whether `S ∪ {R}` is mortal.
Section 3 (p. 6) bounds `S` by `4r + 8` matrices for a machine with `r` rules and counts at most 1,517 matrices with `R` for the universal machine of Quartz, Shevchenko, De Sterck and Liu.
The proof reduces from Minsky's two-counter machines: one rational number records a walk in the plane, and four primes show that the marks of a wrong walk cannot cancel.
Section 2.1 (pp. 2–3) quotes the rank-one observation of Bournez and Branicky and gives three matrices that are mortal exactly when the Collatz iteration takes `n` to `1`.
Its Lean states the title theorem as `MortalityUndecidable` over lists of 2 × 2 integer matrices, with the standard axioms only; a scan at the pinned commit found no `sorry`, `axiom` or `native_decide` in the note's files, and the Minsky theorem comes from the shared library of crypto-notes, which was not audited here.
The Lean statement `FixedSetMortality` does not assert that the image of `R` is fixed, although the construction fixes it.
[Basic.lean](../../CslibFrontier/Computability/MatrixMortality/Basic.lean) proves the rank-one conversion `isMortal_append_map_vecMulVec_iff` (the note's `mortal_iff_exists_product`, extended to several rank-one matrices with a common column).
[Collatz.lean](../../CslibFrontier/Computability/MatrixMortality/Collatz.lean) proves the Collatz example as `isMortal_collatzMatrices_iff` for every `n : ℕ`, as the note's Lean does, where the text says positive `n`.
The undecidability theorems themselves are not formalized here.

<a id="quartzshevchenkodesterckliu2026"></a>
## quartzshevchenkodesterckliu2026

Thanin Quartz, Ivan O. Shevchenko, Hans De Sterck and Jun Liu, *Mortality Is Undecidable for 2 × 2 Integer Matrices*, [arXiv:2611.06562v1](https://arxiv.org/abs/2611.06562v1), 4 November 2026 (bibliography key `QuartzShevchenkoDeSterckLiu2026`).
The PDF SHA-256 is `f76fa3b194e0ab2a4a6adeb566b2076c65f2c461bb6580e264aa14cf8d3071d9`.
Theorem 1.1 (p. 1) gives a prime `p`, a fixed finite family `G` of nonsingular 2 × 2 integer matrices with determinants `±p` and a fixed rational line `L` such that mortality of `G ∪ {R}` is undecidable for nonzero rank-one integer matrices `R` with image `L`.
Corollary 1.2 (p. 1) makes `G` exactly 5,798 distinct matrices, so mortality is undecidable for families of exactly 5,799 matrices; the companion Lean takes `p = 51859`.
The proof reduces from a fixed universal two-counter machine through a reversed one-counter program, storing the counter as the period of a base-`p` expansion so that every wrong step leaves `p` in the denominator.
Lemma 3.1 (p. 4, proved in Appendix A, p. 13) is the rank-one conversion for `G ⊆ GL₂(ℚ)`, phrased as reachability `W(s) = t` of rational lines.
The companion Lean at `github.com/j49liu/matrix_mortality_lean` commit `aada88d44685f75d360fd2ca273563d97ab354d2` is about 2.9 MB; a text scan found no `sorry`, `axiom` declaration or `native_decide`, and its axiom audit was not run here.
[Basic.lean](../../CslibFrontier/Computability/MatrixMortality/Basic.lean) proves Lemma 3.1 in the bilinear form `u ⬝ᵥ (W *ᵥ v) = 0`, for any dimension, a commutative domain and matrices that need not be invertible.
The undecidability theorem itself is not formalized here.
