<a id="strassen1988"></a>
## strassen1988

Volker Strassen.
"The asymptotic spectrum of tensors."
*Journal für die reine und angewandte Mathematik*, 384:102–152, 1988 (bibliography key `Strassen1988`). https://doi.org/10.1515/crll.1988.384.102 . Secondary citation, cited via arXiv:2611.34664v1; original journal text not separately inspected (cited via Section 2, p. 12 and Section 2.5, p. 20 of `VranaZuiddam2026` for the Archimedean Strassen semiring axiom (2.5), compactness Corollary 2.6, and duality Theorem 3.8).
`CslibFrontier/Foundations/Algebra/StrassenSpectrum.lean` formalizes `StrassenSemiring`, `SpectralPoint`, compactness `SpectralPoint.instCompactSpace`, and the conditional duality interval `evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality`.

<a id="vranazuiddam2026"></a>
## vranazuiddam2026

Péter Vrana and Jeroen Zuiddam.
"The asymptotic spectrum of tensors is connected." arXiv:2611.34664v1 [cs.CC], 25 November 2026, https://arxiv.org/abs/2611.34664 (bibliography key `VranaZuiddam2026`).
Checked directly against arXiv:2611.34664v1 (Section 2, pp. 12–20: Section 2 intro, p. 12; Section 2.1, Definitions 2.1–2.2 and Equation (2), pp. 12–13; Section 2.2, Definition 2.3, Theorem 2.4, and Lemmas 2.5–2.6, pp. 14–16; Section 2.3, Definition 2.7 and Lemma 2.9, pp. 16–17; Section 2.4, pp. 17–19, including Theorem 2.10 on p. 18 and Corollaries 2.11–2.13 on pp. 18–19; Section 2.5 and Corollary 2.14, pp. 19–20).
`CslibFrontier/Foundations/Algebra/StrassenSpectrum.lean` formalizes the general abstract Section 2 engine: `StrassenSemiring`, `SpectralPoint` with its compact Hausdorff pointwise-convergence topology, `IsADecomp`, `aLength`, `IsADecomposable` with Fekete limit Equation (2), `IsAGood`, `wSubrank`, `wRank`, `spectralVal`, all six parts of Theorem 2.4 (`spectralPointOfAGood`), `HasACoverProperty`, `geomAvg`, Lemma 2.9 (`isAGood_geomAvg_of_hasACoverProperty`), all six parts of Theorem 2.10 (`spectralInterp`, `continuous_spectralInterp`, `continuous_spectralInterp_joint`), Corollaries 2.11–2.13 (`isPathConnected_evalTuple`, `evalImage_eq_Icc`, `contractibleSpace_spectralPoint`, `restrictAHomeomorph`, `convex_log_evalA`), and Section 2.5 (`subrank`, `rank`, `asymptoticSubrank`, `asymptoticRank`, Fekete limits, `log_spectralInterp_convexOn`, `spectralInterp_le_geomAvg`, and Corollary 2.14 `evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality`).

<a id="wigdersonzuiddam2026"></a>
## wigdersonzuiddam2026

Avi Wigderson and Jeroen Zuiddam.
"Asymptotic spectra: Theory, applications, and extensions."
*Bulletin of the American Mathematical Society*, 63(2):199–331, 2026 (bibliography key `WigdersonZuiddam2026`). https://doi.org/10.1090/bull/1880 . Secondary citation, cited via arXiv:2611.34664v1; original text not separately inspected (cited via Section 2.5, p. 20 of `VranaZuiddam2026` for Definition 3.27 and Corollaries 3.30–3.31).
`CslibFrontier/Foundations/Algebra/StrassenSpectrum.lean` formalizes `IsGapped` and the conditional duality interval `evalImage_eq_Icc_asymptoticSubrank_asymptoticRank_of_duality` citing these external duality endpoint identities as explicit hypotheses.
