<a id="lempelweinberger1988"></a>
## lempelweinberger1988

Abraham Lempel and Marcelo J. Weinberger.
"Self-Complementary Normal Bases in Finite Fields."
*SIAM Journal on Discrete Mathematics*, 1(2):193-198, 1988 (bibliography key `LempelWeinberger1988`, https://doi.org/10.1137/0401021).
Bibliographic metadata and the SIAM abstract were verified directly on `epubs.siam.org` (which states that `GF(q^n)` over `GF(q)` admits a self-complementary normal basis if and only if `n` is odd, or `n = 2 mod 4` and `q` is even); the full PDF is paywalled so internal printed theorem and section numbers remain unverified.
`CslibFrontier/Foundations/FieldTheory/Finite/SelfDualNormalBasis.lean` formalizes the `q = 2` binary specialization (`Cslib.exists_isSelfDualNormalElem_iff`, `(∃ β : F, IsSelfDualNormalElem F β) ↔ ¬ 4 ∣ Module.finrank (ZMod 2) F`), registered in `CslibFrontierResults/Entries/SelfDualNormalBasis.lean` (`review := .recorded`).
`CslibFrontier/Foundations/FieldTheory/Finite/TrinomialSelfDualBasis.lean` provides an independent closed-form self-dual normal generator for `Cslib.TrinomialField t` without claiming a numbered theorem endpoint in `LempelWeinberger1988`.
