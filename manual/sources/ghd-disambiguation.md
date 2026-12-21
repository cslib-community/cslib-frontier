<a id="dahiyagoosharmshatamihatamilovettyuan2026"></a>
## dahiyagoosharmshatamihatamilovettyuan2026

Yogesh Dahiya, Mika Göös, Nathaniel Harms, Hamed Hatami, Pooya Hatami, Shachar Lovett, and Weiqiang Yuan.
"Communication Complexity of Disambiguations of Gap Hamming Distance." arXiv:2611.32837v1 [cs.CC], 24 November 2026, https://arxiv.org/abs/2611.32837 (bibliography key `DahiyaGoosHarmsHatamiHatamiLovettYuan2026`).
Checked directly against arXiv:2611.32837v1 (Section 1 notation, p. 3; Section 3, Lemma 3.1, Equations (3)–(5), pp. 5–6; Section 4, Lemma 4.1, p. 7).
[UniformCoupling.lean](../../CslibFrontier/Foundations/Probability/UniformCoupling.lean) formalizes Lemma 3.1 (Marton's sequential maximal uniform coupling `uniformCoupling`, elementary binary entropy bound `binaryEntropy_le_one_sub_sq_div_four`, Equation (4) `biasSumSq_div_four_le_minEntropyDeficit`, Lemma 3.1 (a) `expectedHammingDist_le_sqrt`, Equation (5) collision probability induction `collisionProb_hybridLaw_le`, and Lemma 3.1 (b) Equation (3) `prob_condProb_gt_le`) together with the random-subset expected Hamming distance identity `bernoulliAverage_expectedHammingDist_restrict` and bound `bernoulliAverage_expectedHammingDist_restrict_le` from Lemma 4.1 (p. 7).
[NoiseRectangle.lean](../../CslibFrontier/Foundations/BooleanAnalysis/NoiseRectangle.lean) formalizes the independent-mask coupling identity `noisePairExpect_eq_bernoulliAverage_combine` from Section 4 (p. 7) alongside the hypercontractive single-rectangle deviation bound `abs_rectNoiseCorr_sub_rectUnifProd_le_abs` and the general rectangle-partition noise-correlation theorem `rectPartitionNoiseCorr_bound`.

<a id="marton1986"></a>
## marton1986

Katalin Marton.
"A simple proof of the blowing-up lemma."
*IEEE Transactions on Information Theory*, 32(3):445–446, 1986 (bibliography key `Marton1986`). https://doi.org/10.1109/TIT.1986.1057176 . Secondary citation, cited via arXiv:2611.32837v1; original journal text not separately inspected (cited via Section 3, p. 5 of `DahiyaGoosHarmsHatamiHatamiLovettYuan2026` for the sequential maximal uniform coupling construction).
[UniformCoupling.lean](../../CslibFrontier/Foundations/Probability/UniformCoupling.lean) formalizes the discrete sequential maximal coupling `uniformCoupling` on the Boolean cube.
