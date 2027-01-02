<a id="chattopadhyaygoyalli2016"></a>
## chattopadhyaygoyalli2016

Eshan Chattopadhyay, Vipul Goyal, and Xin Li.
"Non-Malleable Extractors and Codes, with their Many Tampered Extensions."
In *Proceedings of the 48th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2016)*, pages 285-298, ACM, 2016 (bibliography key `ChattopadhyayGoyalLi2016`), https://doi.org/10.1145/2897518.2897547 , and journal version in *SIAM Journal on Computing* 49(5):999-1040, 2020, https://doi.org/10.1137/18M1176622 (paywalled proceedings and journal editions not directly inspected).
Preprint arXiv:1505.00107v1 [cs.CR], 1 May 2015 (51 PDF pages, printed pages 1-50, PDF page = printed page + 1), https://arxiv.org/abs/1505.00107 (SHA-256 `bccca974ddb0367b5664cd35112a8cfa9030a49482011a0ff4bbb77a7e433825`).
Checked firsthand against arXiv:1505.00107v1 on 2027-01-02 UTC: Section 6.3 ("Construction of Some Key Components", printed pp. 28-32 / PDF pp. 29-33), Algorithm 1 `2laExt(x, y, q_i, b)` (printed p. 29 / PDF p. 30), Lemma 6.8 (single-bit flip-flop soundness, statement printed p. 28 / PDF p. 29, proof printed pp. 28-30 / PDF pp. 29-31), Algorithm 2 `nmExt1(x, y, z)` (printed p. 31 / PDF p. 32), and Lemma 6.9 (multi-bit advice correlation breaker, statement printed pp. 30-31 / PDF pp. 31-32, proof via Claims 6.10-6.11 printed pp. 31-32 / PDF pp. 32-33).
[FlipFlopCB.lean](../../CslibFrontier/Probability/Extractor/FlipFlopCB.lean) formalizes the information-theoretic single-bit flip-flop primitive (`flipFlop`, `flipFlop_close_uniform`) and multi-bit advice correlation breaker (`adviceCB`, `adviceCB_close_uniform`, and strong final-extraction readout `adviceCB_extract_close_uniform`), instantiated with the GUV09 strong seeded extractor wrapper `guvTruncExt` and alternating extraction `altExtR`.
Both `flipFlop` and `adviceCB` are `noncomputable` information-theoretic constructions paired with bit-for-bit executable bit-list evaluators (`flipFlopBits`, `adviceCBBits`); polynomial-time Turing-machine / Word-RAM explicitness remains open under `#895` and `#3041`.
In `adviceCB`, the initial state is extracted via `adviceCBInit` at precision `defBound + errBits` (absorbing the `2 ^ defBound` initial weak-seed factor instead of slicing `q_1 = Slice(y, n_q)` directly as in line 1 of Algorithm 2), giving an explicit joint error bound `(122 * advLen + 9) * 2 ^ (-errBits)`.

<a id="cohen2015"></a>
## cohen2015

Gil Cohen.
"Local Correlation Breakers and Applications to Three-Source Extractors and Mergers."
In *2015 IEEE 56th Annual Symposium on Foundations of Computer Science (FOCS 2015)*, pages 845-862, IEEE, 2015 (bibliography key `Cohen2015`), https://doi.org/10.1109/FOCS.2015.57 , and journal version in *SIAM Journal on Computing* 45(4):1297-1338, 2016, https://doi.org/10.1137/15M1029837 ; ECCC Technical Report TR15-038 (2015), cited as `[Coh15]` in [Chattopadhyay, Goyal, and Li](#chattopadhyaygoyalli2016) (printed p. 48 / PDF p. 49).
Paywalled proceedings, journal, and ECCC full texts were not directly inspected locally; bibliographic metadata was verified via Crossref API on 2027-01-02 UTC and no internal theorem or page locators are asserted here.
Historical origin of the flip-flop alternating-extraction primitive cited in [FlipFlopCB.lean](../../CslibFrontier/Probability/Extractor/FlipFlopCB.lean) via [Chattopadhyay, Goyal, and Li](#chattopadhyaygoyalli2016) Section 6.3 (printed p. 28 / PDF p. 29).
