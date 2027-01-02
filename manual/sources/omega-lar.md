# Latest appearance records for ω-words

<a id="gurevichharrington1982"></a>
## gurevichharrington1982

Yuri Gurevich and Leo Harrington, *Trees, Automata, and Games*, STOC 1982, pp. 60–65, [conference-paper scan](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/treesautgames.pdf).
The scanned PDF has SHA-256 `0d4bfc4afb86227dd6e87a285cd9215faa859cb699ac7d20c0244c2b20a924f6`.
Section 2, p. 62 (PDF p. 3), defines the later appearance record of a finite history using an update called `Exposure`: remove the indicated letter if present and append it at the right end of a repetition-free list.
This is the source for the record update in [LAR.lean](../../CslibFrontier/Computability/Automata/Omega/LAR.lean), which keeps a full permutation and moves the visited state to the front; the citation does not attribute the hit index or the word-language compiler to this passage.

<a id="thomas1996kiel"></a>
## thomas1996kiel

Wolfgang Thomas, *Languages, Automata, and Logic*, Kiel Bericht 9607, May 1996, [preprint](https://www.cs.cornell.edu/courses/cs6860/2021sp/Handouts/thomas.pdf).
The preprint PDF has SHA-256 `c8326967aa56b685ec8ed98b0e211ea36773e2644b1bc3b5e368e6f50f28e8aa`, and the locators below use its printed pages.
Sections 5.1–5.2, pp. 28–31 (PDF pp. 31–34), give the ω-word acceptance background: Definition 5.1 introduces the word automata, the ensuing discussion gives Muller, Rabin, and Streett acceptance, and Theorem 5.4 states McNaughton's Büchi-to-deterministic-Muller direction.
In §6.1, pp. 45–47 (PDF pp. 48–50), Definition 6.4 gives Rabin chain (min-even parity) acceptance on trees, and Theorem 6.5 converts a Muller tree automaton into an equivalent Rabin chain tree automaton.
Thomas credits Büchi [Bü83] for the “order-vector with hit” in the proof of Theorem 6.5, relating its recency list to Gurevich and Harrington's record but also storing the old position of the state moved to the right.
Remark 6.6 recovers the infinitely recurring states of a state sequence from the suffix selected by the least infinitely recurring hit index.
The Lean construction adapts this last argument to the unique run of a finite-state deterministic word automaton over any alphabet `Symbol : Type*`: reversing the order gives a most-recent-first list and a prefix selected by the greatest infinitely recurring hit index, with even priority at that hit exactly when the prefix belongs to the Muller accepting family.
`DA.Muller.toParity` is noncomputable and `DA.Muller.toParity_language_eq` proves equality of ω-languages, not an executable compiler or a tree theorem.
The deterministic parity, Rabin, Streett, and Muller acceptance recodings are derived separately, and the ω-regularity characterizations compose the deterministic conversions with the existing McNaughton result.
Neither the published Handbook chapters nor Büchi's original paper were checked for this attribution.
