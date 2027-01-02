<a id="peidelayedpadding2026"></a>
## peidelayedpadding2026

Y. R. Pei, [NSUBEXP ⊄ nonuniform NC¹ in Lean](https://github.com/PeaBrane/nsubexp-nc1-lean/tree/bf0c051b9846a73c44347ded245cbba829d8864d), 2026 (bibliography key `PeiDelayedPadding2026`).
In `Blocks/TimeScale.lean`, `Delay.scale_time` controls every admitted length at once, with the threshold allowed to depend on the clock and the fixed cost exponents.
For positive root order, the bounded search in that statement computes `Nat.nthRoot` since the root is at most the radicand and is the largest natural whose power fits.
In `Blocks/Suffix.lean`, `Delay.pack_mem_padded` uses a true bit followed by zeros, so the number of zeros is the total length minus the payload length minus one.
The native application in `CslibFrontier.Computability.Complexity.Classes.Time.DelayedPadding` differs from `Delay.padded_subexp` in `Blocks/Delay.lean` by requiring an NP relation on encoded pairs that is sound for all certificates.
Pei bounds an accepting computation and its witness together, with soundness at every stopping time.
Frontier requires paths reaching the deadline to have halted, but permits a rejecting path to get stuck earlier.
The particular guess-and-verify construction in `Time/Verifier.lean` halts on every branch, including those guessing invalid certificates.
[Issue #26405](https://github.com/cslib-community/cslib-frontier/issues/26405) tracks this remaining construction and the separation.
