<a id="lamport1994"></a>
## lamport1994

Leslie Lamport.
*The Temporal Logic of Actions*.
*ACM Transactions on Programming Languages and Systems* 16(3), 872–923, May 1994 (DOI `10.1145/177492.177726`; bibliography key `Lamport1994`).
Checked directly against the 52-page author TOPLAS PDF at https://lamport.azurewebsites.net/pubs/lamport-actions.pdf (SHA-256 `47b8e7844b0ca7a7ce4cf31bad2df887307e796450f36520bbdc078516b8278e`; author-PDF pages 1–52 correspond to TOPLAS pp. 872–923).
Verified locators in the author PDF: §2.4 primed predicates eq. (3) (p. 5), §2.7 `Enabled A` eq. (5) (p. 6), §§3.1–3.2 `□`, `◇` eq. (7), `□◇`, `◇□`, and `⇝` (pp. 7–8), §4.1 RTLA eq. (9) (p. 9), §4.2 Program 1 Figures 1–2 (pp. 9–10), §5.1 `[A]_f` eq. (11) (pp. 10–11), §5.2 `⟨A⟩_f` eq. (15) and `¬□[¬A]_f ≡ ◇⟨A⟩_f` (pp. 11–12), §5.3 `WF_f(A)` eq. (17) and `SF_f(A)` eq. (18) (pp. 12–13), §5.4 Figure 3 (p. 14), §5.6 Simple TLA Figure 4 (p. 16) and proof rules `STL1`–`STL6`, `LATTICE`, `TLA1`, `TLA2`, `INV1`, `INV2`, `WF1`, `WF2`, `SF1`, `SF2` in Figure 5 (p. 17), §6.2 Program 1 eventuality eqs. (31)–(32) (p. 23), §7 Program 2 Figures 6–7 and refinement `Ψ ⇒ Φ` (pp. 24–29), and §8.2 stutter-free reduction `#σ` eq. (48) and stuttering invariance (p. 33).
Formalized in [TLA/Basic.lean](../../CslibFrontier/Logics/Temporal/TLA/Basic.lean), [TLA/Stuttering.lean](../../CslibFrontier/Logics/Temporal/TLA/Stuttering.lean), and [TLA/Refinement.lean](../../CslibFrontier/Logics/Temporal/TLA/Refinement.lean) as a shallow semantic embedding over `Cslib.ωSequence σ` without temporal quantification over flexible variables (hiding, §8) or TLA+ surface syntax.
In `wf1` and `sf1`, the action premises carry an explicit `¬ Q s` guard (strictly weakening the hypotheses when `P` and `Q` overlap, recovering Figure 5's unguarded rules immediately); `wf2` and `sf2` formalize the unbarred Figure 5 fairness-refinement rules.
