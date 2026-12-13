/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan

/-!
# Uniform disambiguation (`LogCFL = UAuxPDA`) and complement closure (`LogCFL = coLogCFL`)

This module proves uniform disambiguation (`LogCFL = UAuxPDA`) and complement closure
(`coUAuxPDA = UAuxPDA`, `LogCFL = coLogCFL`) on the canonical native `Cslib.Complexity.LogCFL`,
`Cslib.Complexity.UAuxPDA`, and `Cslib.Complexity.coUAuxPDA` classes
([Sudborough1978, pp. 405–414]) for any type `α` and injective binary encoding
`enc : α ↪ List Bool`:

* `Cslib.Complexity.LogCFL_eq_UAuxPDA`: `LogCFL = UAuxPDA` (uniform disambiguation via
  `O(log n)`-bit min-isolation following [Hoza2026NLUL, Theorem 1.3] and
  [PavanVinodchandran2026], strengthening the non-uniform `LogCFL/poly = UAuxPDA/poly` double-
  counting theorem of [ReinhardtAllender2000, Theorem 4.1]).
* `Cslib.Complexity.coUAuxPDA_eq_UAuxPDA`: `coUAuxPDA = UAuxPDA`.
* `Cslib.Complexity.compl_mem_LogCFL_iff`: `Aᶜ ∈ LogCFL enc ↔ A ∈ LogCFL enc`
  ([BorodinCookDymondRuzzoTompa1989, pp. 559–578]).

## Proof summary

Given any `AuxPDA` deciding `A` in work space `O(log n)` (stack uncharged) and uniform polynomial
all-branches time `poly(n)`, `LogCFL.UniformScan.exists_unambiguous_countingAuxPDA` compiles its
Ruzzo–Venkateswaran balanced contraction circuit (`balancedCircuitFin`) into a single native
`Turing.CountingAuxPDA` that searches over `O(log n)`-bit Justesen base-six min-isolation seeds
(`CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.MinIsolation`,
`CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator`) using layer-by-layer
Reinhardt–Allender double counting
(`CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting`), deciding either `A`
(`targetAccept = true`) or `Aᶜ` (`targetAccept = false`) unambiguously in work space `O(log n)`
and a uniform polynomial all-branches clock.

## References

* [A. Borodin, S. A. Cook, P. W. Dymond, W. L. Ruzzo, M. Tompa, *Two Applications of Inductive
  Counting for Complementation Problems*, SIAM J. Comput. 18(3), pp.
  559–578][BorodinCookDymondRuzzoTompa1989]
* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free
  languages*, pp. 405–414][Sudborough1978]
-/

public section

namespace Cslib.Complexity

open _root_.Turing

variable {α : Type} {enc : α ↪ List Bool}

private theorem mem_UAuxPDA_of_mem_LogCFL {A : Set α} (hA : A ∈ LogCFL enc)
    (targetAccept : Bool) :
    {a : α | (a ∈ A) ↔ targetAccept = true} ∈ UAuxPDA enc := by
  classical
  rcases hA with ⟨k, StackSym, State, hst, hfin, M, c, t, hpoly, hdec⟩
  obtain ⟨At, Dt, ht⟩ := hpoly.exists_le
  have hdec' : M.DecidesInTimeAndSpace enc A
      (fun a => c * (Nat.log2 (enc a).length + 1))
      (fun a => At * ((enc a).length + 1) ^ Dt) :=
    hdec.mono (fun _ => le_rfl) ht
  obtain ⟨k', State', hfin', A_cnt, c', t', hpoly', hcnt⟩ :=
    LogCFL.UniformScan.exists_unambiguous_countingAuxPDA enc M c At Dt targetAccept hdec'
  refine ⟨k', BitStackSym, State', inferInstance, hfin', A_cnt, c', t',
    fun a => if (a ∈ A ↔ targetAccept = true) then 1 else 0, hpoly', ?_, ?_, ?_⟩
  · exact hcnt
  · intro a; dsimp only; split_ifs <;> omega
  · intro a; simp only [Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]

private theorem LogCFL_subset_UAuxPDA : LogCFL enc ⊆ UAuxPDA enc := by
  intro A hA
  have h := mem_UAuxPDA_of_mem_LogCFL hA true
  simpa only [iff_true, Set.ofPred_mem_eq] using h

/-- **Uniform `LogCFL = UAuxPDA` disambiguation** ([Hoza2026NLUL, Theorem 1.3];
[PavanVinodchandran2026]; building on the double-counting framework of
[ReinhardtAllender2000, Theorem 4.1], which established non-uniform `LogCFL/poly = UAuxPDA/poly`):
nondeterministic and unambiguous logarithmic-space, polynomial-time auxiliary pushdown automata
decide the exact same class of languages. -/
theorem LogCFL_eq_UAuxPDA : LogCFL enc = UAuxPDA enc :=
  Set.Subset.antisymm LogCFL_subset_UAuxPDA UAuxPDA_subset_LogCFL

/-- **Complement closure of `UAuxPDA` (`coUAuxPDA = UAuxPDA`)**
([Hoza2026NLUL, Theorem 1.3]; [PavanVinodchandran2026]; combining
[BorodinCookDymondRuzzoTompa1989, pp. 559–578] with the double-counting framework of
[ReinhardtAllender2000, Theorem 4.1], which proved the non-uniform `LogCFL/poly = UAuxPDA/poly`
counterpart): unambiguous logarithmic-space, polynomial-time auxiliary pushdown automata are
closed under complement. -/
theorem coUAuxPDA_eq_UAuxPDA : coUAuxPDA enc = UAuxPDA enc := by
  rw [coUAuxPDA_eq_UAuxPDA_iff]
  intro A hA
  have h := mem_UAuxPDA_of_mem_LogCFL (UAuxPDA_subset_LogCFL hA) false
  simpa only [Bool.false_eq_true, iff_false, Set.compl_def] using h

/-- **Borodin–Cook–Dymond–Ruzzo–Tompa complement closure for `LogCFL`**
([BorodinCookDymondRuzzoTompa1989, pp. 559–578]): a language belongs to `LogCFL` iff its complement
does. -/
theorem compl_mem_LogCFL_iff {A : Set α} : Aᶜ ∈ LogCFL enc ↔ A ∈ LogCFL enc := by
  rw [LogCFL_eq_UAuxPDA]
  have hmem : Aᶜ ∈ UAuxPDA enc ↔ A ∈ coUAuxPDA enc := Iff.rfl
  rw [hmem, coUAuxPDA_eq_UAuxPDA]

end Cslib.Complexity
