/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PRHL

/-!
# Chop-MD (Output-Truncated Merkle-Damgard) Foundations

This module defines the output-truncated Merkle-Damgard (Chop-MD) oracle construction
(`chopMDConstruction`), its deterministic evaluation bridge (`interpret_chopMDConstruction_pure`),
its explicit tree-tracking simulator (`simChopMD`), the per-call simulator query bound
(`simChopMD_queryBounded`), and the computable decoder for all nonempty block sequences
(`chopMDUnpaddedInv`), after [CoronDodisMalinaudPuniya2005].

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs with no computational runtime bounds.
* **Simulator query bound (no runtime bound):** `simChopMD` is `noncomputable` and carries no
  computational runtime bound; `simChopMD_queryBounded` certifies only
  `(simChopMD iv encInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query per
  `P`-call, ignoring private uniform draws).
* **Product representation:** Chaining values are modeled as pairs `O * C` (matching `n + s`-bit
  strings with `|O| = 2^n` and `|C| = 2^s`), returning only the first component in `O`.
* **Citation status:** `[CoronDodisMalinaudPuniya2005]` is recorded from `references.bib`
  metadata without primary PDF inspection; exact theorem/page locators are marked `unverified` in
  `CslibFrontierResults.Entries.IndiffChopMD`.

## Main definitions

* `Cslib.Crypto.chopMDConstruction`: output-truncated Merkle-Damgard oracle construction.
* `Cslib.Crypto.simChopMD`: explicit tree-tracking simulator querying `F` and sampling the
  chopped suffix uniformly from `C`.
* `Cslib.Crypto.chopMDUnpaddedInv`: computable decoder for `{bs : List B // bs != []}`.

## Main results

* `Cslib.Crypto.interpret_chopMDConstruction_pure`: deterministic evaluation bridge for
  `chopMDConstruction`.
* `Cslib.Crypto.simChopMD_queryBounded`: `simChopMD` makes at most `1` `F`-query per `P`-call.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgard Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability

/-! ### Construction, simulator, query bound, and unpadded decoder -/

/-- Output-truncated Merkle-Damgard (Chop-MD) construction: iterate the compression oracle from
`iv : O * C` over `enc m` and return only the first component in `O`. -/
@[expose] def chopMDConstruction {M O C B : Type} (iv : O × C) (enc : M → List B) :
    IndiffConstruction M O ((O × C) × B) (O × C) :=
  fun m => Prod.fst <$> mdIter iv (enc m)

/-- Interpreting `chopMDConstruction iv enc m` against a deterministic compression function `f`
yields `PMF.pure (mdEval f iv (enc m)).1`. -/
theorem interpret_chopMDConstruction_pure {M O C B : Type} (f : (O × C) × B → O × C)
    (iv : O × C) (enc : M → List B) (m : M) :
    interpret (fun p => PMF.pure (f p)) (chopMDConstruction iv enc m) =
      PMF.pure (mdEval f iv (enc m)).1 := by
  simp only [chopMDConstruction, map_eq_bind_pure_comp, interpret_bind, interpret_mdIter_pure,
    interpret_pure, rhl_inline, Function.comp_def]

/-- Explicit tree-tracking simulator (`noncomputable`, no runtime bound) for Chop-MD: on a fresh
compression query `(h, b)` whose source `h` lies in `tree` with path `pref`, let
`blks := pref ++ [b]`. If `encInv blks = some m`, query `o <- F(m)`, sample the chopped suffix
`c <- U_C`, record `y := (o, c)` in `table`, and extend `tree` (even for completed messages,
since `enc` need not be prefix-free). Otherwise sample `y <- U_{O * C}` and extend `tree` when
`h` was in `tree`. -/
@[expose] noncomputable def simChopMD {M O C B : Type}
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) : IndiffSimulator M O ((O × C) × B) (O × C) where
  State := MDIndiffSimState (O × C) B
  init := ⟨[], fun h => if h = iv then some [] else none⟩
  sim p st :=
    match st.table.lookup p with
    | some y => pure (y, st)
    | none =>
      match st.tree p.1 with
      | some pref =>
        let blks := pref ++ [p.2]
        match encInv blks with
        | some m => do
          let o ← ProbOracleComp.query (spec := fun _ : M => O) m
          let c ← ProbOracleComp.sample (ProbComp.uniform C)
          let y := (o, c)
          let tree' := match st.tree y with
            | some _ => st.tree
            | none => Function.update st.tree y (some blks)
          pure (y, ⟨(p, y) :: st.table, tree'⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform (O × C))
          let tree' := match st.tree y with
            | some _ => st.tree
            | none => Function.update st.tree y (some blks)
          pure (y, ⟨(p, y) :: st.table, tree'⟩)
      | none => do
        let y ← ProbOracleComp.sample (ProbComp.uniform (O × C))
        pure (y, ⟨(p, y) :: st.table, st.tree⟩)

/-- `simChopMD` makes at most `1` ideal-functionality `F`-query per `P`-call, ignoring private
uniform draws (with no computational runtime bound). -/
theorem simChopMD_queryBounded {M O C B : Type}
    [Fintype O] [Nonempty O] [DecidableEq O]
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq B]
    (iv : O × C) (encInv : List B → Option M) :
    (simChopMD iv encInv).QueryBounded 1 := by
  intro p (st : MDIndiffSimState (O × C) B)
  dsimp only [simChopMD]
  split
  · exact .pure _ 1
  · split
    · split
      · exact (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => O) _).bind fun o =>
          (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => O)
            (ProbComp.uniform C)).bind fun c => .pure ((o, c), _) 0
      · exact ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => O)
          (ProbComp.uniform (O × C))).bind fun y => .pure (y, _) 0).mono (by decide)
    · exact ((ProbOracleComp.IsQueryBounded.sample (spec := fun _ : M => O)
        (ProbComp.uniform (O × C))).bind fun y => .pure (y, _) 0).mono (by decide)

/-- Computable decoder for all nonempty block sequences `{bs : List B // bs != []}`. -/
@[expose] def chopMDUnpaddedInv {B : Type} : List B → Option {bs : List B // bs ≠ []}
  | [] => none
  | b :: bs => some ⟨b :: bs, List.cons_ne_nil b bs⟩

end Cslib.Crypto
