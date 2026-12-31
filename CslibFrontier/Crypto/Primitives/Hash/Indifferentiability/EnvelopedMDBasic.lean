/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PlainMD

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Enveloped Merkle-Damgard Foundations

This module defines the Enveloped Merkle-Damgard (EMD) hash construction (`emdConstruction`,
`emdEval`), its explicit tree-tracking simulator (`EMDSimState`, `simEMD`), the compression-call
cost model (`emdIndiffCost`), and the same-IV length-extension distinguisher
(`emdSameIVLenExtDistinguisher`), with background credit to Bellare and Ristenpart (ASIACRYPT 2006).

## Scope

* **Information-theoretic / query-bounded model:** Distinguishers and simulators are arbitrary
  probabilistic oracle programs (`ProbOracleComp`) with no computational runtime bounds.
* **Block-splitting interface:** `emdConstruction` operates over a single compression oracle
  `H x B -> H` together with an equivalence `env : B ~= H x T` splitting each compression block
  into a chaining-value slot and a tail slot.
* **Independent formulation:** No verified bibliographic key or primary-PDF locator for
  Bellare-Ristenpart 2006 is claimed here; the main query-bounded indifferentiability bounds live
  in `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.EnvelopedMD`.

## Main definitions

* `Cslib.Crypto.emdConstruction`, `Cslib.Crypto.emdEval`: oracle and deterministic EMD hash
  construction.
* `Cslib.Crypto.EMDSimState`, `Cslib.Crypto.simEMD`: explicit tree-tracking simulator for EMD.
* `Cslib.Crypto.emdIndiffCost`: compression-call cost model
  (`H(m) |-> (enc m).1.length + 1`, `P(h, b) |-> 1`).
* `Cslib.Crypto.emdSameIVLenExtDistinguisher`: 3-query length-extension distinguisher for the
  degenerate `iv1 = iv2` case.

## References

* M. Bellare and T. Ristenpart, *Multi-Property-Preserving Hash Domain Extension and the EMD
  Transform*, ASIACRYPT 2006 (background credit only; no primary-PDF locator claimed).
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability

/-! ### Construction, simulator, cost model, and same-IV distinguisher -/

/-- Enveloped Merkle-Damgard construction: iterate `mdIter iv1` over `(enc m).1`, then apply one
outer enveloping compression call at `iv2` with `env.symm (h, (enc m).2)`. -/
@[expose] def emdConstruction {M H B T : Type} (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) : IndiffConstruction M H (H × B) H :=
  fun m => do
    let h ← mdIter iv₁ (enc m).1
    OracleComp.query (iv₂, env.symm (h, (enc m).2))

/-- Deterministic Enveloped Merkle-Damgard evaluation for a fixed compression function `f`. -/
@[expose] def emdEval {M H B T : Type} (f : H × B → H) (iv₁ iv₂ : H) (env : B ≃ H × T)
    (enc : M → List B × T) (m : M) : H :=
  f (iv₂, env.symm (mdEval f iv₁ (enc m).1, (enc m).2))

/-- Interpreting `emdConstruction` against deterministic `f` yields `PMF.pure (emdEval ...)`. -/
theorem interpret_emdConstruction_pure {M H B T : Type} (f : H × B → H) (iv₁ iv₂ : H)
    (env : B ≃ H × T) (enc : M → List B × T) (m : M) :
    interpret (fun p => PMF.pure (f p)) (emdConstruction iv₁ iv₂ env enc m) =
      PMF.pure (emdEval f iv₁ iv₂ env enc m) := by
  simp only [emdConstruction, emdEval, interp_norm, pmf_norm, interpret_mdIter_pure]

/-- State of the EMD tree-tracking simulator `simEMD`: recorded compression table `table` and
partial inner-chain path map `tree` rooted at `iv1`. -/
structure EMDSimState (H B : Type) where
  /-- Recorded compression input-output pairs. -/
  table : List ((H × B) × H)
  /-- Path label for each inner chaining value reachable from `iv1`. -/
  tree : H → Option (List B)

/-- Explicit tree-tracking simulator (`noncomputable`, with no computational runtime bound) for
Enveloped Merkle-Damgard: on a fresh outer query `(iv2, b)`, if `(env b).1` lies in `tree` with
path `pref` and `encInv (pref, (env b).2) = some m`, query `F(m)`; on a fresh inner query `(h, b)`
with `h != iv2`, sample uniformly and extend `tree` when `h` was in `tree`. -/
@[expose] noncomputable def simEMD {M H B T : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv₁ iv₂ : H) (env : B ≃ H × T) (encInv : List B × T → Option M) :
    IndiffSimulator M H (H × B) H where
  State := EMDSimState H B
  init := ⟨[], fun h => if h = iv₁ then some [] else none⟩
  sim p st :=
    match st.table.lookup p with
    | some y => pure (y, st)
    | none =>
      if p.1 = iv₂ then
        let ht := env p.2
        match st.tree ht.1 with
        | some pref =>
          match encInv (pref, ht.2) with
          | some m => do
            let y ← ProbOracleComp.query (spec := fun _ : M => H) m
            pure (y, ⟨(p, y) :: st.table, st.tree⟩)
          | none => do
            let y ← ProbOracleComp.sample (ProbComp.uniform H)
            pure (y, ⟨(p, y) :: st.table, st.tree⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)
      else
        match st.tree p.1 with
        | some pref => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          let tree' := match st.tree y with
            | some _ => st.tree
            | none => Function.update st.tree y (some (pref ++ [p.2]))
          pure (y, ⟨(p, y) :: st.table, tree'⟩)
        | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform H)
          pure (y, ⟨(p, y) :: st.table, st.tree⟩)

/-- Compression-call cost of each distinguisher query in Enveloped Merkle-Damgard:
each `H(m)` call costs `(enc m).1.length + 1` compression calls, and each `P(h, b)` costs `1`. -/
@[expose] def emdIndiffCost {M H B T : Type} (enc : M → List B × T) : M ⊕ (H × B) → ℕ
  | .inl m => (enc m).1.length + 1
  | .inr _ => 1

/-- Length-extension distinguisher for the degenerate same-IV case `iv1 = iv2`: queries
`h1 <- H([], t)`, `h2 <- P(iv, env.symm (h1, t'))`, `h2' <- H([env.symm (iv, t)], t')`, and
outputs `decide (h2 = h2')`. -/
@[expose] def emdSameIVLenExtDistinguisher {H B T : Type} [DecidableEq H]
    (iv : H) (env : B ≃ H × T) (t t' : T) :
    ProbOracleComp (IndiffSpec (List B × T) H (H × B) H) Bool := do
  let h₁ ← indiffQueryH ([], t)
  let h₂ ← indiffQueryP (iv, env.symm (h₁, t'))
  let h₂' ← indiffQueryH ([env.symm (iv, t)], t')
  return decide (h₂ = h₂')

end Cslib.Crypto
