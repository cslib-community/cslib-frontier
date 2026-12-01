/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: local-only (checked client for CslibFrontier.Computability.MCSP.MonotoneForest)

import CslibFrontier.Computability.MCSP.MonotoneForest

set_option linter.privateModule false

namespace Cslib.MCSP.Tests.MonotoneForest

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates
open Cslib.MCSP.TwoCornerStructure Cslib.MCSP.MonotoneForest

example {n B : ℕ} {f : BooleanFunction n} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single f)) (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    ((stopInputs c.program (c.outputs 0)).card +
        (ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
        6 * B + 84 * slack c.program (c.outputs 0)) ∧
      ((ORRoot c.program (c.outputs 0)).card + (ANDRoot c.program (c.outputs 0)).card ≤
        10 * B + 1442 * slack c.program (c.outputs 0)) :=
  ⟨card_stopInputs_and_roots_le_ports c hc hSparse hf0 hf1,
    card_orRoot_add_andRoot_le c hc hSparse hf0 hf1⟩

example {n B : ℕ} {f : BooleanFunction n} (c : Circuit signature n 1)
    (hc : c.Computes interpretation (single f)) (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (hf0 : f (fun _ => false) = true) (hf1 : f (fun _ => true) = true) :
    ∃ (T_OR T_AND : Finset (Fin c.size)) (S_in : Finset (Fin n)),
      T_OR.card + T_AND.card ≤ 10 * B + 1442 * slack c.program (c.outputs 0) ∧
      n ≤ S_in.card + 14 * B + 1671 * slack c.program (c.outputs 0) ∧
      (∀ r1 ∈ T_OR, ∀ r2 ∈ T_OR, r1 ≠ r2 →
        Disjoint (orInputs c.program (c.outputs 0) r1) (orInputs c.program (c.outputs 0) r2)) ∧
      (∀ r1 ∈ T_AND, ∀ r2 ∈ T_AND, r1 ≠ r2 →
        Disjoint (andInputs c.program (c.outputs 0) r1) (andInputs c.program (c.outputs 0) r2)) ∧
      (∀ i ∈ S_in, (∃ r ∈ T_OR, i ∈ orInputs c.program (c.outputs 0) r) ∧
        (∃ r' ∈ T_AND, i ∈ andInputs c.program (c.outputs 0) r')) ∧
      (∀ x y : BitString n,
        (∀ i ∉ S_in, y i = x i) →
        (∀ r ∈ T_OR,
          (∃ w ∈ orInputs c.program (c.outputs 0) r, x w = true ∧ y w = true) ∨
          (∀ i ∈ orInputs c.program (c.outputs 0) r, y i = x i)) →
        (∀ r' ∈ T_AND,
          (∃ u ∈ andInputs c.program (c.outputs 0) r', x u = false ∧ y u = false) ∨
          (∀ i ∈ andInputs c.program (c.outputs 0) r', y i = x i)) →
        c.eval interpretation y 0 = c.eval interpretation x 0) :=
  clean_case2_structure c hc hSparse hf0 hf1

end Cslib.MCSP.Tests.MonotoneForest
