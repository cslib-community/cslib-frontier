/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Search problems relative to an oracle

The classes of `CslibFrontier.Computability.Complexity.Classes.TFNP` relativize as `P` and `NP` do
in `CslibFrontier.Computability.Complexity.Classes.Oracle`: `ComputableInPolyTime` is replaced by
`ComputableInPolyTimeWithOracle A` for an oracle language `A`, and nothing else changes.

* `Cslib.Complexity.FNPWithOracle A enc`: polynomially balanced relations decided in polynomial
  time relative to `A`.
* `Cslib.Complexity.FPSearchWithOracle A enc`: the relations in `FNPWithOracle A enc` solved in
  polynomial time relative to `A`, with outputs encoded by `encSilentOption encBits`.
* `Cslib.Complexity.TFNPWithOracle A enc`: the total relations in `FNPWithOracle A enc`.

Relative to every oracle, `NP` is the class of domains of `FNP` relations
(`Cslib.Complexity.mem_NPWithOracle_iff_exists_FNPWithOracle`), and the argument of Megiddo and
Papadimitriou [MegiddoPapadimitriou1991] goes through: if every `TFNP` relation is solved in
polynomial time relative to `A`, then `NP ∩ coNP ⊆ P` relative to `A`
(`Cslib.Complexity.NPWithOracle_inter_coNPWithOracle_subset_PWithOracle`). The parts of the
argument that concern only relations (`Cslib.Complexity.searchSum_iff`,
`Cslib.Complexity.SolvesSearch.mem_searchDomain_iff_headD`) are shared with the unrelativized
proof.

## Main definitions

* `Cslib.Complexity.FNPWithOracle`, `Cslib.Complexity.FPSearchWithOracle`,
  `Cslib.Complexity.TFNPWithOracle`.

## Main results

* `Cslib.Complexity.mem_NPWithOracle_iff_exists_FNPWithOracle`: `NP` relative to `A` is the class
  of domains of `FNP` relations relative to `A`.
* `Cslib.Complexity.searchDomain_mem_PWithOracle`: domains of `FPSearch` relations are in `P`,
  relative to `A`.
* `Cslib.Complexity.NPWithOracle_inter_coNPWithOracle_subset_PWithOracle`: if
  `TFNP ⊆ FPSearch` relative to `A`, then `NP ∩ coNP ⊆ P` relative to `A`.

## References

* [N. Megiddo, C. H. Papadimitriou, *On total functions, existence theorems and computational
  complexity*][MegiddoPapadimitriou1991]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {R S : α → List Bool → Prop}

/-! ### The classes -/

/-- The search problems in `FNP` relative to the oracle language `A`: relations that are
polynomially balanced, every solution of `a` having length at most `p (enc a).length` for a
polynomial `p`, and decided in polynomial time relative to `A`. This is `Cslib.Complexity.FNP` with
`ComputableInPolyTime` replaced by `ComputableInPolyTimeWithOracle A`. -/
def FNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | (∃ p : Polynomial ℕ, ∀ a w, R a w → w.length ≤ p.eval (enc a).length) ∧
    ∃ V : α × List Bool → Bool,
      ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
        ∀ a w, R a w ↔ V (a, w) = true}

/-- The search problems in `FNPWithOracle A enc` solved in polynomial time relative to the oracle
language `A`: `Cslib.Complexity.FPSearch` relative to `A`. -/
def FPSearchWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (α → List Bool → Prop) :=
  {R | R ∈ FNPWithOracle A enc ∧ ∃ f : α → Option (List Bool),
    ComputableInPolyTimeWithOracle A f enc (encSilentOption encBits) ∧ SolvesSearch R f}

/-- The total search problems in `FNPWithOracle A enc`: `Cslib.Complexity.TFNP` relative to the
oracle language `A`. -/
def TFNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNPWithOracle A enc ∧ IsTotalSearch R}

/-! ### Domains, `NP` and `P` -/

/-- **Domains of `FNP` relations are in `NP`, relative to every oracle**: a framed solution
followed by padding is a certificate, and the verifier reads the framed prefix. -/
theorem searchDomain_mem_NPWithOracle (hR : R ∈ FNPWithOracle A enc) :
    searchDomain R ∈ NPWithOracle A enc := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := hR
  refine ⟨2 * p + 1, fun x => V (x.1, undelimit x.2),
    hV.preprocess (g := fun x : α × List Bool => (x.1, undelimit x.2))
      ((fst enc encBits).prod (undelimit.comp (snd enc encBits))),
    IsVerifier.of_padding (fun a w _ h => ⟨_, (hRV a _).2 h⟩) fun a ⟨w, hw⟩ => ?_⟩
  refine ⟨delimit w, ?_, fun k => ?_⟩
  · have := hp a w hw
    simp only [length_delimit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega
  · simpa only [undelimit_delimit_append] using (hRV a w).1 hw

/-- The search problem of a verifier computed in polynomial time relative to `A` is in `FNP`
relative to `A`. -/
theorem verifierSearch_mem_FNPWithOracle {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool) :
    verifierSearch enc p V ∈ FNPWithOracle A enc :=
  ⟨⟨p, fun _ _ h => h.1.le⟩,
    fun x => decide (x.2.length = p.eval (enc x.1).length) && V x,
    hV.map_with (g := fun x b => decide (x.2.length = p.eval (enc x.1).length) && b) (by fun_prop),
    fun _ _ => by simp only [verifierSearch, Bool.and_eq_true, decide_eq_true_eq]⟩

/-- **`NP` relative to `A` is the class of domains of `FNP` relations relative to `A`.** -/
theorem mem_NPWithOracle_iff_exists_FNPWithOracle {L : Set α} :
    L ∈ NPWithOracle A enc ↔ ∃ R ∈ FNPWithOracle A enc, searchDomain R = L :=
  ⟨fun ⟨_, _, hV, hL⟩ => ⟨_, verifierSearch_mem_FNPWithOracle hV, hL.searchDomain_eq⟩,
    fun ⟨_, hR, hL⟩ => hL ▸ searchDomain_mem_NPWithOracle hR⟩

/-- **Domains of `FPSearch` relations are in `P`, relative to every oracle**: test whether the
solver finds a solution. -/
theorem searchDomain_mem_PWithOracle (hR : R ∈ FPSearchWithOracle A enc) :
    searchDomain R ∈ PWithOracle A enc :=
  let ⟨_, f, hf, hsolve⟩ := hR
  ⟨fun a => (f a).isSome, hf.map (g := Option.isSome) (by fun_prop),
    fun _ => hsolve.isSome_iff.symm⟩

/-! ### Disjoint sums and `NP ∩ coNP` -/

/-- `FNP` relative to `A` is closed under disjoint sums. -/
theorem searchSum_mem_FNPWithOracle (hR : R ∈ FNPWithOracle A enc)
    (hS : S ∈ FNPWithOracle A enc) : searchSum R S ∈ FNPWithOracle A enc := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := hR
  obtain ⟨⟨q, hq⟩, W, hW, hSW⟩ := hS
  have htail : ComputableInPolyTime (fun x : α × List Bool => (x.1, x.2.tail))
      (encProd enc encBits) (encProd enc encBits) := by fun_prop
  exact ⟨⟨p + q + 1, fun _ _ => length_le_of_searchSum hp hq⟩,
    fun x => !x.2.isEmpty && if x.2.headD false then V (x.1, x.2.tail) else W (x.1, x.2.tail),
    ((hV.preprocess htail).prod (hW.preprocess htail)).map_with
      (g := fun x vw => !x.2.isEmpty && if x.2.headD false then vw.1 else vw.2) (by fun_prop),
    searchSum_iff hRV hSW⟩

/-- **If every `TFNP` relation is in `FPSearch` relative to `A`, then `NP ∩ coNP ⊆ P` relative to
`A`**: the argument of Megiddo and Papadimitriou [MegiddoPapadimitriou1991] relativizes. For a
problem `L` in `NP ∩ coNP` relative to `A`, the disjoint sum of search problems with domains `L`
and `Lᶜ` is total, and a solver tells which of the two a solution belongs to. -/
theorem NPWithOracle_inter_coNPWithOracle_subset_PWithOracle
    (h : TFNPWithOracle A enc ⊆ FPSearchWithOracle A enc) :
    NPWithOracle A enc ∩ coNPWithOracle A enc ⊆ PWithOracle A enc := by
  rintro L ⟨hL, hL'⟩
  obtain ⟨R, hR, rfl⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL
  obtain ⟨S, hS, hSL⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL'
  obtain ⟨-, f, hf, hsolve⟩ := h ⟨searchSum_mem_FNPWithOracle hR hS,
    isTotalSearch_searchSum fun a => by rw [hSL]; exact em _⟩
  exact ⟨fun a => ((f a).getD []).headD false,
    hf.map (g := fun o => (o.getD []).headD false) (by fun_prop),
    hsolve.mem_searchDomain_iff_headD (hSL ▸ disjoint_compl_right)⟩

end Cslib.Complexity
