/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Messages
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Fixed
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Persistence

/-!
# Cited Res(⊕) exchange: `PersistentFamily`
-/

public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
variable {I J : Type} {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}
open Cslib.Communication.Lifting
variable [Fintype I] {D : Domain I b}
open Classical in
private theorem common_bound (h : Survives H d) (hc : Cubic H) (np : 0 < Fintype.card I)
    (dn : d ≤ Fintype.card I)
    (upper : Fintype.card I ≤ d * (10 ^ 9 * (Nat.log 2 (Fintype.card I) + 2)))
    (pos : 0 < w) (wide : Majority.bits w < addrLen (Fintype.card I))
    (tree : Exchange w (b := addrLen (Fintype.card I)) H ∅ ∅ Set.univ s) :
    Real.exp (exponent w (Fintype.card I)) ≤ 4 * s := by
  obtain ⟨k,eq⟩ : ∃ k, addrLen (Fintype.card I) = k + 1 :=
    ⟨addrLen (Fintype.card I) - 1,by omega⟩
  refine exponent_le_of_tradeoff np dn upper pos ?_ fun _ hr hd hn => ?_
  · cases tree with
    | stop done => simp at done
    | query => omega
    | clause => omega
    | parity => omega
  rw [eq] at tree
  exact combined_size h hc pos (by omega) hd hr hn eq.symm tree

open Classical in
/-- Identical trace CNF for all positive w leaving a spare address bit.
No width limit on individual published parity equations or clauses. All three kinds of private
proof may alternate freely. -/
theorem simultaneous (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let b := addrLen N
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧
      ¬ φ.Satisfiable ∧ φ.length ≤ N * (4 * 2^b)^3 ∧
      (∀ c ∈ φ, c.length ≤ 3 * (b + 2)) ∧ Fintype.card (Bit I b) = N * (1 + 2 * b + 2*2^b) ∧
      (∀ Γ P C, LocalCNF H Γ P C φ) ∧
      ∀ w : ℕ, 0 < w → Majority.bits w < b →
        (∃ s, Exchange w (b := b) H ∅ ∅ Set.univ s) ∧
        ∀ s, Exchange w (b := b) H ∅ ∅ Set.univ s → Real.exp (exponent w N) ≤ 4 * s :=
  simultaneous_of
    (fun {I _} [Fintype I] H w s => Exchange w (b := addrLen (Fintype.card I)) H ∅ ∅ Set.univ s)
    (fun w N => Majority.bits w < addrLen N) (fun cub nc _ => (refutable_iff cub).mpr nc)
    (fun h hc np dn upper pos wide tree => common_bound h hc np dn upper pos wide tree) N₀

open Classical in
/-- For each fixed positive w the address length condition holds on arbitrarily
large instances. The CNF is the same trace CNF for every engine. -/
theorem fixed_degree (w : ℕ) (pos : 0 < w) (N₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      let N := Fintype.card I
      let b := addrLen N
      let L := Fintype.card (Bit I b)
      let φ := traceCNF H b
      N₀ ≤ N ∧ Cubic H ∧ ¬ φ.Satisfiable ∧
      N^1001 ≤ L ∧ L ≤ 5 * N * (2 * N)^1000 ∧
      φ.length ≤ N * (4 * 2^b)^3 ∧ (∀ c ∈ φ, c.length ≤ 3 * (b + 2)) ∧
      (∀ Γ P C, LocalCNF H Γ P C φ) ∧
      (∃ s, Exchange w (b := b) H ∅ ∅ Set.univ s) ∧
      ∀ s, Exchange w (b := b) H ∅ ∅ Set.univ s → Real.exp (exponent w N) ≤ 4 * s :=
  fixed_degree_of
    (fun {I _} [Fintype I] H w s => Exchange w (b := addrLen (Fintype.card I)) H ∅ ∅ Set.univ s)
    (fun w N => Majority.bits w < addrLen N) (fun cub nc _ => (refutable_iff cub).mpr nc)
    (fun h hc np dn upper pos wide tree => common_bound h hc np dn upper pos wide tree)
    (fun w _ h => by
      have := bits_le_clog h
      have : 0 < Majority.bits w := Nat.succ_pos _
      unfold addrLen; omega) w pos N₀

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Persistent
