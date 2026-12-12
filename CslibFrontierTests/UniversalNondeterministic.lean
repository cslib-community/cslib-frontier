/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.NondeterministicBudget

/-!
# Descriptions of nondeterministic machines and budgeted universal recognition

Concrete witnesses for `MultiTapeNTM` descriptions (`coin`), space-budgeted universal acceptance
(`BAccepts`), and rejection of the padded `coin` description by `nspaceDiagonal`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.UniversalNondeterministic

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Emit either bit and halt. -/
private def coin : MultiTapeNTM 0 Bool Unit where
  q₀ := ()
  Tr _ _ _ a := ∃ b, a = ⟨0, Fin.elim0, some b, none⟩

/-- The single state, as a number. -/
private def eUnit : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- From the initial configuration, the description of `coin` can emit either bit and halt. -/
private theorem nStep_init (input : List Bool) (b : Bool) :
    NStep (descN eUnit eBit coin) (input.map eBit) (init (descN eUnit eBit coin), [])
      (⟨none, 1, []⟩, [eBit b]) := by
  refine ⟨eUnit (), by simp [init], _, (mem_descN eUnit eBit coin).mpr
    ⟨(), input.head?, Fin.elim0, ⟨0, Fin.elim0, some b, none⟩, ⟨b, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [init, key, SCfg.key, inputSymbol, List.head?_map]
  · simp only [init, descN_tapes, descN_q₀, List.replicate_zero]
    rfl

/-- A halted configuration takes no step. -/
example (x : List ℕ) (o : List ℕ) (p : SCfg × List ℕ) :
    ¬NStep (descN eUnit eBit coin) x (⟨none, 1, []⟩, o) p := by
  rintro ⟨q, hq, -⟩
  cases hq

/-- `coin` accepts every input, read off its description. -/
private theorem coin_accepts (input : List Bool) : coin.Accepts input :=
  (accepts_iff_reflTransGen_nStep eUnit coin input).mpr ⟨_, rfl, .single (nStep_init input true)⟩

/-- Without work tapes `coin` runs within no cells, so its description accepts within the bound
for `S = 0`. -/
example (input : List Bool) :
    ∃ s, s.state = none ∧
      Relation.ReflTransGen (fun p p' => NStep (descN eUnit eBit coin) (input.map eBit) p p' ∧
          (eCfg p'.1).length ≤ cfgSpaceBound (descLen (descN eUnit eBit coin)) input.length 0 0)
        (init (descN eUnit eBit coin), []) (s, [eBit true]) :=
  (accepts_iff_reflTransGen_nStep_fits eUnit coin input (by simp)).mp (coin_accepts input)

/-- The diagonal within space `(n + 1) ^ 2` rejects the padded description of `coin`, which accepts
every input. -/
example (pad : List Bool) (hpad : 2 ^ 2 ^ (eDesc (descN eUnit eBit coin)).length ≤ pad.length) :
    delimit (eDesc (descN eUnit eBit coin)) ++ pad ∉ nspaceDiagonal fun n => (n + 1) ^ 2 := by
  have hpow := Nat.one_le_two_pow (n := 2 ^ (eDesc (descN eUnit eBit coin)).length)
  have hD : 2 ≤ (eDesc (descN eUnit eBit coin)).length := by
    simp only [eDesc_apply, length_encProd]
    omega
  have hdec : decodeDesc (Diagonal.tinyCut (delimit (eDesc (descN eUnit eBit coin)) ++ pad)) =
      descN eUnit eBit coin := by
    rw [Diagonal.tinyCut_of_tinyDesc (Diagonal.tinyDesc_delimit_append hpad),
      decodeDesc_undelimit_delimit_append]
  have hlen : (delimit (eDesc (descN eUnit eBit coin)) ++ pad).length =
      2 * (eDesc (descN eUnit eBit coin)).length + 1 + pad.length := by
    rw [List.length_append, length_delimit]
  generalize delimit (eDesc (descN eUnit eBit coin)) ++ pad = x at hdec hlen
  have hn : (encNat (x.length + 1)).length ≤ Nat.log2 x.length + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hl := Nat.log2_le_self x.length
  have h6 : 6 ≤ x.length := by omega
  have hb : cfgSpaceBound (descLen (descN eUnit eBit coin)) x.length 0 0 ≤ (x.length + 1) ^ 2 := by
    simp only [cfgSpaceBound, descLen]
    nlinarith [Nat.mul_le_mul_right x.length h6]
  rw [mem_nspaceDiagonal, hdec, not_not]
  exact (accepts_iff_bAccepts_descN eUnit coin (by simp) hb).mp (coin_accepts x)

/-! ### Budgeted nondeterministic universal recognizer -/

private def emitOne : Desc :=
  ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some (eBit true), none⟩)]⟩

private theorem bStep_emitOne {b : ℕ} (hb : (eCfg ⟨none, 1, []⟩).length ≤ b) :
    BStep emitOne [] b (init emitOne, []) (⟨none, 1, []⟩, [eBit true]) :=
  ⟨⟨0, rfl, _, List.mem_singleton_self _, rfl, rfl⟩, hb⟩

/-- `emitOne` accepts the empty input within budget `100` (and so does `budgetedNUniversal`),
while budget `0` and an empty transition table accept nothing. -/
example : BAccepts emitOne [] 100 :=
  ⟨_, rfl, .single (bStep_emitOne (by decide))⟩

example : (budgetedNUniversal.withInit (nuStart emitOne 100)).Accepts [] :=
  (budgetedNUniversal_accepts_iff _ _ _).mpr ⟨_, rfl, .single (bStep_emitOne (by decide))⟩

example (x : List ℕ) : ¬ BAccepts emitOne x 0 := by
  rintro ⟨s, -, h⟩
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, -, -, hb⟩
  · simp at h
  · simp [eCfg_apply] at hb

example (x : List ℕ) (b : ℕ) : ¬ BAccepts ⟨0, 0, []⟩ x b := by
  rintro ⟨s, -, h⟩
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, -, ⟨_, -, _, he, -⟩, -⟩
  · simp at h
  · simp at he

end CslibFrontierTests.UniversalNondeterministic
