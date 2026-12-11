/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.DepthHierarchy
public import CslibFrontier.Computability.Communication.TopDown.RoundEquiv
import CslibFrontier.Computability.Circuit.Boolean.TopDown
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Exponential `(d + 1)`-vs-`d` Round Karchmer–Wigderson Hierarchy and `RoundKWPoly d = AC0Depth d`

Combining `RoundEquiv` with `AltFormula.exists_circuit`,
`Unbounded.exists_roundProtocol_of_computes`, and the Sipser multi-stage switching lower bounds
(`CslibFrontier/Computability/Circuit/Boolean/Sipser/DepthHierarchy.lean`), this file proves:

1. **Exact class equality (`RoundKWPoly_eq_AC0Depth`)**: for every `d ≥ 1`, the languages whose
   Karchmer–Wigderson games admit `d`-round protocols over polynomially bounded alphabets
   (`O(log n)` bits per message) are *exactly* the languages in `AC0Depth d` (polynomial-size
   unbounded fan-in circuits of AND/OR depth at most `d`).
2. **Explicit exponential `(d + 1)`-round vs. `d`-round KW hierarchy**: for every `d ≥ 1` and
   `s ≥ 2`, the depth-`(d + 1)` Sipser tree `Sipser.altTree true (Sipser.sipserWidths s (d - 1))`
   on `N = Sipser.treeLeaves (Sipser.sipserWidths s (d - 1))` inputs admits a `(d + 1)`-round KW
   protocol over an alphabet of size at most `2 * N` (`exists_kwRoundProtocol_sipser_succ`).
   For `d = 1`, no `1`-round KW protocol solves `OR_s ∘ AND_s` over *any* alphabet `M`
   (`not_solvesKW_sipser_one`). For every `d ≥ 2`, every `d`-round KW protocol solving the
   depth-`(d + 1)` Sipser tree over a finite alphabet `M` must satisfy
   `2 ^ s ≤ d * (|M| + 1) ^ d` (`two_pow_le_card_alphabet_of_solvesKW_sipser`) and hence the
   stretched-exponential lower bound
   `2 ^ (N ^ (1 / sipserExp (d - 1)) / sipserConst (d - 1)) ≤ d * (|M| + 1) ^ d`
   (`two_rpow_le_card_alphabet_of_solvesKW_sipser`).
3. **Strict asymptotic round hierarchy (`RoundKWPoly_ssubset_succ`, `RoundKWPoly_ssubset_of_lt`)**:
   `RoundKWPoly d ⊂ RoundKWPoly (d + 1)` for every `d ≥ 1`.

## Main definitions

* `Cslib.Communication.RoundKWPoly`: languages decided on all `n ≥ 1` by `d`-round
  Karchmer–Wigderson protocols with polynomially bounded message alphabet size.

## Main results

* `Cslib.Communication.RoundKWPoly_eq_AC0Depth`: exact equivalence `RoundKWPoly d = AC0Depth d`
  for all `d ≥ 1`.
* `Cslib.Communication.exists_kwRoundProtocol_sipser_succ`: `(d + 1)`-round linear-alphabet KW
  protocol for the depth-`(d + 1)` Sipser tree.
* `Cslib.Communication.not_solvesKW_sipser_one`: impossibility of any `1`-round KW protocol
  (over any alphabet) solving `OR_s ∘ AND_s` for `s ≥ 2`.
* `Cslib.Communication.two_pow_le_card_alphabet_of_solvesKW_sipser`,
  `Cslib.Communication.two_rpow_le_card_alphabet_of_solvesKW_sipser`: unconditional exponential
  alphabet lower bounds for `d`-round KW protocols (`d ≥ 2`) solving the depth-`(d + 1)` Sipser
  tree.
* `Cslib.Communication.RoundKWPoly_ssubset_succ`,
  `Cslib.Communication.RoundKWPoly_ssubset_of_lt`: strict polynomial-alphabet KW round hierarchy.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [O. Korten, *Top-Down Lower Bounds for All Depths*][Korten2026]
-/

public section

namespace Cslib.Communication

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Sipser Finset

/-! ### Section 1: `RoundKWPoly d = AC0Depth d` for all `d ≥ 1` -/

/-- Languages whose `n`-bit slices (`n ≥ 1`) admit `d`-round Karchmer–Wigderson protocols over
polynomially bounded message alphabets `Fin (m n)` (equivalently `O(log n)` bits per message). -/
@[expose] def RoundKWPoly (d : ℕ) : Set (Language Bool) :=
  {L | ∃ m : ℕ → ℕ, PolynomiallyBounded m ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ P : KWRoundProtocol (Fin n) (Fin (m n)) d, P.SolvesKW (L.slice n)}

/-- Transport a `RoundProtocol` along a retraction `g ∘ f = id` of message alphabets. -/
private def mapEmbed {X Y M M' Z : Type*} (f : M → M') (g : M' → M) :
    {k : ℕ} → RoundProtocol X Y M Z k → RoundProtocol X Y M' Z k
  | _, .output z => .output z
  | _, .alice send next => .alice (f ∘ send) fun a => mapEmbed f g (next (g a))
  | _, .bob send next => .bob (f ∘ send) fun a => mapEmbed f g (next (g a))

private theorem run_mapEmbed {X Y M M' Z : Type*} {f : M → M'} {g : M' → M}
    (hleft : ∀ m, g (f m) = m) :
    ∀ {k : ℕ} (P : RoundProtocol X Y M Z k) (x : X) (y : Y),
      (mapEmbed f g P).run x y = P.run x y
  | _, .output _, _, _ => rfl
  | _, .alice send next, x, y => by
    simpa only [mapEmbed, RoundProtocol.run_alice, Function.comp_apply, hleft] using
      run_mapEmbed hleft (next (send x)) x y
  | _, .bob send next, x, y => by
    simpa only [mapEmbed, RoundProtocol.run_bob, Function.comp_apply, hleft] using
      run_mapEmbed hleft (next (send y)) x y

/-- The literal-layer circuit `AltFormula.literalsCircuit n` consists solely of `.not` gates, so
its AND/OR gate cost is `0`. -/
private theorem cost_andOrCost_literalsCircuit (n : ℕ) :
    (AltFormula.literalsCircuit n).program.cost Unbounded.andOrCost = 0 := by
  rw [AltFormula.literalsCircuit, Circuit.cost_program_append, Circuit.cost_program_wiring,
    Circuit.cost_program_pi, Nat.zero_add]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [Circuit.cost_program_oneGate]
  rfl

/-- Every alternating formula of depth `d` compiles to an unbounded fan-in circuit of AND/OR depth
at most `d` with at most `AltFormula.size F` AND/OR gates (all `n` extra gates are `.not`). -/
private theorem exists_circuit_card_andOr_le {n d : ℕ} (op : AltOp) (F : AltFormula n d) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (AltFormula.eval op F)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      #{idx | (C.program.lines idx).op ≠ .not} ≤ AltFormula.size F := by
  let C : Circuit Unbounded.signature n 1 :=
    (AltFormula.toFormula op F).toCircuit.comp (AltFormula.literalsCircuit n)
  refine ⟨C, fun x => funext fun _ => ?_, ?_, ?_⟩
  · rw [Circuit.eval_comp, AltFormula.eval_literalsCircuit, Formula.eval_toCircuit,
      AltFormula.eval_toFormula]
    rfl
  · exact (Circuit.depthWith_comp_le _ _ _).trans <| by
      rw [AltFormula.depthWith_literalsCircuit, Nat.add_zero]
      exact (Formula.depthWith_toCircuit_le _ _).trans (AltFormula.depthWith_toFormula_le op F)
  · rw [← Unbounded.cost_andOrCost_eq_card, Circuit.cost_program_comp,
      cost_andOrCost_literalsCircuit, Nat.zero_add, Formula.cost_toCircuit]
    have hle : (AltFormula.toFormula op F).cost Unbounded.andOrCost ≤
        (AltFormula.toFormula op F).size := by
      rw [← Formula.cost_one]
      have hmono : ∀ (G : Formula Unbounded.signature (n + n)),
          G.cost Unbounded.andOrCost ≤ G.cost (fun _ => 1) := by
        intro G
        induction G with
        | input _ => exact le_rfl
        | gate op' args ih =>
          simp only [Formula.cost_gate]
          exact Nat.add_le_add (Finset.sum_le_sum fun j _ => ih j)
            (Unbounded.andOrCost_le_one op')
      exact hmono _
    exact hle.trans_eq (AltFormula.size_toFormula op F)

/-- **Two-Way Bounded-Round KW Class Characterization (`RoundKWPoly d = AC0Depth d`)**: for every
`d ≥ 1`, a language is in `AC0Depth d` iff its Karchmer–Wigderson game admits `d`-round protocols
with polynomially bounded message alphabets [KarchmerWigderson1990, Korten2026]. -/
theorem RoundKWPoly_eq_AC0Depth {d : ℕ} (hd : 1 ≤ d) : RoundKWPoly d = AC0Depth d := by
  ext L
  constructor
  · rintro ⟨m, hm, hP⟩
    refine ⟨fun n => d * (m n + 1) ^ d + n + 1, by fun_prop, fun n => ?_⟩
    by_cases hn : 1 ≤ n
    · obtain ⟨P, hsol⟩ := hP n hn
      obtain ⟨op, F, hev, hsz⟩ := exists_altFormula_of_kwRoundProtocol hd hsol
      obtain ⟨C, hC, hdep, -, hCsz⟩ := AltFormula.exists_circuit op F
      refine ⟨C, fun x => ?_, hdep, ?_⟩
      · funext j
        have hx := congrFun (hC x) j
        simp only [single, hev] at hx ⊢
        exact hx
      · simp only [Fintype.card_fin] at hsz
        dsimp only
        omega
    · have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨Unbounded.constCircuit (Signature.Hom.id _) (L.slice 0 Fin.elim0), fun x => ?_,
        ?_, ?_⟩
      · funext j
        have hx : x = Fin.elim0 := funext fun i => i.elim0
        subst hx
        simp [Unbounded.eval_constCircuit, single]
      · exact (Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans
          ((Unbounded.depth_constCircuit_le _).trans hd)
      · simp only [Unbounded.size_constCircuit]
        omega
  · rintro ⟨s, hs, hC⟩
    refine ⟨fun n => n + s n, by fun_prop, fun n hn => ?_⟩
    obtain ⟨C, hcomp, hdep, hsz⟩ := hC n
    obtain ⟨P, hsol⟩ := Unbounded.exists_roundProtocol_of_computes hcomp ⟨0, hn⟩ hdep
    have hcard : Fintype.card (Wire n C.size) = n + C.size := by simp
    let emb : Wire n C.size ↪ Fin (n + s n) :=
      ((Fintype.equivFin (Wire n C.size)).trans (finCongr hcard)).toEmbedding.trans
        (Fin.castLEEmb (Nat.add_le_add_left hsz n))
    have : Nonempty (Wire n C.size) := ⟨.input ⟨0, hn⟩⟩
    let inv : Fin (n + s n) → Wire n C.size := Function.invFun emb
    have hleft : ∀ w, inv (emb w) = w := Function.leftInverse_invFun emb.injective
    exact ⟨mapEmbed emb inv P, fun x y hx hy => by
      rw [run_mapEmbed hleft]
      exact hsol x y hx hy⟩

/-! ### Section 2: Explicit exponential `(d + 1)`-vs-`d` round KW hierarchy on Sipser trees -/

/-- **Upper bound (`(d + 1)` rounds, linear alphabet)**: for every `d ≥ 1` and `s ≥ 2`, the
depth-`(d + 1)` Sipser tree on `N = treeLeaves (sipserWidths s (d - 1))` inputs admits a
`(d + 1)`-round Karchmer–Wigderson protocol over an alphabet of size at most `2 * N`. -/
theorem exists_kwRoundProtocol_sipser_succ (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s) :
    ∃ (M : Type) (_ : Fintype M),
      Fintype.card M ≤ 2 * treeLeaves (sipserWidths s (d - 1)) ∧
      ∃ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths s (d - 1)))) M (d + 1),
        P.SolvesKW (altTree true (sipserWidths s (d - 1))) := by
  let w := sipserWidths s (d - 1)
  have hw2 : ∀ c ∈ w, 2 ≤ c := two_le_mem_sipserWidths hs (d - 1)
  have hNpos : 1 ≤ treeLeaves w := treeLeaves_pos fun c hc => le_trans (by decide) (hw2 c hc)
  let C := altTreeCircuit true w
  have hdep : C.depthWith Unbounded.andOrCost ≤ d + 1 :=
    (depthWith_altTreeCircuit_le true w).trans (by
      have hlen : w.length = d - 1 + 2 := length_sipserWidths s (d - 1)
      omega)
  have hsz : C.size ≤ treeLeaves w := size_altTreeCircuit_le true hw2
  obtain ⟨P, hP⟩ := Unbounded.exists_roundProtocol_of_computes
    (computes_altTreeCircuit true w) ⟨0, hNpos⟩ hdep
  refine ⟨Wire (treeLeaves w) C.size, inferInstance, ?_, P, hP⟩
  have hcard : Fintype.card (Wire (treeLeaves w) C.size) = treeLeaves w + C.size := by simp
  rw [hcard]
  dsimp only [w] at hsz ⊢
  omega

/-- Any `1`-round Karchmer–Wigderson protocol over an arbitrary alphabet `M` computes the exact same
output as a `1`-round protocol whose message alphabet is the finite input space `ι → Bool`. -/
private def compressOneRound {ι M : Type*} :
    KWRoundProtocol ι M 1 → KWRoundProtocol ι (ι → Bool) 1
  | .output z => .output z
  | .alice send next => .alice id fun x => match next (send x) with | .output z => .output z
  | .bob send next => .bob id fun y => match next (send y) with | .output z => .output z

private theorem run_compressOneRound {ι M : Type*} (P : KWRoundProtocol ι M 1)
    (x y : ι → Bool) : (compressOneRound P).run x y = P.run x y := by
  cases P with
  | output _ => rfl
  | alice send next =>
    simp only [compressOneRound, RoundProtocol.run_alice, id_eq]
    cases next (send x) with
    | output _ => rfl
  | bob send next =>
    simp only [compressOneRound, RoundProtocol.run_bob, id_eq]
    cases next (send y) with
    | output _ => rfl

/-- **Impossibility at `d = 1`**: for every `s ≥ 2`, no `1`-round Karchmer–Wigderson protocol over
any alphabet `M` solves the depth-`2` Sipser tree `OR_s ∘ AND_s` (since any `1`-round protocol
compresses to the finite input alphabet and compiles to a single-gate depth-`1` alternating
formula of size `1`, whereas `OR_s ∘ AND_s` requires at least `2 ^ s ≥ 4` AND/OR gates at depth
`1`). -/
theorem not_solvesKW_sipser_one {s : ℕ} (hs : 2 ≤ s) {M : Type*}
    (P : KWRoundProtocol (Fin (treeLeaves (sipserWidths s 0))) M 1) :
    ¬ P.SolvesKW (altTree true (sipserWidths s 0)) := by
  intro hP
  have hP' : (compressOneRound P).SolvesKW (altTree true (sipserWidths s 0)) := fun x y hx hy => by
    rw [run_compressOneRound]
    exact hP x y hx hy
  obtain ⟨op, F, hev, -⟩ := exists_altFormula_of_kwRoundProtocol le_rfl hP'
  obtain ⟨C, hC, hdep, handOr⟩ := exists_circuit_card_andOr_le op F
  have hcomp : C.Computes Unbounded.interpretation (single (altTree true (sipserWidths s 0))) :=
    fun x => funext fun j => by
      have hx := congrFun (hC x) j
      simp only [single, hev] at hx ⊢
      exact hx
  have hlb := two_pow_le_card_andOr_of_computes_sipser (d := 2) (by omega) hs true hcomp hdep
  have hsz1 : AltFormula.size F = 1 := by simp [AltFormula.size]
  have h4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  omega

/-- **Lower bound (`d ≥ 2` rounds require exponential alphabet)**: for every `d ≥ 2` and `s ≥ 2`,
every `d`-round Karchmer–Wigderson protocol over a finite alphabet `M` solving the depth-`(d + 1)`
Sipser tree satisfies `2 ^ s ≤ d * (|M| + 1) ^ d`. -/
theorem two_pow_le_card_alphabet_of_solvesKW_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    {M : Type*} [Fintype M]
    (P : KWRoundProtocol (Fin (treeLeaves (sipserWidths s (d - 1)))) M d)
    (hP : P.SolvesKW (altTree true (sipserWidths s (d - 1)))) :
    2 ^ s ≤ d * (Fintype.card M + 1) ^ d := by
  obtain ⟨h, rfl⟩ : ∃ h, d = h + 1 := ⟨d - 1, by omega⟩
  obtain ⟨op, F, hev, hFsz⟩ := exists_altFormula_of_kwRoundProtocol (by omega) hP
  obtain ⟨C, hC, hdep, handOr⟩ := exists_circuit_card_andOr_le op F
  have hcomp : C.Computes Unbounded.interpretation
      (single (altTree true (sipserWidths s h))) := fun x => funext fun j => by
    have hx := congrFun (hC x) j
    simp only [single, hev] at hx ⊢
    exact hx
  have hlb := two_pow_le_card_andOr_of_computes_sipser (d := h + 2) (by omega) hs true hcomp hdep
  exact hlb.trans (handOr.trans hFsz)

/-- **Stretched-exponential `Real.rpow` alphabet lower bound**: for every `d ≥ 2` and `s ≥ 2`, any
`d`-round KW protocol over `M` solving the depth-`(d + 1)` Sipser tree on
`N = treeLeaves (sipserWidths s (d - 1))` inputs satisfies
`2 ^ (N ^ (1 / sipserExp (d - 1)) / sipserConst (d - 1)) ≤ d * (|M| + 1) ^ d`,
where `sipserExp (d - 1) = 6 * 2 ^ (d - 1) - 4`. -/
theorem two_rpow_le_card_alphabet_of_solvesKW_sipser {d s : ℕ} (hd : 2 ≤ d) (hs : 2 ≤ s)
    {M : Type*} [Fintype M]
    (P : KWRoundProtocol (Fin (treeLeaves (sipserWidths s (d - 1)))) M d)
    (hP : P.SolvesKW (altTree true (sipserWidths s (d - 1)))) :
    (2 : ℝ) ^
      ((treeLeaves (sipserWidths s (d - 1)) : ℝ) ^ ((sipserExp (d - 1) : ℝ)⁻¹) /
        sipserConst (d - 1)) ≤
      (d : ℝ) * ((Fintype.card M + 1 : ℕ) : ℝ) ^ d := by
  have hsz := two_pow_le_card_alphabet_of_solvesKW_sipser hd hs P hP
  calc (2 : ℝ) ^
        ((treeLeaves (sipserWidths s (d - 1)) : ℝ) ^ ((sipserExp (d - 1) : ℝ)⁻¹) /
          sipserConst (d - 1))
      ≤ ((2 ^ s : ℕ) : ℝ) := two_rpow_treeLeaves_le_two_pow s (d - 1)
    _ ≤ ((d * (Fintype.card M + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hsz
    _ = (d : ℝ) * ((Fintype.card M + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl

/-- **Strict Polynomial-Alphabet KW Round Hierarchy**: `RoundKWPoly d ⊂ RoundKWPoly (d + 1)` for
every `d ≥ 1`. -/
theorem RoundKWPoly_ssubset_succ {d : ℕ} (hd : 1 ≤ d) :
    RoundKWPoly d ⊂ RoundKWPoly (d + 1) := by
  rw [RoundKWPoly_eq_AC0Depth hd, RoundKWPoly_eq_AC0Depth (Nat.le_succ_of_le hd)]
  exact AC0Depth_ssubset_succ d

/-- Strict inclusion `RoundKWPoly d₁ ⊂ RoundKWPoly d₂` whenever `1 ≤ d₁ < d₂`. -/
theorem RoundKWPoly_ssubset_of_lt {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (hlt : d₁ < d₂) :
    RoundKWPoly d₁ ⊂ RoundKWPoly d₂ := by
  rw [RoundKWPoly_eq_AC0Depth h1, RoundKWPoly_eq_AC0Depth (by omega)]
  exact AC0Depth_ssubset_of_lt hlt

end Cslib.Communication
