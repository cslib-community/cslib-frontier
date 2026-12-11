/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Malicious `n`-Party Boolean-Circuit GMW Realization of `fsfe` in the `fAuthGMW`-Hybrid Model

This module constructs the malicious `n`-party Boolean-circuit protocol
`maliciousGMWAuthProtocol n wIn wOut C := compose (maliciousGMWAuthHybrid n wIn wOut C)
(fAuthGMW n (gmwCap n wIn wOut C)).toProtocol` in the `fAuthGMW`-hybrid model and proves **exact
zero-error** UC realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` against static
malicious corruptions in this library's call-bounded, pull-only UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting [Canetti2020], Section 4; targeting
`fsfe` adapting [BonehShoup2023], v0.6, §23.5.3, printed pp. 1043–1044, and the multi-party
Boolean circuit evaluation architecture of [Goldreich2004], Section 7.5.2.3, pp. 705–707).

## Protocol overview

Given a De Morgan circuit `C : Circuit Boolean.signature (n * wIn) (n * wOut)`, all wires are laid
out in strictly increasing topological order below `gmwCapVal n wIn wOut C`:

1. **Input wires** `0 .. n * wIn - 1`: party `owner`'s bit `k` lives on `gmwInputWire n wIn owner
   k`.
2. **Input-completeness barrier chain** `gmwBarrier 0 .. gmwBarrier (n * wIn)` and
   `gmwZeroBarrier`: `barrier 0 := const false`, `barrier (t + 1) := xor (barrier t) t`, and
   `zeroBarrier := xor (barrier (n * wIn)) (barrier (n * wIn))`. The wire `zeroBarrier` always
   evaluates to `false` and cannot become defined until every input wire of every party has been
   committed and delivered.
3. **Circuit gates**: each `const`, `not`, and `and` gate of `C.program` emits one `fAuthGMW` gate
   wire; each `or` gate compiles to three wires `aux1 = u₁ ^^ u₂`, `aux2 = u₁ && u₂`, and
   `out = aux1 ^^ aux2`.
4. **Masked output wires**: each circuit output `(r, j)` is masked by `xor rawOut zeroBarrier`,
   forcing all `n * wIn` input commitments to complete before any output wire can be defined or
   opened. Each party `r` also authorizes opening `zeroBarrier` to `r` so `wOut = 0` stays uniform.

On its first `SFEInput.input x`, honest party `i` submits all input commitments (its own bits and
vote-only declarations for other parties' input wires), all gate votes, and all output-opening votes
to `fAuthGMW`, recording only its own `Bool` submission flag (strict honest-party isolation). On
`SFEInput.query`, party `i` polls `queryOpen` on `gmwZeroBarrier` and its `wOut` output wires,
returning `some (.output y)` once all are opened, `some .aborted` on abort, and `none` otherwise.

## Scope and model assumptions

* *Call-bounded realization here; strict-PPT certificates in `Certificates.lean`.*
  `realizes_maliciousGMW_in_authGMW` establishes exact zero-error `Realizes` in the call-bounded
  pull model (`Adversary.PolyBounded` counts oracle calls only). Uniform strict-PPT
  `Computational.EmulatesOn` for the straight-line simulator `maliciousGMWAuthSim` is proved in
  `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Certificates`.
* *Static corruption, pull-only word model.* Security holds against static coalitions
  `Cset : Finset (Fin n)` with selective per-party delivery and abort; no equivalence with
  polynomial-time ITM UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwCap`, `Cslib.Crypto.Protocols.UC.gmwWireSpec`,
  `Cslib.Crypto.Protocols.UC.gmwOpenSpec`: wire layout and topological circuit specification.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol`: the `fAuthGMW`-hybrid protocol and its
  composition with `fAuthGMW`.
* `Cslib.Crypto.Protocols.UC.BoundedAuthState`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim`: finite-state straight-line simulator.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHonestEnv`: honest-execution completeness environment.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_polyBounded`: constant call-budget bounds.
* `Cslib.Crypto.Protocols.UC.exec_maliciousGMWAuth_eq`: exact `ProbComp Bool` execution equality
  for every static coalition `Cset`, environment `Z`, security parameter `κ`, and input `z`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW_in_authGMW`: exact zero-error UC realization of
  `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMWAuthHonestEnv`: honest-run completeness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Polynomial
open scoped NNReal

/-! ### Wire layout and topological circuit specification -/

/-- Wire ID carrying party `owner`'s `k`-th input bit. -/
@[expose] def gmwInputWire (n wIn : ℕ) (owner : Fin n) (k : Fin wIn) : ℕ :=
  (finProdFinEquiv (owner, k)).val

/-- Wire ID of the `t`-th prefix-XOR barrier wire (`t ≤ n * wIn`). -/
@[expose] def gmwBarrier (n wIn t : ℕ) : ℕ := n * wIn + t

/-- Wire ID of the constant-`false` input-completeness barrier wire. -/
@[expose] def gmwZeroBarrier (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 1

/-- Starting wire ID for compiled circuit gates. -/
@[expose] def gmwGateBase (n wIn : ℕ) : ℕ := 2 * (n * wIn) + 2

/-- First auxiliary wire (`u₁ ^^ u₂`) for `or` gate `k`. -/
@[expose] def gmwGateAux1 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k

/-- Second auxiliary wire (`u₁ && u₂`) for `or` gate `k`. -/
@[expose] def gmwGateAux2 (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 1

/-- Output wire of circuit gate `k`. -/
@[expose] def gmwGateOut (n wIn k : ℕ) : ℕ := gmwGateBase n wIn + 3 * k + 2

/-- Map a circuit `Wire (n * wIn) g` to its `fAuthGMW` wire ID. -/
@[expose] def gmwWireId (n wIn g : ℕ) : Wire (n * wIn) g → ℕ
  | .input u => u.val
  | .gate k => gmwGateOut n wIn k.val

/-- Starting wire ID for masked circuit output wires. -/
@[expose] def gmwOutBase (n wIn : ℕ) {mOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) mOut) : ℕ :=
  gmwGateBase n wIn + 3 * C.size

/-- Masked output wire ID for party `r`'s `j`-th output bit. -/
@[expose] def gmwOutWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (r : Fin n) (j : Fin wOut) : ℕ :=
  gmwOutBase n wIn C + (finProdFinEquiv (r, j)).val

/-- Constant wire-ID upper bound for `maliciousGMWAuthProtocol`. -/
@[expose] def gmwCapVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  gmwOutBase n wIn C + n * wOut

/-- Wire-ID capacity function passed to `fAuthGMW` (constant in `κ`). -/
@[expose] def gmwCap (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ → ℕ :=
  fun _ => gmwCapVal n wIn wOut C

/-- Wire operations emitted for gate `k` of a De Morgan circuit. -/
@[expose] def gmwLinePairs (n wIn size : ℕ) (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) : List (ℕ × AuthGMWWireOp n) :=
  match line with
  | ⟨.const b, _⟩ => [(gmwGateOut n wIn k.val, .gate (.const b))]
  | ⟨.not, ws⟩ => [(gmwGateOut n wIn k.val, .gate (.not (gmwWireId n wIn size (ws 0))))]
  | ⟨.and, ws⟩ =>
    [(gmwGateOut n wIn k.val,
      .gate (.and (gmwWireId n wIn size (ws 0)) (gmwWireId n wIn size (ws 1))))]
  | ⟨.or, ws⟩ =>
    let u₁ := gmwWireId n wIn size (ws 0)
    let u₂ := gmwWireId n wIn size (ws 1)
    [(gmwGateAux1 n wIn k.val, .gate (.xor u₁ u₂)),
     (gmwGateAux2 n wIn k.val, .gate (.and u₁ u₂)),
     (gmwGateOut n wIn k.val, .gate (.xor (gmwGateAux1 n wIn k.val) (gmwGateAux2 n wIn k.val)))]

/-- Strictly increasing topological list of all `(wireId, wireOp)` definitions for circuit `C`. -/
@[expose] def gmwWireSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × AuthGMWWireOp n) :=
  let inputs := (List.finRange (n * wIn)).map fun u =>
    (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1)
  let barrier := (gmwBarrier n wIn 0, AuthGMWWireOp.gate (.const false)) ::
    (List.finRange (n * wIn)).map (fun t =>
      (gmwBarrier n wIn (t.val + 1), .gate (.xor (gmwBarrier n wIn t.val) t.val))) ++
    [(gmwZeroBarrier n wIn, .gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))))]
  let gates := (List.finRange C.size).flatMap fun k =>
    gmwLinePairs n wIn C.size k (C.program.lines k)
  let outs := (List.finRange (n * wOut)).map fun u =>
    (gmwOutBase n wIn C + u.val,
      AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs u)) (gmwZeroBarrier n wIn)))
  inputs ++ barrier ++ gates ++ outs

/-- Canonical wire operation prescribed by `gmwWireSpec` at wire `w`. -/
@[expose] def gmwSpecOp (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : ℕ) : Option (AuthGMWWireOp n) :=
  ((gmwWireSpec n wIn wOut C).find? fun p => p.1 == w).map Prod.snd

/-- List of wires opened to party `i`: `gmwZeroBarrier` followed by party `i`'s `wOut` outputs. -/
@[expose] def gmwPartyOpenWires (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) : List ℕ :=
  gmwZeroBarrier n wIn :: (List.finRange wOut).map (gmwOutWire n wIn wOut C i)

/-- Canonical list of all `(wire, recipient)` openings authorized by honest parties. -/
@[expose] def gmwOpenSpec (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : List (ℕ × Fin n) :=
  (List.finRange n).flatMap fun r => (gmwPartyOpenWires n wIn wOut C r).map (·, r)

/-- Wire IDs read by an `AuthGMWWireOp`. -/
private def AuthGMWWireOp.deps {n : ℕ} : AuthGMWWireOp n → List ℕ
  | .input _ => []
  | .gate (.const _) => []
  | .gate (.not u) => [u]
  | .gate (.xor u₁ u₂) => [u₁, u₂]
  | .gate (.and u₁ u₂) => [u₁, u₂]

private theorem AuthGMWWireOp.inBounds_iff_deps {n M : ℕ} (op : AuthGMWWireOp n) :
    op.inBounds M = true ↔ ∀ u ∈ op.deps, u < M := by
  cases op with
  | input _ => simp [AuthGMWWireOp.inBounds, AuthGMWWireOp.deps]
  | gate g =>
    cases g <;> simp [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, AuthGMWWireOp.deps]

private theorem gmwWireId_lt_gateOut (n wIn size : ℕ) (k : Fin size)
    (p : Program Boolean.signature (n * wIn) size)
    (s : Fin (Boolean.signature.Arity (p.lines k).op)) :
    gmwWireId n wIn size ((p.lines k).wires s) < gmwGateAux1 n wIn k.val := by
  cases hw : (p.lines k).wires s with
  | input u =>
    simp only [gmwWireId, gmwGateAux1, gmwGateBase]
    omega
  | gate j =>
    have hlt := p.lt_of_lines_wires_eq_gate k s j hw
    simp only [gmwWireId, gmwGateOut, gmwGateAux1, gmwGateBase]
    omega

private theorem gmwWireId_lt_outBase (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (u : Wire (n * wIn) C.size) :
    gmwWireId n wIn C.size u < gmwOutBase n wIn C := by
  cases u with
  | input i => simp only [gmwWireId, gmwOutBase, gmwGateBase]; omega
  | gate k => simp only [gmwWireId, gmwGateOut, gmwOutBase, gmwGateBase]; omega

private theorem gmwLinePairs_sorted_bounds (n wIn size : ℕ) (k : Fin size)
    (line : Line Boolean.signature (n * wIn) size) :
    ((gmwLinePairs n wIn size k line).map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ gmwLinePairs n wIn size k line,
      gmwGateAux1 n wIn k.val ≤ p.1 ∧ p.1 ≤ gmwGateOut n wIn k.val := by
  rcases line with ⟨op, ws⟩
  refine ⟨?_, fun p hp => ?_⟩
  · cases op <;>
      simp only [gmwLinePairs, List.map_cons, List.map_nil, List.pairwise_cons, List.Pairwise.nil,
        List.mem_cons, List.not_mem_nil, or_false, false_implies, implies_true, forall_eq_or_imp,
        forall_eq, and_true, gmwGateAux1, gmwGateAux2, gmwGateOut, gmwGateBase]
    omega
  · cases op <;>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false,
        gmwGateAux1, gmwGateAux2, gmwGateOut, gmwGateBase] at hp ⊢
    · subst hp; dsimp only; omega
    · subst hp; dsimp only; omega
    · subst hp; dsimp only; omega
    · rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega

private theorem pairwise_map_finRange_val (m : ℕ) :
    ((List.finRange m).map Fin.val).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_finRange m

private theorem gmwWireSpec_sorted (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ((gmwWireSpec n wIn wOut C).map Prod.fst).Pairwise (· < ·) := by
  let inL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange (n * wIn)).map fun u => (u.val, AuthGMWWireOp.input (finProdFinEquiv.symm u).1)
  let barL : List (ℕ × AuthGMWWireOp n) :=
    (gmwBarrier n wIn 0, AuthGMWWireOp.gate (n := n) (.const false)) ::
      (List.finRange (n * wIn)).map (fun t : Fin (n * wIn) =>
        (gmwBarrier n wIn (t.val + 1),
          AuthGMWWireOp.gate (n := n) (.xor (gmwBarrier n wIn t.val) t.val))) ++
      [(gmwZeroBarrier n wIn,
        AuthGMWWireOp.gate (n := n)
          (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn))))]
  let gateL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange C.size).flatMap fun k => gmwLinePairs n wIn C.size k (C.program.lines k)
  let outL : List (ℕ × AuthGMWWireOp n) :=
    (List.finRange (n * wOut)).map fun u =>
      (gmwOutBase n wIn C + u.val, AuthGMWWireOp.gate (n := n)
        (.xor (gmwWireId n wIn C.size (C.outputs u)) (gmwZeroBarrier n wIn)))
  have h1 : (inL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_map]
    exact pairwise_map_finRange_val (n * wIn)
  have h2 : (barL.map Prod.fst).Pairwise (· < ·) := by
    simp only [barL, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.pairwise_append, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.mem_map,
      List.mem_finRange, List.not_mem_nil, or_false, false_implies, implies_true, true_and,
      and_true, forall_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      simp only [gmwBarrier]; omega
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange (n * wIn)).imp fun {a b} h => by
        simp only [gmwBarrier]; omega
    · rintro a (rfl | ⟨t, rfl⟩)
      · simp only [gmwBarrier, gmwZeroBarrier]; omega
      · simp only [gmwBarrier, gmwZeroBarrier]; omega
  have h3 : (gateL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_flatMap, List.pairwise_flatMap]
    refine ⟨fun k _ => (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).1, ?_⟩
    exact (List.pairwise_lt_finRange C.size).imp fun {a b} hab x hx y hy => by
      simp only [List.mem_map] at hx hy
      obtain ⟨pa, hpa, rfl⟩ := hx
      obtain ⟨pb, hpb, rfl⟩ := hy
      have ha := (gmwLinePairs_sorted_bounds n wIn C.size a (C.program.lines a)).2 pa hpa
      have hb := (gmwLinePairs_sorted_bounds n wIn C.size b (C.program.lines b)).2 pb hpb
      simp only [gmwGateOut, gmwGateAux1] at ha hb
      omega
  have h4 : (outL.map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_map, List.pairwise_map]
    exact (List.pairwise_lt_finRange (n * wOut)).imp fun {a b} h => by
      dsimp only [Function.comp_def]; omega
  have hin_lt : ∀ x ∈ inL.map Prod.fst, x < n * wIn := by
    rintro x hx
    simp only [inL, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
    exact u.isLt
  have hbar_bnd : ∀ x ∈ barL.map Prod.fst, n * wIn ≤ x ∧ x < gmwGateBase n wIn := by
    rintro x hx
    simp only [barL, List.mem_map, List.mem_append, List.mem_cons, List.mem_finRange, true_and,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨_, (rfl | ⟨t, rfl⟩) | rfl, rfl⟩ <;>
      simp only [gmwBarrier, gmwZeroBarrier, gmwGateBase] <;> omega
  have hbnd : ∀ x ∈ gateL.map Prod.fst, gmwGateBase n wIn ≤ x ∧ x < gmwOutBase n wIn C := by
    rintro x hx
    simp only [gateL, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hx
    obtain ⟨p, ⟨k, hp⟩, rfl⟩ := hx
    have hk := (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).2 p hp
    simp only [gmwGateAux1, gmwGateOut, gmwOutBase, gmwGateBase] at hk ⊢
    omega
  have hout_ge : ∀ x ∈ outL.map Prod.fst, gmwOutBase n wIn C ≤ x := by
    rintro x hx
    simp only [outL, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hx
    exact Nat.le_add_right _ _
  change ((((inL ++ barL) ++ gateL) ++ outL).map Prod.fst).Pairwise (· < ·)
  simp only [List.map_append, List.pairwise_append]
  refine ⟨⟨⟨h1, h2, fun a ha b hb => Nat.lt_of_lt_of_le (hin_lt a ha) (hbar_bnd b hb).1⟩,
    h3, fun a ha b hb => ?_⟩, h4, fun a ha b hb => ?_⟩
  · have hb' := (hbnd b hb).1
    rcases List.mem_append.mp ha with ha | ha
    · have ha' := hin_lt a ha
      simp only [gmwGateBase] at hb'; omega
    · exact Nat.lt_of_lt_of_le (hbar_bnd a ha).2 hb'
  · have hb' := hout_ge b hb
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · have ha' := hin_lt a ha
      simp only [gmwOutBase, gmwGateBase] at hb'; omega
    · have ha' := (hbar_bnd a ha).2
      simp only [gmwOutBase, gmwGateBase] at ha' hb'; omega
    · exact Nat.lt_of_lt_of_le (hbnd a ha).2 hb'

private theorem gmwWireSpec_nodup (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ((gmwWireSpec n wIn wOut C).map Prod.fst).Nodup :=
  (gmwWireSpec_sorted n wIn wOut C).imp Nat.ne_of_lt

private theorem gmwSpecOp_eq_some_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {op : AuthGMWWireOp n} :
    gmwSpecOp n wIn wOut C w = some op ↔ (w, op) ∈ gmwWireSpec n wIn wOut C := by
  unfold gmwSpecOp
  constructor
  · intro h
    obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : (p.1 == w) = true :=
      List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
    have heq : p.1 = w := beq_iff_eq.mp hp1
    rcases p with ⟨w', op'⟩
    dsimp only at heq
    subst heq
    exact hmem
  · intro hmem
    have hnodup := gmwWireSpec_nodup n wIn wOut C
    obtain ⟨p, hfind⟩ : ∃ p, (gmwWireSpec n wIn wOut C).find? (fun p => p.1 == w) = some p := by
      cases hf : (gmwWireSpec n wIn wOut C).find? (fun p => p.1 == w) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have hfalse := List.find?_eq_none.mp hf (w, op) hmem
        simp at hfalse
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp1 : (p.1 == w) = true :=
      List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
    have hp_fst : p.1 = w := beq_iff_eq.mp hp1
    have hp_eq : p = (w, op) := by
      rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnodup)] at hnodup
      exact hnodup p hp_mem (w, op) hmem hp_fst
    rw [hfind, hp_eq]
    rfl

private theorem gmwWireSpec_mem_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ ∀ u ∈ p.2.deps, u < p.1 := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨u, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨u, rfl⟩
  · exact ⟨by simp only [gmwCapVal, gmwOutBase, gmwGateBase]; omega,
      fun _ h => nomatch h⟩
  · exact ⟨by simp only [gmwBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega,
      fun _ h => nomatch h⟩
  · refine ⟨by simp only [gmwBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false, gmwBarrier]
    rintro _ (rfl | rfl) <;> omega
  · refine ⟨by simp only [gmwZeroBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false,
      gmwZeroBarrier, gmwBarrier]
    rintro _ (rfl | rfl) <;> omega
  · have hbnd := (gmwLinePairs_sorted_bounds n wIn C.size k (C.program.lines k)).2 p hk
    have hlt_cap : p.1 < gmwCapVal n wIn wOut C := by
      simp only [gmwCapVal, gmwOutBase, gmwGateOut, gmwGateBase] at hbnd ⊢; omega
    refine ⟨hlt_cap, ?_⟩
    have hws0 : ∀ s,
        gmwWireId n wIn C.size ((C.program.lines k).wires s) < gmwGateAux1 n wIn k.val :=
      fun s => gmwWireId_lt_gateOut n wIn C.size k C.program s
    generalize hline : C.program.lines k = line at hk hws0
    rcases line with ⟨op, ws⟩
    have hws : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateAux1 n wIn k.val := hws0
    have hlt_aux2 : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateAux2 n wIn k.val := fun s =>
      Nat.lt_trans (hws s) (by simp only [gmwGateAux1, gmwGateAux2]; omega)
    have hlt_out : ∀ s, gmwWireId n wIn C.size (ws s) < gmwGateOut n wIn k.val := fun s =>
      Nat.lt_trans (hws s) (by simp only [gmwGateAux1, gmwGateOut]; omega)
    cases op with
    | const _ =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      exact fun _ h => nomatch h
    | not =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      rintro _ hu
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      exact hu ▸ hlt_out 0
    | and =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      rintro _ hu
      simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hlt_out 0
      · exact hlt_out 1
    | or =>
      simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rintro _ hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hws 0
        · exact hws 1
      · rintro _ hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hlt_aux2 0
        · exact hlt_aux2 1
      · intro u hu
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp only [gmwGateAux1, gmwGateAux2, gmwGateOut] <;> omega
  · refine ⟨by simp only [gmwCapVal]; omega, ?_⟩
    simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact Nat.lt_of_lt_of_le (gmwWireId_lt_outBase n wIn wOut C (C.outputs u))
        (Nat.le_add_right _ _)
    · simp only [gmwZeroBarrier, gmwOutBase, gmwGateBase]; omega

private theorem gmwWireSpec_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C) :
    p.1 < gmwCapVal n wIn wOut C ∧ p.2.inBounds (gmwCapVal n wIn wOut C) = true := by
  obtain ⟨h1, h2⟩ := gmwWireSpec_mem_lt_cap hp
  exact ⟨h1, (AuthGMWWireOp.inBounds_iff_deps _).mpr fun u hu => (h2 u hu).trans h1⟩

private theorem mem_gmwWireSpec_wireId (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (w : Wire (n * wIn) C.size) :
    ∃ op, (gmwWireId n wIn C.size w, op) ∈ gmwWireSpec n wIn wOut C := by
  cases w with
  | input u =>
    refine ⟨.input (finProdFinEquiv.symm u).1, ?_⟩
    simp only [gmwWireSpec, gmwWireId, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨u, rfl⟩))
  | gate k =>
    cases hline : C.program.lines k with
    | mk op ws =>
      have hk : ∀ p ∈ gmwLinePairs n wIn C.size k (C.program.lines k),
          p ∈ gmwWireSpec n wIn wOut C := by
        intro p hp
        simp only [gmwWireSpec, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨k, hp⟩)
      cases op with
      | const b => exact ⟨.gate (.const b), hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | not => exact ⟨.gate (.not (gmwWireId n wIn C.size (ws 0))),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | and => exact ⟨.gate (.and (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩
      | or => exact ⟨.gate (.xor (gmwGateAux1 n wIn k.val) (gmwGateAux2 n wIn k.val)),
          hk _ (by simp [hline, gmwLinePairs, gmwWireId])⟩

private theorem mem_gmwWireSpec_barrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (t : ℕ) (ht : t ≤ n * wIn) :
    ∃ op, (gmwBarrier n wIn t, op) ∈ gmwWireSpec n wIn wOut C := by
  cases t with
  | zero =>
    refine ⟨.gate (.const false), ?_⟩
    simp [gmwWireSpec]
  | succ t =>
    refine ⟨.gate (.xor (gmwBarrier n wIn t) t), ?_⟩
    simp only [gmwWireSpec, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨t, by omega⟩, rfl⟩))))

private theorem mem_gmwWireSpec_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (gmwZeroBarrier n wIn,
      AuthGMWWireOp.gate (.xor (gmwBarrier n wIn (n * wIn)) (gmwBarrier n wIn (n * wIn)))) ∈
      gmwWireSpec n wIn wOut C := by
  simp [gmwWireSpec]

private theorem gmwWireSpec_deps_mem {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {p : ℕ × AuthGMWWireOp n} (hp : p ∈ gmwWireSpec n wIn wOut C)
    {u : ℕ} (hu : u ∈ p.2.deps) :
    ∃ op', (u, op') ∈ gmwWireSpec n wIn wOut C := by
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hp
  rcases hp with ((⟨_, rfl⟩ | ((rfl | ⟨t, rfl⟩) | rfl)) | ⟨k, hk⟩) | ⟨v, rfl⟩
  · cases hu
  · cases hu
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact mem_gmwWireSpec_barrier n wIn wOut C t.val (Nat.le_of_lt t.isLt)
    · exact mem_gmwWireSpec_wireId n wIn wOut C (.input t)
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact mem_gmwWireSpec_barrier n wIn wOut C (n * wIn) (le_refl _)
  · cases hline : C.program.lines k with
    | mk op ws =>
      rw [hline] at hk
      have hgate : ∀ q ∈ gmwLinePairs n wIn C.size k ⟨op, ws⟩,
          q ∈ gmwWireSpec n wIn wOut C := by
        intro q hq
        simp only [gmwWireSpec, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        exact Or.inl (Or.inr ⟨k, hline.symm ▸ hq⟩)
      cases op <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      · subst hk; cases hu
      · subst hk
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        subst hu; exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
      · subst hk
        simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
        · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
      · rcases hk with rfl | rfl | rfl <;>
          simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
        · rcases hu with rfl | rfl
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
        · rcases hu with rfl | rfl
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 0)
          · exact mem_gmwWireSpec_wireId n wIn wOut C (ws 1)
        · rcases hu with rfl | rfl
          · exact ⟨.gate (.xor (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
              hgate _ (by simp [gmwLinePairs])⟩
          · exact ⟨.gate (.and (gmwWireId n wIn C.size (ws 0)) (gmwWireId n wIn C.size (ws 1))),
              hgate _ (by simp [gmwLinePairs])⟩
  · simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact mem_gmwWireSpec_wireId n wIn wOut C (C.outputs v)
    · exact ⟨_, mem_gmwWireSpec_zeroBarrier n wIn wOut C⟩

private theorem gmwOpenSpec_lt_cap {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)}
    {w : ℕ} {r : Fin n} (h : (w, r) ∈ gmwOpenSpec n wIn wOut C) :
    w < gmwCapVal n wIn wOut C := by
  simp only [gmwOpenSpec, gmwPartyOpenWires, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_cons] at h
  obtain ⟨r', w', hw', hpair⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rcases hw' with rfl | ⟨j, _, rfl⟩
  · simp only [gmwZeroBarrier, gmwCapVal, gmwOutBase, gmwGateBase]; omega
  · simp only [gmwOutWire, gmwCapVal]; omega

private theorem mem_gmwOpenSpec_iff {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {w : ℕ} {r : Fin n} :
    (w, r) ∈ gmwOpenSpec n wIn wOut C ↔ w ∈ gmwPartyOpenWires n wIn wOut C r := by
  simp only [gmwOpenSpec, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨r', w', hw', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact hw'
  · intro hw
    exact ⟨r, w, hw, rfl⟩

/-! ### Expected logical wire values -/

private def gmwBarrierVal {n wIn : ℕ} (x : Fin n → BitString wIn) : ℕ → Bool
  | 0 => false
  | t + 1 =>
    let prev := gmwBarrierVal x t
    if h : t < n * wIn then prev ^^ BitString.blocksEquiv.symm x ⟨t, h⟩ else prev

private def gmwExpectedVal (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (w : ℕ) : Bool :=
  let flat := BitString.blocksEquiv.symm x
  let tr := C.program.trace Boolean.interpretation flat
  if h0 : w < n * wIn then
    flat ⟨w, h0⟩
  else if h1 : w < gmwZeroBarrier n wIn then
    gmwBarrierVal x (w - n * wIn)
  else if h2 : w = gmwZeroBarrier n wIn then
    false
  else if h3 : w < gmwOutBase n wIn C then
    let k : Fin C.size := ⟨(w - gmwGateBase n wIn) / 3, by
      simp only [gmwOutBase, gmwGateBase, gmwZeroBarrier] at h1 h2 h3 ⊢; omega⟩
    let rem := (w - gmwGateBase n wIn) % 3
    if rem = 2 then
      tr (.gate k)
    else
      match C.program.lines k with
      | ⟨.or, ws⟩ =>
        if rem = 0 then tr (ws 0) ^^ tr (ws 1) else tr (ws 0) && tr (ws 1)
      | _ => false
  else if h4 : w < gmwCapVal n wIn wOut C then
    tr (C.outputs ⟨w - gmwOutBase n wIn C, by simp only [gmwCapVal] at h4; omega⟩)
  else
    false

private theorem gmwExpectedVal_input (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (u : Fin (n * wIn)) :
    gmwExpectedVal n wIn wOut C x u.val = BitString.blocksEquiv.symm x u := by
  simp [gmwExpectedVal, u.isLt]

private theorem gmwExpectedVal_barrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (t : ℕ) (ht : t ≤ n * wIn) :
    gmwExpectedVal n wIn wOut C x (gmwBarrier n wIn t) = gmwBarrierVal x t := by
  unfold gmwExpectedVal
  have h1 : ¬ gmwBarrier n wIn t < n * wIn := by simp only [gmwBarrier]; omega
  have h2 : gmwBarrier n wIn t < gmwZeroBarrier n wIn := by
    simp only [gmwBarrier, gmwZeroBarrier]; omega
  have hsub : gmwBarrier n wIn t - n * wIn = t := by simp only [gmwBarrier]; omega
  simp [h1, h2, hsub]

private theorem gmwExpectedVal_zeroBarrier (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (x : Fin n → BitString wIn) :
    gmwExpectedVal n wIn wOut C x (gmwZeroBarrier n wIn) = false := by
  unfold gmwExpectedVal
  have h1 : ¬ gmwZeroBarrier n wIn < n * wIn := by simp only [gmwZeroBarrier]; omega
  simp [h1]

private theorem gmwGateSlot_bounds (n wIn wOut : ℕ)
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (k : Fin C.size) (off : ℕ)
    (hoff : off < 3) :
    let w := gmwGateBase n wIn + 3 * k.val + off
    ¬ w < n * wIn ∧ ¬ w < gmwZeroBarrier n wIn ∧ w ≠ gmwZeroBarrier n wIn ∧
      w < gmwOutBase n wIn C ∧ (w - gmwGateBase n wIn) / 3 = k.val ∧
      (w - gmwGateBase n wIn) % 3 = off := by
  simp only [gmwGateBase, gmwZeroBarrier, gmwOutBase]
  omega

private theorem gmwExpectedVal_gateOut (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (k : Fin C.size) :
    gmwExpectedVal n wIn wOut C x (gmwGateOut n wIn k.val) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) (.gate k) := by
  obtain ⟨h0, h1, h2, h3, hdiv, hmod⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 2 (by omega)
  unfold gmwExpectedVal
  simp only [gmwGateOut, h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hmod]
  congr 2
  exact Fin.ext hdiv

private theorem gmwExpectedVal_wireId (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (u : Wire (n * wIn) C.size) :
    gmwExpectedVal n wIn wOut C x (gmwWireId n wIn C.size u) =
      C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) u := by
  cases u with
  | input i => exact gmwExpectedVal_input n wIn wOut C x i
  | gate k => exact gmwExpectedVal_gateOut n wIn wOut C x k

private theorem gmwExpectedVal_aux (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (k : Fin C.size)
    {ws : Fin 2 → Wire (n * wIn) C.size} (hl : C.program.lines k = ⟨.or, ws⟩) :
    let tr := C.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x)
    gmwExpectedVal n wIn wOut C x (gmwGateAux1 n wIn k.val) = (tr (ws 0) ^^ tr (ws 1)) ∧
    gmwExpectedVal n wIn wOut C x (gmwGateAux2 n wIn k.val) = (tr (ws 0) && tr (ws 1)) := by
  constructor
  · obtain ⟨h0, h1, h2, h3, _, hm⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 0 (by omega)
    simp only [Nat.add_zero] at h0 h1 h2 h3 hm
    unfold gmwExpectedVal
    simp only [gmwGateAux1, h0, h1, h2, h3, ↓reduceDIte, hm, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
    simp [hl]
  · obtain ⟨h0, h1, h2, h3, hd, hm⟩ := gmwGateSlot_bounds n wIn wOut (C := C) k 1 (by omega)
    unfold gmwExpectedVal
    simp only [gmwGateAux2, h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte, hm,
      show (1 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega]
    have hfk : (⟨(gmwGateBase n wIn + 3 * k.val + 1 - gmwGateBase n wIn) / 3,
        by simp only [gmwOutBase, gmwGateBase] at h3 ⊢; omega⟩ : Fin C.size) = k := Fin.ext hd
    simp [hfk, hl]

private theorem gmwExpectedVal_outWire (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (r : Fin n) (j : Fin wOut) :
    gmwExpectedVal n wIn wOut C x (gmwOutWire n wIn wOut C r j) =
      MPC.circuitFunctionality n wIn wOut C x r j := by
  unfold gmwExpectedVal
  have h0 : ¬ gmwOutWire n wIn wOut C r j < n * wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase]; omega
  have h1 : ¬ gmwOutWire n wIn wOut C r j < gmwZeroBarrier n wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase, gmwZeroBarrier]; omega
  have h2 : gmwOutWire n wIn wOut C r j ≠ gmwZeroBarrier n wIn := by
    simp only [gmwOutWire, gmwOutBase, gmwGateBase, gmwZeroBarrier]; omega
  have h3 : ¬ gmwOutWire n wIn wOut C r j < gmwOutBase n wIn C := by
    simp only [gmwOutWire]; omega
  have h4 : gmwOutWire n wIn wOut C r j < gmwCapVal n wIn wOut C := by
    simp only [gmwOutWire, gmwCapVal]; omega
  have hsub : (⟨gmwOutWire n wIn wOut C r j - gmwOutBase n wIn C,
      by simp only [gmwCapVal] at h4; omega⟩ : Fin (n * wOut)) = finProdFinEquiv (r, j) := by
    apply Fin.ext; simp only [gmwOutWire]; omega
  simp only [h0, h1, h2, h3, h4, ↓reduceDIte, hsub]
  rfl

private theorem evalWireOp_eq_gmwExpectedVal {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    {x : Fin n → BitString wIn}
    (hin : ∀ i k b, a.inputVal (gmwInputWire n wIn i k) i = some b → x i k = b)
    (hw : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    {w : ℕ} {op : AuthGMWWireOp n} {v : Bool}
    (hspec : (w, op) ∈ gmwWireSpec n wIn wOut C) (heval : a.evalWireOp w op = some v) :
    v = gmwExpectedVal n wIn wOut C x w := by
  have hor : ∀ p q : Bool, ((p ^^ q) ^^ (p && q)) = (p || q) := by decide
  have hbin : ∀ (u₁ u₂ : ℕ) (f : Bool → Bool → Bool),
      (match a.wires u₁, a.wires u₂ with
        | some b₁, some b₂ => some (f b₁ b₂) | _, _ => none) = some v →
      v = f (gmwExpectedVal n wIn wOut C x u₁) (gmwExpectedVal n wIn wOut C x u₂) := by
    intro u₁ u₂ f h
    cases h1 : a.wires u₁ with
    | none => simp [h1] at h
    | some b₁ =>
      cases h2 : a.wires u₂ with
      | none => simp [h1, h2] at h
      | some b₂ =>
        simp only [h1, h2, Option.some.injEq] at h
        rw [← h, hw _ _ h1, hw _ _ h2]
  simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hspec
  rcases hspec with ((⟨u, h⟩ | ((h | ⟨t, h⟩) | h)) | ⟨k, hk⟩) | ⟨u, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hidx :
        gmwInputWire n wIn (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = u.val := by
      simp only [gmwInputWire, Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [AuthGMWState.evalWireOp] at heval
    have hxv := hin _ _ v (hidx.symm ▸ heval)
    rw [gmwExpectedVal_input, BitString.blocksEquiv_symm_apply, hxv]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    rw [← heval, gmwExpectedVal_barrier n wIn wOut C x 0 (Nat.zero_le _)]
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_barrier n wIn wOut C x t.val (Nat.le_of_lt t.isLt),
      gmwExpectedVal_input, gmwExpectedVal_barrier n wIn wOut C x (t.val + 1) t.isLt]
    simp [gmwBarrierVal, t.isLt]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h.symm
    rw [hbin _ _ (· ^^ ·) heval, Bool.xor_self, gmwExpectedVal_zeroBarrier]
  · cases hline : C.program.lines k with
    | mk op' ws =>
      rw [hline] at hk
      have htr := C.program.trace_gate Boolean.interpretation (BitString.blocksEquiv.symm x) k
      rw [hline] at htr
      cases op' <;> simp only [gmwLinePairs, List.mem_cons, List.not_mem_nil, or_false] at hk
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
        rw [← heval, gmwExpectedVal_gateOut, htr]
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp only [AuthGMWState.evalWireOp] at heval
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp heval
        rw [hw _ _ hb, gmwExpectedVal_wireId, gmwExpectedVal_gateOut, htr]
        rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [hbin _ _ (· && ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId,
          gmwExpectedVal_gateOut, htr]
        rfl
      · have ⟨ha1, ha2⟩ := gmwExpectedVal_aux n wIn wOut C x k hline
        rcases hk with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        · rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId, ha1]
        · rw [hbin _ _ (· && ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_wireId, ha2]
        · rw [hbin _ _ (· ^^ ·) heval, ha1, ha2, hor, gmwExpectedVal_gateOut, htr]
          rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hpos : gmwOutBase n wIn C + u.val =
        gmwOutWire n wIn wOut C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
      simp only [gmwOutWire, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hbin _ _ (· ^^ ·) heval, gmwExpectedVal_wireId, gmwExpectedVal_zeroBarrier,
      Bool.xor_false, hpos, gmwExpectedVal_outWire]
    simp only [MPC.circuitFunctionality, BitString.block_apply, Circuit.eval, Prod.mk.eta,
      Equiv.apply_symm_apply]
    rfl

/-! ### Hybrid protocol `maliciousGMWAuthHybrid` and `maliciousGMWAuthProtocol` -/

/-- Bit supplied by party `i` on `commitInput` for wire `w` when `w` is an input wire owned by
`i`, and `false` otherwise. -/
@[expose] def gmwInputBit {n wIn : ℕ} (i : Fin n) (x : BitString wIn) (w : ℕ) : Bool :=
  if h : w < n * wIn then
    if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then x (finProdFinEquiv.symm ⟨w, h⟩).2 else false
  else false

/-- Convert one `(wireId, wireOp)` specification entry into party `i`'s `fAuthGMW` command. -/
@[expose] def gmwWireCmd {n wIn : ℕ} (i : Fin n) (x : BitString wIn) :
    ℕ × AuthGMWWireOp n → AuthGMWInput n
  | (w, .input owner) => .commitInput w owner (gmwInputBit i x w)
  | (w, .gate g) => .gate w g

/-- Full batch of `fAuthGMW` commands sent by honest party `i` upon receiving its first input
`x`. -/
@[expose] def gmwPartyCmds (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (i : Fin n) (x : BitString wIn) :
    List (AuthGMWInput n) :=
  (gmwWireSpec n wIn wOut C).map (gmwWireCmd i x) ++
    (gmwOpenSpec n wIn wOut C).map fun p => .openTo p.1 p.2

/-- Send a list of `fAuthGMW` commands on party `i`'s sub-functionality port, discarding replies. -/
@[expose] def sendAuthCmds {n : ℕ} (i : Fin n) :
    List (AuthGMWInput n) → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) Unit
  | [] => pure ()
  | cmd :: rest => do
    let _ ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput) (i, cmd)
    sendAuthCmds i rest

/-- Pure state-transition fold corresponding to `sendAuthCmds`. -/
@[expose] def applyAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n))
    (s : AuthGMWState n) : AuthGMWState n :=
  cmds.foldl (fun st cmd => (st.onInput i cmd).2) s

/-- Poll `queryOpen` on every wire in `ws` for party `i`: returns `some (.output bits)` if all
wires are opened, `some .aborted` if not all are opened and any returned `.aborted`, else `none`. -/
@[expose] def pollOpenList {n : ℕ} (i : Fin n) :
    List ℕ → ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput)
      (Option (SFEOutput (List Bool)))
  | [] => pure (some (.output []))
  | w :: ws => do
    let r ← ProbOracleComp.query (spec := partySpec n (AuthGMWInput n) AuthGMWOutput)
      (i, .queryOpen w)
    let rest ← pollOpenList i ws
    match r, rest with
    | some (.opened b), some (.output bs) => pure (some (.output (b :: bs)))
    | some .aborted, _ => pure (some .aborted)
    | _, some .aborted => pure (some .aborted)
    | _, _ => pure none

/-- Malicious `n`-party Boolean-circuit GMW hybrid protocol in the `fAuthGMW`-hybrid model.
Each honest party `i` maintains only its own `Bool` submission flag (strict honest-party
isolation) and uses no extra network channel (`Unit`). -/
@[expose] def maliciousGMWAuthHybrid (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    HybridProtocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      Unit Unit (AuthGMWInput n) AuthGMWOutput := fun _ _ => {
  State := Fin n → Bool
  init := pure (fun _ => false)
  handle q st := match q with
    | .inl (i, .input x) =>
      if st i then
        pure (none, st)
      else do
        sendAuthCmds i (gmwPartyCmds n wIn wOut C i x)
        return (none, Function.update st i true)
    | .inl (i, .query) => do
      let res ← pollOpenList i (gmwPartyOpenWires n wIn wOut C i)
      let out := match res with
        | some (.output (_ :: bs)) => some (.output fun j : Fin wOut => bs.getD j.val false)
        | some .aborted => some .aborted
        | _ => none
      return (out, st)
    | .inr () => pure ((), st)
}

/-- Composed malicious `n`-party GMW protocol in the `fAuthGMW`-hybrid model. -/
@[expose] def maliciousGMWAuthProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C) (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol

private theorem isQueryBounded_sendAuthCmds {n : ℕ} (i : Fin n) (cmds : List (AuthGMWInput n)) :
    OracleComp.IsQueryBounded (sendAuthCmds i cmds) cmds.length := by
  induction cmds with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons cmd rest ih =>
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
      (by simp [Nat.add_comm])

private theorem isQueryBounded_pollOpenList {n : ℕ} (i : Fin n) (ws : List ℕ) :
    OracleComp.IsQueryBounded (pollOpenList i ws) ws.length := by
  induction ws with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons w rest ih =>
    refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r =>
      OracleComp.IsCostBounded.bind ih fun res => (by
        rcases r with _ | (_ | _ | _) <;> rcases res with _ | (_ | _) <;>
          exact OracleComp.IsCostBounded.pure _ 0 :
        OracleComp.IsQueryBounded _ 0)).mono (by simp [Nat.add_comm])

/-- Constant per-activation oracle-call budget for `maliciousGMWAuthHybrid`. -/
@[expose] def gmwHybridBudget (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) : ℕ :=
  max ((gmwWireSpec n wIn wOut C).length + (gmwOpenSpec n wIn wOut C).length) (wOut + 1)

/-- `maliciousGMWAuthHybrid` has constant call budget `gmwHybridBudget n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C)) := by
  intro κ Cset
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · cases x with
    | input v =>
      dsimp only [maliciousGMWAuthHybrid, StateT.run]
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · have hlen : (gmwPartyCmds n wIn wOut C i v).length + 0 ≤ gmwHybridBudget n wIn wOut C := by
          simp only [gmwPartyCmds, List.length_append, List.length_map, Nat.add_zero,
            gmwHybridBudget]
          exact le_max_left _ _
        exact ((isQueryBounded_sendAuthCmds i _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono hlen
    | query =>
      dsimp only [maliciousGMWAuthHybrid, StateT.run]
      have hlen : (gmwPartyOpenWires n wIn wOut C i).length + 0 ≤ gmwHybridBudget n wIn wOut C := by
        simp only [gmwPartyOpenWires, List.length_cons, List.length_map, List.length_finRange,
          Nat.add_zero, gmwHybridBudget]
        exact le_max_right _ _
      exact ((isQueryBounded_pollOpenList i _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono hlen
  · exact OracleComp.IsCostBounded.pure _ _

/-- `maliciousGMWAuthProtocol` is polynomially call-bounded. -/
theorem maliciousGMWAuthProtocol_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthProtocol n wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget n wIn wOut C) + 1) := by
  have h := compose_polyBounded (maliciousGMWAuthHybrid_polyBounded n wIn wOut C)
    (fAuthGMW_polyBounded n (gmwCap n wIn wOut C))
  simpa [maliciousGMWAuthProtocol, mul_zero, add_zero] using h

/-! ### Finite-state straight-line simulator `maliciousGMWAuthSim` -/

/-- Bounded gate operation with wire indices in `Fin M`. -/
inductive FinGateOp (M : ℕ) : Type
  | const (b : Bool)
  | not (w₁ : Fin M)
  | xor (w₁ w₂ : Fin M)
  | and (w₁ w₂ : Fin M)
  deriving DecidableEq, Repr

/-- Bounded wire operation with wire indices in `Fin M`. -/
inductive FinWireOp (n M : ℕ) : Type
  | input (owner : Fin n)
  | gate (op : FinGateOp M)
  deriving DecidableEq, Repr

/-- Embed a bounded gate operation into `AuthGMWGateOp`. -/
@[expose] def FinGateOp.toGateOp {M : ℕ} : FinGateOp M → AuthGMWGateOp
  | .const b => .const b
  | .not w₁ => .not w₁.val
  | .xor w₁ w₂ => .xor w₁.val w₂.val
  | .and w₁ w₂ => .and w₁.val w₂.val

/-- Narrow an `AuthGMWGateOp` to `FinGateOp M` when all wire references lie below `M`. -/
@[expose] def FinGateOp.ofGateOp? (M : ℕ) : AuthGMWGateOp → Option (FinGateOp M)
  | .const b => some (.const b)
  | .not w₁ => if h : w₁ < M then some (.not ⟨w₁, h⟩) else none
  | .xor w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.xor ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none
  | .and w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.and ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none

/-- Embed a bounded wire operation into `AuthGMWWireOp n`. -/
@[expose] def FinWireOp.toWireOp {n M : ℕ} : FinWireOp n M → AuthGMWWireOp n
  | .input owner => .input owner
  | .gate op => .gate op.toGateOp

/-- Narrow an `AuthGMWWireOp n` to `FinWireOp n M` when all wire references lie below `M`. -/
@[expose] def FinWireOp.ofWireOp? {n : ℕ} (M : ℕ) : AuthGMWWireOp n → Option (FinWireOp n M)
  | .input owner => some (.input owner)
  | .gate op => (FinGateOp.ofGateOp? M op).map .gate

/-- Finite representation of `AuthGMWState n` with wire capacity `M`. -/
structure BoundedAuthState (n M : ℕ) : Type where
  /-- Defined logical wire values for `w : Fin M`. -/
  wires : Fin M → Option Bool := fun _ => none
  /-- Write-once input bits for `w : Fin M`. -/
  inputVal : Fin M → Fin n → Option Bool := fun _ _ => none
  /-- Write-once wire-defining votes for `w : Fin M`. -/
  wireCmd : Fin M → Fin n → Option (FinWireOp n M) := fun _ _ => none
  /-- Monotone opening votes for `w : Fin M`. -/
  openVote : Fin M → Fin n → Fin n → Bool := fun _ _ _ => false
  /-- Monotone opened flags for `w : Fin M`. -/
  opened : Fin M → Fin n → Bool := fun _ _ => false
  /-- Global abort flag. -/
  aborted : Bool := false

/-- Embed a `BoundedAuthState n M` into `AuthGMWState n` with capacity `M`. -/
@[expose] def BoundedAuthState.toAuthState {n M : ℕ} (b : BoundedAuthState n M) :
    AuthGMWState n where
  cap := M
  wires w := if h : w < M then b.wires ⟨w, h⟩ else none
  inputVal w j := if h : w < M then b.inputVal ⟨w, h⟩ j else none
  wireCmd w j := if h : w < M then (b.wireCmd ⟨w, h⟩ j).map FinWireOp.toWireOp else none
  openVote w r j := if h : w < M then b.openVote ⟨w, h⟩ r j else false
  opened w r := if h : w < M then b.opened ⟨w, h⟩ r else false
  aborted := b.aborted

/-- Project an `AuthGMWState n` to `BoundedAuthState n M` by restricting wires to `Fin M`. -/
@[expose] def BoundedAuthState.ofAuthState {n : ℕ} (M : ℕ) (s : AuthGMWState n) :
    BoundedAuthState n M where
  wires w := s.wires w.val
  inputVal w j := s.inputVal w.val j
  wireCmd w j := (s.wireCmd w.val j).bind (FinWireOp.ofWireOp? M)
  openVote w r j := s.openVote w.val r j
  opened w r := s.opened w.val r
  aborted := s.aborted

/-- Network queries exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))

/-- Network replies exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n))

/-- Network queries made by `maliciousGMWAuthSim` to `fsfe`. -/
abbrev GMWAuthIdealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n)

/-- Network replies received by `maliciousGMWAuthSim` from `fsfe`. -/
abbrev GMWAuthIdealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n)

/-- Synchronize honest parties' canonical votes and dummy `false` input commitments into `a`
according to `fsfe`'s `submitted` bitvector. -/
@[expose] def gmwSimSyncHonest {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) (a : AuthGMWState n) : AuthGMWState n where
  cap := a.cap
  wires := a.wires
  inputVal w j :=
    if j ∉ Cset ∧ submitted j = true then
      if h : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, h⟩).1 = j then some false else none
      else none
    else a.inputVal w j
  wireCmd w j :=
    if j ∉ Cset ∧ submitted j = true then gmwSpecOp n wIn wOut C w else a.wireCmd w j
  openVote w r j :=
    if j ∉ Cset ∧ submitted j = true then decide (w ∈ gmwPartyOpenWires n wIn wOut C r)
    else a.openVote w r j
  opened := a.opened
  aborted := a.aborted

/-- Poll `fsfe`'s backdoor status flags. -/
@[expose] def gmwPollSFEStatus {n wIn wOut : ℕ} :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) (SFEStatus n) := do
  let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut) (.inr .query)
  match r with
  | .inr (.status st) => pure st
  | _ => pure ⟨fun _ => false, fun _ => false, false⟩

/-- Submit each corrupted party's extracted `BitString wIn` input to `fsfe`. -/
@[expose] def gmwSimFlushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) :
    List (Fin n) → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit
  | [] => pure ()
  | c :: cs => do
    if c ∈ Cset then
      let x : BitString wIn := fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false
      let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (c, .input x))
      gmwSimFlushCorruptAux Cset a cs
    else
      gmwSimFlushCorruptAux Cset a cs

/-- Submit all corrupted parties' committed inputs from `a` to `fsfe`. -/
@[expose] def gmwSimFlushCorrupt {n wIn wOut : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n) :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
  gmwSimFlushCorruptAux Cset a (List.finRange n)

/-- Compute the simulated `queryOpen w` reply for a corrupted party `i ∈ Cset` when
`Cset ≠ Finset.univ`: `gmwZeroBarrier` yields `false`, masked output wires read party `i`'s
ideal output from `fsfe`, and unopened wires return `aborted` or `none`. -/
@[expose] def gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) (i : Fin n)
    (w : ℕ) : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (Option AuthGMWOutput) :=
  if w < a.cap ∧ a.opened w i then
    if w = gmwZeroBarrier n wIn then
      pure (some (.opened false))
    else if h : gmwOutBase n wIn C ≤ w ∧ w < gmwCapVal n wIn wOut C then do
      let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (i, .query))
      let j := (finProdFinEquiv.symm (⟨w - gmwOutBase n wIn C,
        by simp only [gmwCapVal] at h; omega⟩ : Fin (n * wOut))).2
      match r with
      | .inl (some (.output y)) => pure (some (.opened (y j)))
      | _ => pure ((a.wires w).map .opened)
    else
      pure ((a.wires w).map .opened)
  else if a.aborted then
    pure (some .aborted)
  else
    pure none

/-- Straight-line finite-state UC simulator for `maliciousGMWAuthProtocol` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. Its internal state is a `BoundedAuthState` of fixed
capacity `gmwCapVal n wIn wOut C` (independent of `κ`). -/
@[expose] def maliciousGMWAuthSim (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) := fun _ Cset => {
  State := BoundedAuthState n (gmwCapVal n wIn wOut C)
  init := pure {}
  handle q b :=
    let M := gmwCapVal n wIn wOut C
    if Cset = Finset.univ then
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        let (rep, a') := b.toAuthState.onInput i x
        pure (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a')
      | .inr (.inr (.inr bq)) =>
        let (rep, a') := b.toAuthState.onBackdoor bq
        pure (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a')
    else
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        if i ∈ Cset then do
          let st ← gmwPollSFEStatus
          let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
          match x with
          | .queryOpen w => do
            let rep ← gmwSimCorruptOpenReply C a₁ i w
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
          | _ =>
            let (rep, a₂) := a₁.onInput i x
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
        else
          pure (.inr (.inr (.inl none)), b)
      | .inr (.inr (.inr bq)) => do
        let st ← gmwPollSFEStatus
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        match bq with
        | .abort => do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr .abort)
          return (.inr (.inr (.inr .ack)),
            BoundedAuthState.ofAuthState M { a₁ with aborted := true })
        | .deliverOpen w r => do
          let (_, a₂) := a₁.onBackdoor (.deliverOpen w r)
          if a₂.opened w r && !a₁.opened w r then do
            gmwSimFlushCorrupt Cset a₁
            if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
              let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                (.inr (.deliver r))
              return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
            else
              return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
          else
            return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
        | _ =>
          let (rep, a₂) := a₁.onBackdoor bq
          return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
}

private theorem isQueryBounded_gmwPollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.IsQueryBounded (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) 1 :=
  (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r => by
    cases r <;> [exact OracleComp.IsCostBounded.pure _ 0;
      (rename_i br; cases br <;> exact OracleComp.IsCostBounded.pure _ 0)]).mono (by omega)

private theorem isQueryBounded_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (Cset : Finset (Fin n)) (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.IsQueryBounded (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)
      L.length := by
  induction L with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ih).mono
        (by simp [Nat.add_comm])
    · exact ih.mono (Nat.le_succ _)

/-- `maliciousGMWAuthSim` makes at most `n + 2` ideal queries per activation. -/
theorem maliciousGMWAuthSim_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).PolyBounded (Polynomial.C (n + 2)) := by
  intro κ Cset
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q b => ?_⟩
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs with huniv
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ _
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only
      split_ifs
      · refine (isQueryBounded_gmwPollSFEStatus.bind fun st => ?_).mono (by omega : 1 + 1 ≤ n + 2)
        cases x with
        | queryOpen w =>
          refine (OracleComp.IsCostBounded.bind ?_ fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega : 1 + 0 ≤ 1)
          dsimp only [gmwSimCorruptOpenReply]
          split_ifs
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r => by
              rcases r with (_ | (_ | _)) | _ <;> exact OracleComp.IsCostBounded.pure _ 0).mono
              (by omega)
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
          · exact OracleComp.IsCostBounded.pure _ 1
        | _ => exact OracleComp.IsCostBounded.pure _ 1
      · exact OracleComp.IsCostBounded.pure _ _
    · dsimp only
      refine (isQueryBounded_gmwPollSFEStatus.bind fun st => ?_).mono
        (by omega : 1 + (n + 1) ≤ n + 2)
      cases bq with
      | abort =>
        exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | deliverOpen w r =>
        dsimp only
        set a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        by_cases hflp : ((a₁.onBackdoor (.deliverOpen w r)).2.opened w r && !a₁.opened w r) = true
        · rw [ite_eq_left hflp]
          have hfl : OracleComp.IsQueryBounded
              (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a₁) n := by
            simpa [gmwSimFlushCorrupt] using isQueryBounded_gmwSimFlushCorruptAux
              (wIn := wIn) (wOut := wOut) Cset a₁ (List.finRange n)
          refine hfl.bind fun _ => ?_
          split_ifs
          · exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
              OracleComp.IsCostBounded.pure _ 0).mono (by omega)
          · exact OracleComp.IsCostBounded.pure _ 1
        · rw [ite_eq_right hflp]
          exact OracleComp.IsCostBounded.pure _ (n + 1)
      | _ => exact OracleComp.IsCostBounded.pure _ (n + 1)

/-! ### `InBounds`, `BoundedAuthState` roundtrip, and command-list laws -/

private structure AuthGMWState.InBounds {n : ℕ} (M : ℕ) (s : AuthGMWState n) : Prop where
  cap_eq : s.cap = M
  wires_ge : ∀ w, M ≤ w → s.wires w = none
  inputVal_ge : ∀ w j, M ≤ w → s.inputVal w j = none
  wireCmd_ge : ∀ w j, M ≤ w → s.wireCmd w j = none
  wireCmd_op : ∀ w j op, s.wireCmd w j = some op → op.inBounds M = true
  openVote_ge : ∀ w r j, M ≤ w → s.openVote w r j = false
  opened_ge : ∀ w r, M ≤ w → s.opened w r = false

private theorem finWireOp_inBounds {n M : ℕ} (op : FinWireOp n M) :
    op.toWireOp.inBounds M = true := by
  cases op with
  | input _ => rfl
  | gate g => cases g <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp,
      AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]

private theorem finWireOp_roundtrip {n M : ℕ} {op : AuthGMWWireOp n} (h : op.inBounds M = true) :
    (FinWireOp.ofWireOp? M op).map FinWireOp.toWireOp = some op := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g <;> simp only [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, decide_eq_true_eq] at h
    · rfl
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h, FinWireOp.toWireOp, FinGateOp.toGateOp]
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h.1, h.2, FinWireOp.toWireOp,
        FinGateOp.toGateOp]
    · simp [FinWireOp.ofWireOp?, FinGateOp.ofGateOp?, h.1, h.2, FinWireOp.toWireOp,
        FinGateOp.toGateOp]

private theorem BoundedAuthState.toAuthState_inBounds {n M : ℕ} (b : BoundedAuthState n M) :
    b.toAuthState.InBounds M where
  cap_eq := rfl
  wires_ge w hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  inputVal_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_op w j op hop := by
    simp only [BoundedAuthState.toAuthState] at hop
    split_ifs at hop with hw
    obtain ⟨fop, _, rfl⟩ := Option.map_eq_some_iff.mp hop
    exact finWireOp_inBounds fop
  openVote_ge w r j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  opened_ge w r hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]

private theorem BoundedAuthState.toAuthState_ofAuthState {n M : ℕ} {s : AuthGMWState n}
    (hs : s.InBounds M) :
    (BoundedAuthState.ofAuthState M s).toAuthState = s := by
  obtain ⟨hcap, hwg, hig, hcg, hco, hovg, hog⟩ := hs
  cases s with | mk cap wires inputVal wireCmd openVote opened aborted =>
    dsimp only at hcap hwg hig hcg hco hovg hog
    subst hcap
    simp only [BoundedAuthState.toAuthState, BoundedAuthState.ofAuthState]
    congr 1
    · funext w; split_ifs with h <;> [rfl; exact (hwg w (Nat.le_of_not_lt h)).symm]
    · funext w j; split_ifs with h <;> [rfl; exact (hig w j (Nat.le_of_not_lt h)).symm]
    · funext w j
      split_ifs with h
      · cases hc : wireCmd w j with
        | none => rfl
        | some op => simpa [Option.bind_some] using finWireOp_roundtrip (hco w j op hc)
      · exact (hcg w j (Nat.le_of_not_lt h)).symm
    · funext w r j; split_ifs with h <;> [rfl; exact (hovg w r j (Nat.le_of_not_lt h)).symm]
    · funext w r; split_ifs with h <;> [rfl; exact (hog w r (Nat.le_of_not_lt h)).symm]

private theorem AuthGMWState.InBounds.onInput {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (i : Fin n) (x : AuthGMWInput n) : (s.onInput i x).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    by_cases h : w < s.cap ∧ (s.wireCmd w i).isNone = true
    · rw [ite_eq_left h]
      refine ⟨hs.cap_eq, hs.wires_ge,
        fun w' j hw' => by
          by_cases hi : i = owner
          · simp [hi, hne h.1 hw', hs.inputVal_ge w' j hw']
          · simp [hi, hs.inputVal_ge w' j hw'],
        fun w' j hw' => by simp [hne h.1 hw', hs.wireCmd_ge w' j hw'],
        fun w' j op hop => ?_, hs.openVote_ge, hs.opened_ge⟩
      dsimp only at hop
      by_cases hww : w' = w ∧ j = i
      · rw [ite_eq_left hww] at hop
        cases hop
        rfl
      · rw [ite_eq_right hww] at hop
        exact hs.wireCmd_op w' j op hop
    · rw [ite_eq_right h]
      exact hs
  | gate w op =>
    dsimp only [AuthGMWState.onInput]
    by_cases h : w < s.cap ∧ op.inBounds s.cap = true ∧ (s.wireCmd w i).isNone = true
    · rw [ite_eq_left h]
      refine ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge,
        fun w' j hw' => by simp [hne h.1 hw', hs.wireCmd_ge w' j hw'],
        fun w' j op' hop' => ?_, hs.openVote_ge, hs.opened_ge⟩
      dsimp only at hop'
      by_cases hww : w' = w ∧ j = i
      · rw [ite_eq_left hww] at hop'
        cases hop'
        exact hs.cap_eq ▸ h.2.1
      · rw [ite_eq_right hww] at hop'
        exact hs.wireCmd_op w' j op' hop'
    · rw [ite_eq_right h]
      exact hs
  | openTo w r =>
    dsimp only [AuthGMWState.onInput]
    by_cases h : w < s.cap
    · rw [ite_eq_left h]
      exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
        fun w' r' j hw' => by simp [hne h hw', hs.openVote_ge w' r' j hw'], hs.opened_ge⟩
    · rw [ite_eq_right h]
      exact hs
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact hs

private theorem AuthGMWState.InBounds.onBackdoor {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (bq : AuthGMWBackQ n) : (s.onBackdoor bq).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases bq with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact hs
  | deliverWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    by_cases h : w < s.cap ∧ op.inBounds s.cap = true ∧ (!s.aborted) = true ∧
        (s.wires w).isNone = true ∧ ∀ i : Fin n, s.wireCmd w i = some op
    · rw [ite_eq_left h]
      cases s.evalWireOp w op with
      | none => exact hs
      | some v =>
        exact ⟨hs.cap_eq, fun w' hw' => by simp [hne h.1 hw', hs.wires_ge w' hw'],
          hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op, hs.openVote_ge, hs.opened_ge⟩
    · rw [ite_eq_right h]
      exact hs
  | deliverOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    by_cases h : w < s.cap ∧ (!s.aborted) = true ∧ (s.wires w).isSome = true ∧
        ∀ i : Fin n, s.openVote w r i = true
    · rw [ite_eq_left h]
      exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
        hs.openVote_ge, fun w' r' hw' => by simp [hne h.1 hw', hs.opened_ge w' r' hw']⟩
    · rw [ite_eq_right h]
      exact hs
  | abort =>
    exact ⟨hs.cap_eq, hs.wires_ge, hs.inputVal_ge, hs.wireCmd_ge, hs.wireCmd_op,
      hs.openVote_ge, hs.opened_ge⟩

private theorem gmwSimSyncHonest_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub : Fin n → Bool} {a : AuthGMWState n} (ha : a.InBounds (gmwCapVal n wIn wOut C)) :
    (gmwSimSyncHonest C Cset sub a).InBounds (gmwCapVal n wIn wOut C) where
  cap_eq := ha.cap_eq
  wires_ge := ha.wires_ge
  inputVal_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs with h1 h2
    · exfalso; simp only [gmwCapVal, gmwOutBase, gmwGateBase] at hw; omega
    · exfalso; simp only [gmwCapVal, gmwOutBase, gmwGateBase] at hw; omega
    · rfl
    · exact ha.inputVal_ge w j hw
  wireCmd_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · cases hop : gmwSpecOp n wIn wOut C w with
      | none => rfl
      | some op =>
        have hlt := (gmwWireSpec_inBounds (gmwSpecOp_eq_some_iff.mp hop)).1
        omega
    · exact ha.wireCmd_ge w j hw
  wireCmd_op w j op hop := by
    dsimp only [gmwSimSyncHonest] at hop
    split_ifs at hop
    · exact (gmwWireSpec_inBounds (gmwSpecOp_eq_some_iff.mp hop)).2
    · exact ha.wireCmd_op w j op hop
  openVote_ge w r j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · simp only [decide_eq_false_iff_not]
      intro hmem
      have hlt := gmwOpenSpec_lt_cap (mem_gmwOpenSpec_iff.mpr hmem)
      omega
    · exact ha.openVote_ge w r j hw
  opened_ge := ha.opened_ge

private theorem applyAuthCmds_wireList {n wIn : ℕ} (i : Fin n) (x : BitString wIn)
    (L : List (ℕ × AuthGMWWireOp n)) (s : AuthGMWState n)
    (hbnd : ∀ p ∈ L, p.1 < s.cap ∧ p.2.inBounds s.cap = true)
    (hnodup : (L.map Prod.fst).Nodup)
    (hfree : ∀ p ∈ L, s.wireCmd p.1 i = none) :
    let s' := applyAuthCmds i (L.map (gmwWireCmd i x)) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.openVote = s.openVote ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j =
      if j = i then match L.find? (·.1 == w) with | some p => some p.2 | none => s.wireCmd w i
      else s.wireCmd w j) ∧
    (∀ w j, s'.inputVal w j =
      if j = i then
        match L.find? (·.1 == w) with
        | some (_, .input owner) => if i = owner then some (gmwInputBit i x w) else s.inputVal w i
        | _ => s.inputVal w i
      else s.inputVal w j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds]
  | cons hd rest ih =>
    obtain ⟨w₀, op₀⟩ := hd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hhd_bnd := hbnd (w₀, op₀) List.mem_cons_self
    have hhd_free := hfree (w₀, op₀) List.mem_cons_self
    let s₁ := (s.onInput i (gmwWireCmd i x (w₀, op₀))).2
    have hs₁ : s₁.cap = s.cap ∧ s₁.wires = s.wires ∧ s₁.openVote = s.openVote ∧
        s₁.opened = s.opened ∧ s₁.aborted = s.aborted ∧
        (∀ w j, s₁.wireCmd w j = if w = w₀ ∧ j = i then some op₀ else s.wireCmd w j) ∧
        (∀ w j, s₁.inputVal w j =
          match op₀ with
          | .input owner =>
            if i = owner ∧ w = w₀ ∧ j = owner then some (gmwInputBit i x w₀) else s.inputVal w j
          | .gate _ => s.inputVal w j) := by
      cases op₀ with
      | input owner =>
        have hif : w₀ < s.cap ∧ (s.wireCmd w₀ i).isNone = true :=
          ⟨hhd_bnd.1, by simp [hhd_free]⟩
        dsimp only [s₁, gmwWireCmd, AuthGMWState.onInput]
        rw [ite_eq_left hif]
        refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun w j => ?_⟩
        dsimp only
        by_cases hio : i = owner <;> simp [hio]
      | gate g =>
        have hif : w₀ < s.cap ∧ g.inBounds s.cap = true ∧ (s.wireCmd w₀ i).isNone = true :=
          ⟨hhd_bnd.1, hhd_bnd.2, by simp [hhd_free]⟩
        dsimp only [s₁, gmwWireCmd, AuthGMWState.onInput]
        rw [ite_eq_left hif]
        exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have ih' := ih s₁
      (fun p hp => hs₁.1.symm ▸ hbnd p (List.mem_cons_of_mem _ hp))
      hnodup'
      (fun p hp => by
        rw [hs₁.2.2.2.2.2.1]
        have hne : p.1 ≠ w₀ := fun heq => hnotmem ⟨p, hp, heq⟩
        simp [hne, hfree p (List.mem_cons_of_mem _ hp)])
    have hnone₀ : rest.find? (·.1 == w₀) = none := List.find?_eq_none.mpr fun p hp h =>
      hnotmem ⟨p, hp, beq_iff_eq.mp h⟩
    have hstep : applyAuthCmds i (List.map (gmwWireCmd i x) ((w₀, op₀) :: rest)) s =
        applyAuthCmds i (rest.map (gmwWireCmd i x)) s₁ := rfl
    rw [hstep]
    obtain ⟨hc, hw, hov, ho, ha, hcmd, hin⟩ := ih'
    refine ⟨hc.trans hs₁.1, hw.trans hs₁.2.1, hov.trans hs₁.2.2.1, ho.trans hs₁.2.2.2.1,
      ha.trans hs₁.2.2.2.2.1, fun w j => ?_, fun w j => ?_⟩
    · rw [hcmd]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, List.find?_cons]
        by_cases hww : w₀ = w
        · subst hww
          simp [hnone₀, hs₁.2.2.2.2.2.1]
        · simp [beq_eq_false_iff_ne.mpr hww, hs₁.2.2.2.2.2.1, Ne.symm hww]
      · simp [hji, hs₁.2.2.2.2.2.1]
    · rw [hin]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, List.find?_cons]
        by_cases hww : w₀ = w
        · subst hww
          simp only [beq_self_eq_true, hnone₀, hs₁.2.2.2.2.2.2]
          cases op₀ with
          | input owner => by_cases hio : j = owner <;> simp [hio]
          | gate _ => rfl
        · simp only [beq_eq_false_iff_ne.mpr hww, hs₁.2.2.2.2.2.2]
          cases hfind : rest.find? (·.1 == w) with
          | none =>
            cases op₀ with
            | input owner => by_cases hio : j = owner <;> simp [hio, Ne.symm hww]
            | gate _ => rfl
          | some p =>
            rcases p with ⟨pw, pop⟩
            cases pop with
            | input owner =>
              by_cases hio : j = owner
              · simp [hio]
              · simp only [hio, ↓reduceIte]
                cases op₀ with
                | input owner' => simp [Ne.symm hww]
                | gate _ => rfl
            | gate _ =>
              cases op₀ with
              | input owner' => simp [Ne.symm hww]
              | gate _ => rfl
      · simp only [hji, ↓reduceIte, hs₁.2.2.2.2.2.2]
        cases op₀ with
        | input owner =>
          by_cases hio : i = owner
          · subst hio
            simp [hji]
          · simp [hio]
        | gate _ => rfl

private theorem applyAuthCmds_openList {n : ℕ} (i : Fin n) (L : List (ℕ × Fin n))
    (s : AuthGMWState n) (hbnd : ∀ p ∈ L, p.1 < s.cap) :
    let s' := applyAuthCmds i (L.map fun p => AuthGMWInput.openTo p.1 p.2) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.inputVal = s.inputVal ∧ s'.wireCmd = s.wireCmd ∧
    s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w r j, s'.openVote w r j = if j = i ∧ (w, r) ∈ L then true else s.openVote w r j) := by
  induction L generalizing s with
  | nil => simp [applyAuthCmds]
  | cons hd rest ih =>
    obtain ⟨w₀, r₀⟩ := hd
    have hlt := hbnd (w₀, r₀) List.mem_cons_self
    let s₁ := (s.onInput i (.openTo w₀ r₀)).2
    have hs₁ : s₁ = { s with openVote := fun w r j =>
        if w = w₀ ∧ r = r₀ ∧ j = i then true else s.openVote w r j } := by
      simp [s₁, AuthGMWState.onInput, hlt]
    have hstep : applyAuthCmds i (List.map (fun p => AuthGMWInput.openTo p.1 p.2)
        ((w₀, r₀) :: rest)) s =
        applyAuthCmds i (rest.map fun p => AuthGMWInput.openTo p.1 p.2) s₁ := rfl
    rw [hstep]
    have ih' := ih s₁ (fun p hp => by rw [hs₁]; exact hbnd p (List.mem_cons_of_mem _ hp))
    obtain ⟨hc, hw, hi, hcmd, ho, ha, hov⟩ := ih'
    refine ⟨hc.trans (by rw [hs₁]), hw.trans (by rw [hs₁]), hi.trans (by rw [hs₁]),
      hcmd.trans (by rw [hs₁]), ho.trans (by rw [hs₁]), ha.trans (by rw [hs₁]), fun w r j => ?_⟩
    rw [hov, hs₁]
    dsimp only
    by_cases h1 : j = i ∧ (w, r) ∈ rest
    · simp [h1]
    · by_cases h2 : w = w₀ ∧ r = r₀ ∧ j = i
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        simp
      · have hnot : ¬ (j = i ∧ (w, r) ∈ (w₀, r₀) :: rest) := by
          rintro ⟨rfl, hmem⟩
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact h2 ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2, rfl⟩
          · exact h1 ⟨rfl, hmem'⟩
        simp only [h1, h2, hnot, ↓reduceIte]

private theorem applyAuthCmds_gmwPartyCmds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} (i : Fin n) (x : BitString wIn)
    {s : AuthGMWState n} (hcap : s.cap = gmwCapVal n wIn wOut C)
    (hfree : ∀ w, s.wireCmd w i = none) (hin0 : ∀ w, s.inputVal w i = none)
    (hov0 : ∀ w r, s.openVote w r i = false) :
    let s' := applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, s'.wireCmd w j = if j = i then gmwSpecOp n wIn wOut C w else s.wireCmd w j) ∧
    (∀ w j, s'.inputVal w j =
      if j = i then
        if h : w < n * wIn then
          if (finProdFinEquiv.symm ⟨w, h⟩).1 = i then some (x (finProdFinEquiv.symm ⟨w, h⟩).2)
          else none
        else none
      else s.inputVal w j) ∧
    (∀ w r j, s'.openVote w r j =
      if j = i then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else s.openVote w r j) := by
  obtain ⟨h1c, h1w, h1ov, h1o, h1ab, h1cmd, h1in⟩ := applyAuthCmds_wireList i x
    (gmwWireSpec n wIn wOut C) s (fun p hp => hcap ▸ gmwWireSpec_inBounds hp)
    (gmwWireSpec_nodup n wIn wOut C) (fun p _ => hfree p.1)
  set s₁ := applyAuthCmds i ((gmwWireSpec n wIn wOut C).map (gmwWireCmd i x)) s
  obtain ⟨h2c, h2w, h2in, h2cmd, h2o, h2ab, h2ov⟩ := applyAuthCmds_openList i
    (gmwOpenSpec n wIn wOut C) s₁ (fun p hp => by rw [h1c, hcap]; exact gmwOpenSpec_lt_cap hp)
  have hfold : applyAuthCmds i (gmwPartyCmds n wIn wOut C i x) s =
      applyAuthCmds i ((gmwOpenSpec n wIn wOut C).map fun p => AuthGMWInput.openTo p.1 p.2) s₁ := by
    simp [gmwPartyCmds, applyAuthCmds, s₁, List.foldl_append]
  rw [hfold]
  refine ⟨h2c.trans h1c, h2w.trans h1w, h2o.trans h1o, h2ab.trans h1ab,
    fun w j => ?_, fun w j => ?_, fun w r j => ?_⟩
  · rw [h2cmd, h1cmd]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, gmwSpecOp]
      cases hf : (gmwWireSpec n wIn wOut C).find? (·.1 == w) <;> simp [hfree]
    · simp [hji]
  · rw [h2in, h1in]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      by_cases hw : w < n * wIn
      · have hmem : (w, AuthGMWWireOp.input (finProdFinEquiv.symm ⟨w, hw⟩).1) ∈
            gmwWireSpec n wIn wOut C := by
          simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and]
          exact Or.inl (Or.inl (Or.inl ⟨⟨w, hw⟩, rfl⟩))
        have hspec := gmwSpecOp_eq_some_iff.mpr hmem
        obtain ⟨p, hfind, hp2⟩ := Option.map_eq_some_iff.mp hspec
        have hp1_b : (p.1 == w) = true :=
          List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
        have hp1 : p.1 = w := beq_iff_eq.mp hp1_b
        have hpeq : p = (w, .input (finProdFinEquiv.symm ⟨w, hw⟩).1) := Prod.ext hp1 hp2
        simp only [hfind, hpeq, hw, ↓reduceDIte, gmwInputBit]
        by_cases ho : (finProdFinEquiv.symm ⟨w, hw⟩).1 = j
        · rw [ite_eq_left ho, ite_eq_left ho.symm, ite_eq_left ho]
        · rw [ite_eq_right ho, ite_eq_right (Ne.symm ho), ite_eq_right ho, hin0]
      · simp only [hw, ↓reduceDIte]
        cases hfind : (gmwWireSpec n wIn wOut C).find? (·.1 == w) with
        | none => exact hin0 w
        | some p =>
          rcases p with ⟨pw, pop⟩
          cases pop with
          | gate _ => exact hin0 w
          | input owner =>
            have hmem := List.mem_of_find?_eq_some hfind
            have hp1_b : (pw == w) = true :=
              List.find?_some (p := fun q : ℕ × AuthGMWWireOp n => q.1 == w) hfind
            have hp1 : pw = w := beq_iff_eq.mp hp1_b
            have hlt : w < n * wIn := by
              rw [← hp1]
              simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
                List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hmem
              rcases hmem with ((⟨u, heq⟩ | ((heq | ⟨_, heq⟩) | heq)) | ⟨k, hk⟩) | ⟨_, heq⟩
              · exact (Prod.mk.inj heq).1 ▸ u.isLt
              · cases (Prod.mk.inj heq).2
              · cases (Prod.mk.inj heq).2
              · cases (Prod.mk.inj heq).2
              · cases hl : C.program.lines k with
                | mk op' ws =>
                  rw [hl] at hk
                  cases op' <;> simp [gmwLinePairs] at hk
              · cases (Prod.mk.inj heq).2
            exact absurd hlt hw
    · simp [hji]
  · rw [h2ov, h1ov]
    by_cases hji : j = i
    · subst hji; simp [mem_gmwOpenSpec_iff, hov0]
    · simp [hji]

/-! ### Deterministic execution equations for real and ideal machines -/

private abbrev gmwRealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  corruptRouter Cset (maliciousGMWAuthProtocol n wIn wOut C κ Cset)

private abbrev gmwIdealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  execMachine (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (maliciousGMWAuthSim n wIn wOut C) κ Cset

private theorem runFrom_sendAuthCmds {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), applyAuthCmds i cmds a) := by
  induction cmds generalizing a with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds, applyAuthCmds, List.foldl_cons, liftParty_bind, liftParty_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]
    have hstep : (((fAuthGMW n cap).toProtocol κ Cset).handle (.inl (i, cmd))).run a =
        pure (a.onInput i cmd) := rfl
    erw [hstep, pure_bind]
    exact ih (a.onInput i cmd).2

private theorem runFrom_sendAuthCmds_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (cmds : List (AuthGMWInput n)) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (sendAuthCmds i cmds)) a = pure ((), a) := by
  induction cmds with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [sendAuthCmds, liftParty_bind, liftParty_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
      StateT.run_pure, pure_bind]
    exact ih

private theorem runFrom_pollOpenList {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (ws : List ℕ) (a : AuthGMWState n)
    (hbnd : ∀ w ∈ ws, w < a.cap) (hdef : ∀ w ∈ ws, a.opened w i = true → (a.wires w).isSome) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (
        if ∀ w ∈ ws, a.opened w i = true then
          some (.output (ws.map fun w => (a.wires w).getD false))
        else if a.aborted then some .aborted
        else none,
        a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hw_lt : w < a.cap := hbnd w List.mem_cons_self
    have ih' := ih (fun u hu => hbnd u (List.mem_cons_of_mem _ hu))
      (fun u hu => hdef u (List.mem_cons_of_mem _ hu))
    simp only [pollOpenList, liftParty_bind, liftParty_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _ hi]
    have hq : (((fAuthGMW n cap).toProtocol κ Cset).handle (.inl (i, .queryOpen w))).run a =
        pure (a.onInput i (.queryOpen w)) := rfl
    erw [hq, pure_bind, Machine.runFrom_bind]
    by_cases hop : a.opened w i = true
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdef w List.mem_cons_self hop)
      have hstep : a.onInput i (.queryOpen w) = (some (.opened b), a) := by
        simp [AuthGMWState.onInput, hw_lt, hop, hb]
      rw [hstep]
      erw [ih', pure_bind]
      by_cases hrest : ∀ u ∈ rest, a.opened u i = true
      · have hall : ∀ u ∈ w :: rest, a.opened u i = true :=
          List.forall_mem_cons.mpr ⟨hop, hrest⟩
        erw [ite_eq_left hrest, ite_eq_left hall]
        simp only [liftParty_pure, hb, Option.getD_some, List.map_cons]
        exact Machine.runFrom_pure _ _ _
      · have hnot : ¬ ∀ u ∈ w :: rest, a.opened u i = true := fun h =>
          hrest fun u hu => h u (List.mem_cons_of_mem _ hu)
        erw [ite_eq_right hrest, ite_eq_right hnot]
        by_cases hab : a.aborted = true
        · erw [ite_eq_left hab, liftParty_pure]; exact Machine.runFrom_pure _ _ _
        · erw [ite_eq_right hab, liftParty_pure]; exact Machine.runFrom_pure _ _ _
    · have hnot : ¬ ∀ u ∈ w :: rest, a.opened u i = true := fun h =>
        hop (h w List.mem_cons_self)
      by_cases hab : a.aborted = true
      · have hstep : a.onInput i (.queryOpen w) = (some .aborted, a) := by
          simp [AuthGMWState.onInput, hw_lt, hop, hab]
        rw [hstep]
        erw [ih', pure_bind]
        erw [ite_eq_right hnot, ite_eq_left hab]
        by_cases hrest : ∀ u ∈ rest, a.opened u i = true
        · erw [ite_eq_left hrest, liftParty_pure]; exact Machine.runFrom_pure _ _ _
        · erw [ite_eq_right hrest, liftParty_pure]
          exact Machine.runFrom_pure _ _ _
      · have hstep : a.onInput i (.queryOpen w) = (none, a) := by
          simp [AuthGMWState.onInput, hw_lt, hop, hab]
        rw [hstep]
        erw [ih', pure_bind]
        erw [ite_eq_right hnot, ite_eq_right hab]
        by_cases hrest : ∀ u ∈ rest, a.opened u i = true
        · erw [ite_eq_left hrest, liftParty_pure]; exact Machine.runFrom_pure _ _ _
        · erw [ite_eq_right hrest, liftParty_pure]
          exact Machine.runFrom_pure _ _ _

private theorem runFrom_pollOpenList_mem {n : ℕ} {cap : ℕ → ℕ} (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (ws : List ℕ) (a : AuthGMWState n) :
    (corruptRouter Cset ((fAuthGMW n cap).toProtocol κ Cset)).runFrom
      (liftParty (pollOpenList i ws)) a =
      pure (if ws = [] then some (.output []) else none, a) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [pollOpenList, liftParty_bind, liftParty_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_mem _ _ hi,
      StateT.run_pure, pure_bind, Machine.runFrom_bind, ih, pure_bind]
    by_cases hnil : rest = [] <;>
      simp only [hnil, List.cons_ne_nil, ↓reduceIte, liftParty_pure] <;>
      exact Machine.runFrom_pure _ _ _

private theorem runFrom_gmwPollSFEStatus {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut))) sfe =
      pure (sfe.status, sfe) := by
  simp only [gmwPollSFEStatus, liftNet, Machine.liftRightProgram_bind,
    Machine.liftRightProgram_query]
  rfl

private theorem runFrom_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (a : AuthGMWState n) (L : List (Fin n)) (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)) sfe =
      pure ((), { sfe with
        inputs := fun i =>
          if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ L then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none }) := by
  induction L generalizing sfe with
  | nil =>
    have hEq : sfe = { sfe with
        inputs := fun i =>
          if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ ([] : List (Fin n)) then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none } := by
      cases sfe with | mk ins del ab =>
        congr 1
        funext i
        cases h : ins i <;> simp [h]
    rw [← hEq]
    dsimp only [gmwSimFlushCorruptAux, liftNet]
    rw [Machine.liftRightProgram_pure]
    rfl
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs with hc
    · rw [liftNet, Machine.liftRightProgram_bind]
      erw [Machine.runFrom_bind]
      simp only [queryNet, Machine.liftRightProgram_query]
      erw [Machine.runFrom_query, corruptRouter_fsfe_handle_inl_run _ _ hc, pure_bind]
      let f := MPC.circuitFunctionality n wIn wOut C
      let xc : BitString wIn := fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false
      dsimp only [liftNet] at ih
      erw [ih]
      congr 2
      have hupd : ∀ i,
          (if ((SFEState.input f c (.input xc) sfe).2.inputs i).isSome then
            (SFEState.input f c (.input xc) sfe).2.inputs i
          else if i ∈ Cset ∧ i ∈ cs then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none) =
          (if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ c :: cs then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none) := by
        intro i
        simp only [SFEState.input]
        by_cases hcn : (sfe.inputs c).isNone = true
        · simp only [hcn, ↓reduceIte]
          by_cases hic : i = c
          · subst hic
            have hnone : sfe.inputs i = none := Option.isNone_iff_eq_none.mp hcn
            simp only [Function.update_self, Option.isSome_some, ↓reduceIte, hnone,
              Option.isSome_none, Bool.false_eq_true, hc, List.mem_cons_self, and_self, xc]
          · simp only [Function.update_of_ne hic, List.mem_cons, hic, false_or]
        · simp only [eq_false hcn, ↓reduceIte]
          by_cases hic : i = c
          · subst hic
            have hs : (sfe.inputs i).isSome = true := by
              cases h : sfe.inputs i with
              | none => simp [h] at hcn
              | some _ => rfl
            simp only [hs, ↓reduceIte]
          · simp only [List.mem_cons, hic, false_or]
      have hd : (SFEState.input f c (.input xc) sfe).2.delivered = sfe.delivered := by
        dsimp only [SFEState.input]
        split_ifs <;> rfl
      have hab : (SFEState.input f c (.input xc) sfe).2.aborted = sfe.aborted := by
        dsimp only [SFEState.input]
        split_ifs <;> rfl
      cases h2 : (SFEState.input f c (.input xc) sfe).2
      rw [h2] at hd hab
      dsimp only at hd hab
      cases sfe
      dsimp only at hd hab ⊢
      subst hd hab
      congr 1
      funext i
      simpa only [h2] using hupd i
    · rw [ih]
      congr 2
      cases sfe with | mk ins del ab =>
        congr 1
        funext i
        by_cases hic : i = c <;> simp [hic, hc]

/-! ### Coupling invariant `GMWInv` and step preservation -/

private structure AuthSyncEq {n : ℕ} (Cset : Finset (Fin n)) (aR aS : AuthGMWState n) : Prop where
  cap_eq : aR.cap = aS.cap
  wireCmd_eq : aR.wireCmd = aS.wireCmd
  openVote_eq : aR.openVote = aS.openVote
  opened_eq : aR.opened = aS.opened
  aborted_eq : aR.aborted = aS.aborted
  wires_isSome : ∀ w, (aR.wires w).isSome = (aS.wires w).isSome
  inputVal_isSome : ∀ w j, (aR.inputVal w j).isSome = (aS.inputVal w j).isSome
  inputVal_corrupt : ∀ w, ∀ c ∈ Cset, aR.inputVal w c = aS.inputVal w c

private theorem AuthSyncEq.evalWireOp_isSome {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) (w : ℕ) (op : AuthGMWWireOp n) :
    (aR.evalWireOp w op).isSome = (aS.evalWireOp w op).isSome := by
  cases op with
  | input owner => exact h.inputVal_isSome w owner
  | gate g =>
    cases g with
    | const _ => rfl
    | not w₁ => simp [AuthGMWState.evalWireOp, h.wires_isSome]
    | xor w₁ w₂ =>
      simp only [AuthGMWState.evalWireOp]
      have h1 := h.wires_isSome w₁; have h2 := h.wires_isSome w₂
      cases hr₁ : aR.wires w₁ <;> cases hs₁ : aS.wires w₁ <;>
        cases hr₂ : aR.wires w₂ <;> cases hs₂ : aS.wires w₂ <;> simp_all
    | and w₁ w₂ =>
      simp only [AuthGMWState.evalWireOp]
      have h1 := h.wires_isSome w₁; have h2 := h.wires_isSome w₂
      cases hr₁ : aR.wires w₁ <;> cases hs₁ : aS.wires w₁ <;>
        cases hr₂ : aR.wires w₂ <;> cases hs₂ : aS.wires w₂ <;> simp_all

private theorem AuthSyncEq.onInput_corrupt {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) {c : Fin n} (_hc : c ∈ Cset)
    (x : AuthGMWInput n) (hx : ∀ w, x ≠ .queryOpen w) :
    (aR.onInput c x).1 = (aS.onInput c x).1 ∧
      AuthSyncEq Cset (aR.onInput c x).2 (aS.onInput c x).2 := by
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ (aR.wireCmd w c).isNone = true) ↔
        (w < aS.cap ∧ (aS.wireCmd w c).isNone = true) := by simp [h.cap_eq, h.wireCmd_eq]
    by_cases hcnd : w < aR.cap ∧ (aR.wireCmd w c).isNone = true
    · rw [ite_eq_left hcnd, ite_eq_left (hiff.mp hcnd)]
      refine ⟨rfl, h.cap_eq, ?_, h.openVote_eq, h.opened_eq, h.aborted_eq, h.wires_isSome,
        fun w' j => ?_, fun w' c' hc' => ?_⟩
      · funext w' j
        by_cases hww : w' = w ∧ j = c <;> simp [hww, h.wireCmd_eq]
      · by_cases hco : c = owner
        · simp only [hco, ↓reduceIte]
          by_cases hww : w' = w ∧ j = owner <;> simp [hww, h.inputVal_isSome]
        · simp [hco, h.inputVal_isSome]
      · by_cases hco : c = owner
        · simp only [hco, ↓reduceIte]
          by_cases hww : w' = w ∧ c' = owner <;> simp [hww, h.inputVal_corrupt w' c' hc']
        · simp [hco, h.inputVal_corrupt w' c' hc']
    · rw [ite_eq_right hcnd, ite_eq_right (hiff.not.mp hcnd)]
      exact ⟨rfl, h⟩
  | gate w op =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ op.inBounds aR.cap = true ∧ (aR.wireCmd w c).isNone = true) ↔
        (w < aS.cap ∧ op.inBounds aS.cap = true ∧ (aS.wireCmd w c).isNone = true) := by
      simp [h.cap_eq, h.wireCmd_eq]
    by_cases hcnd : w < aR.cap ∧ op.inBounds aR.cap = true ∧ (aR.wireCmd w c).isNone = true
    · rw [ite_eq_left hcnd, ite_eq_left (hiff.mp hcnd)]
      refine ⟨rfl, h.cap_eq, ?_, h.openVote_eq, h.opened_eq, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' j
      by_cases hww : w' = w ∧ j = c <;> simp [hww, h.wireCmd_eq]
    · rw [ite_eq_right hcnd, ite_eq_right (hiff.not.mp hcnd)]
      exact ⟨rfl, h⟩
  | openTo w r =>
    dsimp only [AuthGMWState.onInput]
    by_cases hcnd : w < aR.cap
    · rw [ite_eq_left hcnd, ite_eq_left (h.cap_eq ▸ hcnd)]
      refine ⟨rfl, h.cap_eq, h.wireCmd_eq, ?_, h.opened_eq, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' r' j
      by_cases hww : w' = w ∧ r' = r ∧ j = c <;> simp [hww, h.openVote_eq]
    · rw [ite_eq_right hcnd, ite_eq_right (h.cap_eq ▸ hcnd)]
      exact ⟨rfl, h⟩
  | queryWire w =>
    dsimp only [AuthGMWState.onInput]
    have hiff : (w < aR.cap ∧ (aR.wires w).isSome = true) ↔
        (w < aS.cap ∧ (aS.wires w).isSome = true) := by simp [h.cap_eq, h.wires_isSome]
    by_cases h1 : w < aR.cap ∧ (aR.wires w).isSome = true
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      exact ⟨rfl, h⟩
    · rw [ite_eq_right h1, ite_eq_right (hiff.not.mp h1), h.aborted_eq]
      split_ifs <;> exact ⟨rfl, h⟩
  | queryOpen w => exact absurd rfl (hx w)

private theorem AuthSyncEq.onBackdoor {n : ℕ} {Cset : Finset (Fin n)}
    {aR aS : AuthGMWState n} (h : AuthSyncEq Cset aR aS) (bq : AuthGMWBackQ n) :
    (aR.onBackdoor bq).1 = (aS.onBackdoor bq).1 ∧
      AuthSyncEq Cset (aR.onBackdoor bq).2 (aS.onBackdoor bq).2 := by
  cases bq with
  | queryWire w op =>
    simp only [AuthGMWState.onBackdoor, h.cap_eq, h.wireCmd_eq, h.wires_isSome, h.aborted_eq]
    split_ifs <;> exact ⟨rfl, h⟩
  | queryOpen w r =>
    simp only [AuthGMWState.onBackdoor, h.cap_eq, h.openVote_eq, h.opened_eq, h.aborted_eq]
    split_ifs <;> exact ⟨rfl, h⟩
  | deliverWire w op =>
    dsimp only [AuthGMWState.onBackdoor]
    have hnone : (aR.wires w).isNone = (aS.wires w).isNone := by
      have := h.wires_isSome w; cases hr : aR.wires w <;> cases hs : aS.wires w <;> simp_all
    by_cases hcnd : w < aR.cap ∧ op.inBounds aR.cap = true ∧ (!aR.aborted) = true ∧
        (aR.wires w).isNone = true ∧ ∀ i : Fin n, aR.wireCmd w i = some op
    · have hcndS : w < aS.cap ∧ op.inBounds aS.cap = true ∧ (!aS.aborted) = true ∧
          (aS.wires w).isNone = true ∧ ∀ i : Fin n, aS.wireCmd w i = some op := by
        simpa [h.cap_eq, h.aborted_eq, hnone, h.wireCmd_eq] using hcnd
      rw [ite_eq_left hcnd, ite_eq_left hcndS]
      have hev := h.evalWireOp_isSome w op
      cases hr : aR.evalWireOp w op with
      | none =>
        cases hs : aS.evalWireOp w op with
        | none => exact ⟨rfl, h⟩
        | some _ => rw [hr, hs] at hev; cases hev
      | some vR =>
        cases hs : aS.evalWireOp w op with
        | none => rw [hr, hs] at hev; cases hev
        | some vS =>
          refine ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, h.opened_eq, h.aborted_eq,
            fun w' => ?_, h.inputVal_isSome, h.inputVal_corrupt⟩
          by_cases hww : w' = w <;> simp [hww, h.wires_isSome]
    · have hcndS : ¬ (w < aS.cap ∧ op.inBounds aS.cap = true ∧ (!aS.aborted) = true ∧
          (aS.wires w).isNone = true ∧ ∀ i : Fin n, aS.wireCmd w i = some op) := by
        simpa [h.cap_eq, h.aborted_eq, hnone, h.wireCmd_eq] using hcnd
      rw [ite_eq_right hcnd, ite_eq_right hcndS]; exact ⟨rfl, h⟩
  | deliverOpen w r =>
    dsimp only [AuthGMWState.onBackdoor]
    by_cases hcnd : w < aR.cap ∧ (!aR.aborted) = true ∧ (aR.wires w).isSome = true ∧
        ∀ i : Fin n, aR.openVote w r i = true
    · have hcndS : w < aS.cap ∧ (!aS.aborted) = true ∧ (aS.wires w).isSome = true ∧
          ∀ i : Fin n, aS.openVote w r i = true := by
        simpa [h.cap_eq, h.aborted_eq, h.wires_isSome, h.openVote_eq] using hcnd
      rw [ite_eq_left hcnd, ite_eq_left hcndS]
      refine ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, ?_, h.aborted_eq, h.wires_isSome,
        h.inputVal_isSome, h.inputVal_corrupt⟩
      funext w' r'; by_cases hww : w' = w ∧ r' = r <;> simp [hww, h.opened_eq]
    · have hcndS : ¬ (w < aS.cap ∧ (!aS.aborted) = true ∧ (aS.wires w).isSome = true ∧
          ∀ i : Fin n, aS.openVote w r i = true) := by
        simpa [h.cap_eq, h.aborted_eq, h.wires_isSome, h.openVote_eq] using hcnd
      rw [ite_eq_right hcnd, ite_eq_right hcndS]; exact ⟨rfl, h⟩
  | abort =>
    exact ⟨rfl, h.cap_eq, h.wireCmd_eq, h.openVote_eq, h.opened_eq, rfl,
      h.wires_isSome, h.inputVal_isSome, h.inputVal_corrupt⟩

/-- Wire dependency closure invariant: every defined wire comes from `gmwWireSpec`, its operands
are defined, and defined input wires have committed `inputVal` and locked `wireCmd`. -/
private structure WireDeps (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) : Prop where
  spec : ∀ w, (a.wires w).isSome = true → ∃ op, (w, op) ∈ gmwWireSpec n wIn wOut C ∧
    (∀ u ∈ op.deps, (a.wires u).isSome = true) ∧
    (∀ owner, op = .input owner →
      (a.inputVal w owner).isSome = true ∧ a.wireCmd w owner = some (.input owner))

private theorem WireDeps.barrier_le {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) :
    ∀ t ≤ n * wIn, (a.wires (gmwBarrier n wIn t)).isSome = true →
      ∀ s < t, (a.wires s).isSome = true := by
  intro t ht hdef
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    have hmem : (gmwBarrier n wIn (t + 1),
        AuthGMWWireOp.gate (.xor (gmwBarrier n wIn t) t)) ∈ gmwWireSpec n wIn wOut C := by
      simp only [gmwWireSpec, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
        true_and]
      exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨⟨t, by omega⟩, rfl⟩))))
    obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hdef
    have hop_eq : op = .gate (.xor (gmwBarrier n wIn t) t) := by
      have h1 := gmwSpecOp_eq_some_iff.mpr hop
      have h2 := gmwSpecOp_eq_some_iff.mpr hmem
      exact Option.some.inj (h1.symm.trans h2)
    subst hop_eq
    have hprev := hdeps (gmwBarrier n wIn t) (by simp [AuthGMWWireOp.deps])
    have hcur := hdeps t (by simp [AuthGMWWireOp.deps])
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · exact ih (Nat.le_of_lt ht) hprev s hlt
    · exact hcur

private theorem WireDeps.allInputs_of_openWire {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {a : AuthGMWState n}
    (hd : WireDeps n wIn wOut C a) {w : ℕ} {r : Fin n}
    (hopen : w ∈ gmwPartyOpenWires n wIn wOut C r) (hdef : (a.wires w).isSome = true) :
    ∀ (i : Fin n) (k : Fin wIn),
      (a.inputVal (gmwInputWire n wIn i k) i).isSome = true ∧
      a.wireCmd (gmwInputWire n wIn i k) i = some (.input i) := by
  have hzb : (a.wires (gmwZeroBarrier n wIn)).isSome = true := by
    simp only [gmwPartyOpenWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hopen
    rcases hopen with rfl | ⟨j, rfl⟩
    · exact hdef
    · obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hdef
      have hmem : (gmwOutWire n wIn wOut C r j,
          AuthGMWWireOp.gate (.xor (gmwWireId n wIn C.size (C.outputs (finProdFinEquiv (r, j))))
            (gmwZeroBarrier n wIn))) ∈ gmwWireSpec n wIn wOut C := by
        simp only [gmwWireSpec, gmwOutWire, List.mem_append, List.mem_map, List.mem_finRange,
          true_and]
        exact Or.inr ⟨finProdFinEquiv (r, j), rfl⟩
      have hop_eq := Option.some.inj
        ((gmwSpecOp_eq_some_iff.mpr hop).symm.trans (gmwSpecOp_eq_some_iff.mpr hmem))
      subst hop_eq
      exact hdeps (gmwZeroBarrier n wIn) (by simp [AuthGMWWireOp.deps])
  obtain ⟨op, hop, hdeps, _⟩ := hd.spec _ hzb
  have hop_eq := Option.some.inj ((gmwSpecOp_eq_some_iff.mpr hop).symm.trans
    (gmwSpecOp_eq_some_iff.mpr (mem_gmwWireSpec_zeroBarrier n wIn wOut C)))
  subst hop_eq
  have hb := hdeps (gmwBarrier n wIn (n * wIn)) (by simp [AuthGMWWireOp.deps])
  intro i k
  have hwi := hd.barrier_le (n * wIn) (le_refl _) hb (gmwInputWire n wIn i k)
    (finProdFinEquiv (i, k)).isLt
  obtain ⟨op', hop', _, hin⟩ := hd.spec _ hwi
  have hmem : (gmwInputWire n wIn i k, AuthGMWWireOp.input i) ∈ gmwWireSpec n wIn wOut C := by
    simp only [gmwWireSpec, gmwInputWire, List.mem_append, List.mem_map, List.mem_finRange,
      true_and]
    exact Or.inl (Or.inl (Or.inl ⟨finProdFinEquiv (i, k), by simp⟩))
  have hop'_eq := Option.some.inj
    ((gmwSpecOp_eq_some_iff.mpr hop').symm.trans (gmwSpecOp_eq_some_iff.mpr hmem))
  exact hin i hop'_eq

/-- Main simulation invariant coupling real `(st, aR)` and ideal `(bS, sfe)` when
`∃ h₀, h₀ ∉ Cset`. -/
private structure GMWInv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (rSt : (Fin n → Bool) × AuthGMWState n)
    (iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)) : Prop where
  inBoundsR : rSt.2.InBounds (gmwCapVal n wIn wOut C)
  submitted_eq : ∀ h ∉ Cset, rSt.1 h = (iSt.2.inputs h).isSome
  honest_unsub : ∀ h ∉ Cset, rSt.1 h = false →
    (∀ w, rSt.2.wireCmd w h = none) ∧ (∀ w, rSt.2.inputVal w h = none) ∧
    (∀ w r, rSt.2.openVote w r h = false)
  honest_sub : ∀ h ∉ Cset, rSt.1 h = true →
    (∀ w, rSt.2.wireCmd w h = gmwSpecOp n wIn wOut C w) ∧
    (∀ w r, rSt.2.openVote w r h = decide (w ∈ gmwPartyOpenWires n wIn wOut C r)) ∧
    (∀ xh, iSt.2.inputs h = some xh → ∀ k, rSt.2.inputVal (gmwInputWire n wIn h k) h = some (xh k))
  corrupt_inputs : ∀ c ∈ Cset, ∀ xc, iSt.2.inputs c = some xc →
    ∀ k, rSt.2.inputVal (gmwInputWire n wIn c k) c = some (xc k)
  sync : AuthSyncEq Cset rSt.2 (gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState)
  wire_deps : WireDeps n wIn wOut C rSt.2
  wires_val : ∀ x : Fin n → BitString wIn,
    (∀ i k b, rSt.2.inputVal (gmwInputWire n wIn i k) i = some b → x i k = b) →
    ∀ w b, rSt.2.wires w = some b → b = gmwExpectedVal n wIn wOut C x w
  opened_spec : ∀ w r, rSt.2.opened w r = true →
    w ∈ gmwPartyOpenWires n wIn wOut C r ∧ (rSt.2.wires w).isSome = true
  delivered_honest : ∀ h ∉ Cset,
    iSt.2.delivered h = decide (∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true)
  delivered_corrupt : ∀ c ∈ Cset, (∃ w, rSt.2.opened w c = true) → iSt.2.delivered c = true
  delivered_allSub : ∀ i, iSt.2.delivered i = true → iSt.2.allSubmitted = true
  aborted_eq : rSt.2.aborted = iSt.2.aborted
  inputVal_of_cmd_none : ∀ w j, rSt.2.wireCmd w j = none → rSt.2.inputVal w j = none

private theorem GMWInv.eval_wire_of_allSub {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true)
    {w : ℕ} {b : Bool} (hw : rSt.2.wires w = some b) :
    b = gmwExpectedVal n wIn wOut C (fun i => (iSt.2.inputs i).get (hall i)) w := by
  refine hI.wires_val _ (fun i k b' hval => ?_) w b hw
  obtain ⟨xi, hxi⟩ := Option.isSome_iff_exists.mp (hall i)
  have hget : (iSt.2.inputs i).get (hall i) = xi := by simp [hxi]
  rw [hget]
  by_cases hi : i ∈ Cset
  · exact Option.some.inj ((hI.corrupt_inputs i hi xi hxi k).symm.trans hval)
  · have hsub : rSt.1 i = true := by rw [hI.submitted_eq i hi, hxi]; rfl
    exact Option.some.inj (((hI.honest_sub i hi hsub).2.2 xi hxi k).symm.trans hval)

private theorem gmwSimSyncHonest_eq_self {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub : Fin n → Bool} {a : AuthGMWState n}
    (ha : ∀ h ∉ Cset, sub h = true →
      (∀ w, a.wireCmd w h = gmwSpecOp n wIn wOut C w) ∧
      (∀ w, a.inputVal w h = if hw : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, hw⟩).1 = h then some false else none else none) ∧
      (∀ w r, a.openVote w r h = decide (w ∈ gmwPartyOpenWires n wIn wOut C r))) :
    gmwSimSyncHonest C Cset sub a = a := by
  cases a
  simp only [gmwSimSyncHonest]
  congr 1
  · funext w j; by_cases hj : j ∉ Cset ∧ sub j = true
    · simp only [hj]; exact (ha j hj.1 hj.2).2.1 w |>.symm
    · simp [hj]
  · funext w j; by_cases hj : j ∉ Cset ∧ sub j = true
    · simp only [hj]; exact (ha j hj.1 hj.2).1 w |>.symm
    · simp [hj]
  · funext w r j; by_cases hj : j ∉ Cset ∧ sub j = true
    · simp only [hj]; exact (ha j hj.1 hj.2).2.2 w r |>.symm
    · simp [hj]

private theorem gmwSimSyncHonest_ofAuthState_eq {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub sub' : Fin n → Bool} {a a' : AuthGMWState n}
    (hin : a'.InBounds (gmwCapVal n wIn wOut C))
    (hsub : ∀ h ∉ Cset, sub' h = sub h)
    (hcmd : ∀ h ∉ Cset, ∀ w, a'.wireCmd w h = (gmwSimSyncHonest C Cset sub a).wireCmd w h)
    (hinV : ∀ h ∉ Cset, ∀ w, a'.inputVal w h = (gmwSimSyncHonest C Cset sub a).inputVal w h)
    (hov : ∀ h ∉ Cset, ∀ w r, a'.openVote w r h =
      (gmwSimSyncHonest C Cset sub a).openVote w r h) :
    gmwSimSyncHonest C Cset sub'
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) a').toAuthState = a' := by
  rw [BoundedAuthState.toAuthState_ofAuthState hin]
  refine gmwSimSyncHonest_eq_self fun h hh hsh => ?_
  have hsh' : sub h = true := (hsub h hh).symm.trans hsh
  exact ⟨fun w => by rw [hcmd h hh w]; simp [gmwSimSyncHonest, hh, hsh'],
    fun w => by rw [hinV h hh w]; simp [gmwSimSyncHonest, hh, hsh'],
    fun w r => by rw [hov h hh w r]; simp [gmwSimSyncHonest, hh, hsh']⟩

private theorem AuthGMWState.onBackdoor_fields {n : ℕ} (bq : AuthGMWBackQ n) (a : AuthGMWState n) :
    (a.onBackdoor bq).2.wireCmd = a.wireCmd ∧
    (a.onBackdoor bq).2.inputVal = a.inputVal ∧
    (a.onBackdoor bq).2.openVote = a.openVote := by
  cases bq with
  | deliverWire _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs
    · cases a.evalWireOp _ _ <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | deliverOpen _ _ | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | abort => exact ⟨rfl, rfl, rfl⟩

private theorem gmwInv_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n)) :
    GMWInv C Cset (fun _ => false, { cap := gmwCapVal n wIn wOut C }) ({}, {}) := by
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, (fun _ _ _ h => nomatch h),
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), ?_, ⟨fun _ h => nomatch h⟩,
    (fun _ _ _ _ h => nomatch h), (fun _ _ h => nomatch h), fun h _ => ?_,
    (fun _ _ ⟨_, h⟩ => nomatch h), (fun _ h => nomatch h), rfl, fun _ _ _ => rfl⟩
  · refine ⟨rfl, ?_, ?_, ?_, rfl, fun _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · funext w j; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · funext w r j; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · funext w r; simp [gmwSimSyncHonest, BoundedAuthState.toAuthState]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
    · simp [gmwSimSyncHonest, BoundedAuthState.toAuthState, SFEState.status]
  · symm; rw [decide_eq_false_iff_not]; intro hall
    have := hall _ List.mem_cons_self; cases this

private theorem gmwStep_honest_input {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) (x : BitString wIn) :
    let rSt' := if rSt.1 h then rSt
      else (Function.update rSt.1 h true,
        applyAuthCmds h (gmwPartyCmds n wIn wOut C h x) rSt.2)
    let iSt' :=
      (iSt.1, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) h (.input x) iSt.2).2)
    GMWInv C Cset rSt' iSt' := by
  have hsub := hI.submitted_eq h hh
  by_cases hst : rSt.1 h = true
  · have hisSome : (iSt.2.inputs h).isSome = true := hsub.symm.trans hst
    have hnone : (iSt.2.inputs h).isNone = false := by
      cases hi : iSt.2.inputs h <;> simp [hi] at hisSome ⊢
    simpa [hst, SFEState.input, hnone] using hI
  · have hstf : rSt.1 h = false := Bool.eq_false_iff.mpr hst
    have hnone : (iSt.2.inputs h).isNone = true := by
      cases hi : iSt.2.inputs h with
      | none => rfl
      | some _ => rw [hi, hstf] at hsub; cases hsub
    obtain ⟨hfree, hin0, hov0⟩ := hI.honest_unsub h hh hstf
    obtain ⟨hcap, hwires, hopen, hab, hcmd, hin, hov⟩ :=
      applyAuthCmds_gmwPartyCmds h x hI.inBoundsR.cap_eq hfree hin0 hov0
    set a' := applyAuthCmds h (gmwPartyCmds n wIn wOut C h x) rSt.2
    set sfe' : SFEState n (BitString wIn) :=
      { iSt.2 with inputs := Function.update iSt.2.inputs h (some x) }
    simp only [hstf, Bool.false_eq_true, ↓reduceIte, SFEState.input, hnone]
    change GMWInv C Cset (Function.update rSt.1 h true, a') (iSt.1, sfe')
    have hinB : a'.InBounds (gmwCapVal n wIn wOut C) := by
      have hfold : ∀ (cmds : List (AuthGMWInput n)) (s : AuthGMWState n),
          s.InBounds (gmwCapVal n wIn wOut C) →
          (applyAuthCmds h cmds s).InBounds (gmwCapVal n wIn wOut C) := by
        intro cmds
        induction cmds with
        | nil => exact fun _ hs => hs
        | cons c cs ih => exact fun s hs => ih _ (hs.onInput h c)
      exact hfold _ _ hI.inBoundsR
    refine ⟨hinB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hab.trans hI.aborted_eq, ?_⟩
    · intro j hj
      by_cases hjh : j = h <;> simp [sfe', hjh, hI.submitted_eq j hj]
    · intro j hj hjf
      dsimp only at hjf
      have hjh : j ≠ h := fun heq => by simp [heq] at hjf
      rw [Function.update_of_ne hjh] at hjf
      obtain ⟨h1, h2, h3⟩ := hI.honest_unsub j hj hjf
      exact ⟨fun w => by simp [hcmd, hjh, h1], fun w => by simp [hin, hjh, h2],
        fun w r => by simp [hov, hjh, h3]⟩
    · intro j hj hjt
      dsimp only at hjt
      by_cases hjh : j = h
      · subst hjh
        refine ⟨fun w => by simp [hcmd], fun w r => by simp [hov], fun xj hxj k => ?_⟩
        simp only [sfe', Function.update_self, Option.some.injEq] at hxj
        subst hxj
        rw [hin]
        simp only [↓reduceIte, gmwInputWire, (finProdFinEquiv (j, k)).isLt, ↓reduceDIte, Fin.eta,
          Equiv.symm_apply_apply]
      · rw [Function.update_of_ne hjh] at hjt
        obtain ⟨h1, h2, h3⟩ := hI.honest_sub j hj hjt
        refine ⟨fun w => by simp [hcmd, hjh, h1], fun w r => by simp [hov, hjh, h2],
          fun xj hxj k => ?_⟩
        rw [hin, ite_eq_right hjh]
        exact h3 xj (by simpa [sfe', Function.update_of_ne hjh] using hxj) k
    · intro c hc xc hxc k
      have hch : c ≠ h := fun heq => hh (heq ▸ hc)
      rw [hin, ite_eq_right hch]
      exact hI.corrupt_inputs c hc xc (by simpa [sfe', Function.update_of_ne hch] using hxc) k
    · refine ⟨hcap.trans hI.sync.cap_eq, ?_, ?_, hopen.trans hI.sync.opened_eq,
        hab.trans hI.sync.aborted_eq, fun w => hwires ▸ hI.sync.wires_isSome w,
        fun w j => ?_, fun w c hc => ?_⟩
      · funext w j
        rw [hcmd]
        by_cases hjh : j = h
        · simp [hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
        · simp only [hjh, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe',
            Function.update_of_ne hjh]
          exact congrFun (congrFun hI.sync.wireCmd_eq w) j
      · funext w r j
        rw [hov]
        by_cases hjh : j = h
        · simp [hjh, gmwSimSyncHonest, SFEState.status, sfe', hh]
        · simp only [hjh, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe',
            Function.update_of_ne hjh]
          exact congrFun (congrFun (congrFun hI.sync.openVote_eq w) r) j
      · rw [hin]
        by_cases hjh : j = h
        · subst hjh
          simp only [↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe', Function.update_self,
            Option.isSome_some, hh, not_false_eq_true, and_self]
          split_ifs <;> rfl
        · simp only [hjh, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe',
            Function.update_of_ne hjh]
          exact hI.sync.inputVal_isSome w j
      · have hch : c ≠ h := fun heq => hh (heq ▸ hc)
        rw [hin]
        simp only [hch, ↓reduceIte, gmwSimSyncHonest, SFEState.status, sfe',
          Function.update_of_ne hch]
        exact hI.sync.inputVal_corrupt w c hc
    · refine ⟨fun w hw => ?_⟩
      rw [hwires] at hw
      obtain ⟨op, hop, hdeps, hin'⟩ := hI.wire_deps.spec w hw
      refine ⟨op, hop, fun u hu => hwires ▸ hdeps u hu, fun owner heq => ?_⟩
      obtain ⟨h1, h2⟩ := hin' owner heq
      have hne : owner ≠ h := fun hoh => by simp [hoh, hfree w] at h2
      simp [hin, hcmd, hne, h1, h2]
    · intro x' hx' w b hw
      rw [hwires] at hw
      refine hI.wires_val x' (fun i k b' hval => ?_) w b hw
      have hne : i ≠ h := fun hih => by simp [hih, hin0] at hval
      exact hx' i k b' (by simp [hin, hne, hval])
    · exact fun w r hop => ⟨(hI.opened_spec w r (hopen ▸ hop)).1,
        hwires ▸ (hI.opened_spec w r (hopen ▸ hop)).2⟩
    · exact fun j hj => by simpa [sfe', hopen] using hI.delivered_honest j hj
    · exact fun c hc ⟨w, hw⟩ => hI.delivered_corrupt c hc ⟨w, hopen ▸ hw⟩
    · intro i hi
      have hall := hI.delivered_allSub i hi
      simp only [SFEState.allSubmitted, decide_eq_true_eq] at hall ⊢
      intro j
      by_cases hjh : j = h <;> simp [sfe', hjh, hall j]
    · intro w j hj
      rw [hcmd] at hj
      rw [hin]
      by_cases hjh : j = h
      · subst hjh
        simp only [↓reduceIte] at hj ⊢
        split_ifs with hw
        · exfalso
          have hmem : (w, AuthGMWWireOp.input (finProdFinEquiv.symm ⟨w, hw⟩).1) ∈
              gmwWireSpec n wIn wOut C := by
            simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and]
            exact Or.inl (Or.inl (Or.inl ⟨⟨w, hw⟩, rfl⟩))
          have hsome := gmwSpecOp_eq_some_iff.mpr hmem
          rw [hj] at hsome
          cases hsome
        · rfl
        · rfl
      · simp only [hjh, ↓reduceIte] at hj ⊢
        exact hI.inputVal_of_cmd_none w j hj

private theorem gmwStep_honest_query {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {h : Fin n} (hh : h ∉ Cset) :
    (match
      (if ∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true then
        some (SFEOutput.output ((gmwPartyOpenWires n wIn wOut C h).map
          fun w => (rSt.2.wires w).getD false))
      else if rSt.2.aborted then some .aborted else none) with
      | some (.output (_ :: bs)) => some (.output fun j : Fin wOut => bs.getD j.val false)
      | some .aborted => some .aborted
      | _ => none) =
      iSt.2.partyOutput (MPC.circuitFunctionality n wIn wOut C) h := by
  simp only [SFEState.partyOutput, hI.delivered_honest h hh, hI.aborted_eq]
  by_cases hall : ∀ w ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened w h = true
  · have hsub : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      have hd := hI.delivered_allSub h (by rw [hI.delivered_honest h hh]; exact decide_eq_true hall)
      simpa [SFEState.allSubmitted] using hd
    rw [ite_eq_left hall, decide_eq_true hall, ite_eq_left rfl]
    simp only [SFEState.eval?, gmwPartyOpenWires, List.map_cons, List.map_map]
    rw [dite_eq_left hsub, Option.map_some]
    congr 2; funext j
    have hmem : gmwOutWire n wIn wOut C h j ∈ gmwPartyOpenWires n wIn wOut C h := by
      simp [gmwPartyOpenWires]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.opened_spec _ h (hall _ hmem)).2
    have hval := hI.eval_wire_of_allSub hsub hb
    rw [gmwExpectedVal_outWire] at hval
    simp [List.getD_eq_getElem?_getD, j.isLt, hb, hval]
  · rw [ite_eq_right hall, decide_eq_false hall]
    cases hab : iSt.2.aborted <;> simp

private theorem gmwStep_corrupt_input {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) {c : Fin n} (hc : c ∈ Cset) (x : AuthGMWInput n)
    (hx : ∀ w, x ≠ .queryOpen w) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (rSt.2.onInput c x).1 = (aS₁.onInput c x).1 ∧
    GMWInv C Cset (rSt.1, (rSt.2.onInput c x).2)
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (aS₁.onInput c x).2, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  obtain ⟨hrep, hsync'⟩ := hI.sync.onInput_corrupt hc x hx
  have hon_ne : ∀ (s : AuthGMWState n),
      (∀ w j, j ≠ c → (s.onInput c x).2.wireCmd w j = s.wireCmd w j) ∧
      (∀ w j, j ≠ c → (s.onInput c x).2.inputVal w j = s.inputVal w j) ∧
      (∀ w r j, j ≠ c → (s.onInput c x).2.openVote w r j = s.openVote w r j) := fun s => by
    cases x with
    | commitInput w owner b =>
      dsimp only [AuthGMWState.onInput]
      split_ifs with h1 h2
      · subst h2
        exact ⟨fun _ _ hne => by simp [hne], fun _ _ hne => by simp [hne], fun _ _ _ _ => rfl⟩
      · exact ⟨fun _ _ hne => by simp [hne], fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
      · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | gate w op =>
      dsimp only [AuthGMWState.onInput]
      split_ifs <;>
        exact ⟨fun _ _ hne => by simp [hne], fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | openTo w r =>
      dsimp only [AuthGMWState.onInput]
      split_ifs <;>
        exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ hne => by simp [hne]⟩
    | queryWire _ | queryOpen _ =>
      dsimp only [AuthGMWState.onInput]
      split_ifs <;> exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hsync_rt : gmwSimSyncHonest C Cset iSt.2.status.submitted
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) (aS₁.onInput c x).2).toAuthState =
      (aS₁.onInput c x).2 := by
    obtain ⟨hcS, hiS, hoS⟩ := hon_ne aS₁
    exact gmwSimSyncHonest_ofAuthState_eq
      ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onInput c x)
      (fun _ _ => rfl)
      (fun h hh w => hcS w h fun heq => hh (heq ▸ hc))
      (fun h hh w => hiS w h fun heq => hh (heq ▸ hc))
      (fun h hh w r => hoS w r h fun heq => hh (heq ▸ hc))
  obtain ⟨hcmd_ne, hin_ne, hov_ne⟩ := hon_ne rSt.2
  have hbase : (rSt.2.onInput c x).2.wires = rSt.2.wires ∧
      (rSt.2.onInput c x).2.opened = rSt.2.opened ∧
      (rSt.2.onInput c x).2.aborted = rSt.2.aborted ∧
      (∀ w j b, rSt.2.inputVal w j = some b → (rSt.2.onInput c x).2.inputVal w j = some b) ∧
      (∀ w j op, rSt.2.wireCmd w j = some op → (rSt.2.onInput c x).2.wireCmd w j = some op) ∧
      (∀ w j, (rSt.2.onInput c x).2.wireCmd w j = none →
        (rSt.2.onInput c x).2.inputVal w j = none) := by
    cases x with
    | commitInput w owner b =>
      dsimp only [AuthGMWState.onInput]
      by_cases h1 : w < rSt.2.cap ∧ (rSt.2.wireCmd w c).isNone = true
      · rw [ite_eq_left h1]
        refine ⟨rfl, rfl, rfl, fun w' j b' hb' => ?_, fun w' j op' hop' => ?_, fun w' j hj => ?_⟩
        · dsimp only
          by_cases hio : c = owner
          · subst hio
            simp only [↓reduceIte]
            by_cases hwj : w' = w ∧ j = c
            · obtain ⟨rfl, rfl⟩ := hwj
              have hnone := hI.inputVal_of_cmd_none w' j (Option.isNone_iff_eq_none.mp h1.2)
              rw [hnone] at hb'
              cases hb'
            · simp [hwj, hb']
          · simp [hio, hb']
        · dsimp only
          by_cases hwj : w' = w ∧ j = c
          · obtain ⟨rfl, rfl⟩ := hwj
            rw [hop'] at h1
            simp at h1
          · simp [hwj, hop']
        · dsimp only at hj ⊢
          by_cases hwj : w' = w ∧ j = c
          · simp [hwj] at hj
          · simp only [hwj, ↓reduceIte] at hj
            by_cases hio : c = owner
            · subst hio
              simp [hwj, hI.inputVal_of_cmd_none w' j hj]
            · simp [hio, hI.inputVal_of_cmd_none w' j hj]
      · rw [ite_eq_right h1]
        exact ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ _ h => h, hI.inputVal_of_cmd_none⟩
    | gate w op =>
      dsimp only [AuthGMWState.onInput]
      by_cases h1 : w < rSt.2.cap ∧ op.inBounds rSt.2.cap = true ∧ (rSt.2.wireCmd w c).isNone = true
      · rw [ite_eq_left h1]
        refine ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun w' j op' hop' => ?_, fun w' j hj => ?_⟩
        · dsimp only
          by_cases hwj : w' = w ∧ j = c
          · obtain ⟨rfl, rfl⟩ := hwj
            rw [hop'] at h1
            simp at h1
          · simp [hwj, hop']
        · dsimp only at hj ⊢
          by_cases hwj : w' = w ∧ j = c
          · simp [hwj] at hj
          · simp only [hwj, ↓reduceIte] at hj
            exact hI.inputVal_of_cmd_none w' j hj
      · rw [ite_eq_right h1]
        exact ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ _ h => h, hI.inputVal_of_cmd_none⟩
    | openTo _ _ | queryWire _ | queryOpen _ =>
      dsimp only [AuthGMWState.onInput]
      split_ifs <;>
        exact ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ _ h => h, hI.inputVal_of_cmd_none⟩
  obtain ⟨hw, ho, hab, hin_m, hcmd_m, hnone'⟩ := hbase
  refine ⟨hrep, hI.inBoundsR.onInput c x, hI.submitted_eq, ?_, ?_, ?_,
    hsync_rt.symm ▸ hsync', ?_, ?_, ?_, ?_, ?_, hI.delivered_allSub,
    hab.trans hI.aborted_eq, hnone'⟩
  · intro h hh hf
    have hne : h ≠ c := fun heq => hh (heq ▸ hc)
    obtain ⟨h1, h2, h3⟩ := hI.honest_unsub h hh hf
    exact ⟨fun w => (hcmd_ne w h hne).trans (h1 w),
      fun w => (hin_ne w h hne).trans (h2 w),
      fun w r => (hov_ne w r h hne).trans (h3 w r)⟩
  · intro h hh ht
    have hne : h ≠ c := fun heq => hh (heq ▸ hc)
    obtain ⟨h1, h2, h3⟩ := hI.honest_sub h hh ht
    exact ⟨fun w => (hcmd_ne w h hne).trans (h1 w),
      fun w r => (hov_ne w r h hne).trans (h2 w r),
      fun xh hxh k => (hin_ne _ h hne).trans (h3 xh hxh k)⟩
  · intro c' hc' xc hxc k
    exact hin_m _ _ _ (hI.corrupt_inputs c' hc' xc hxc k)
  · refine ⟨fun w hwd => ?_⟩
    rw [hw] at hwd
    obtain ⟨op, hop, hdeps, hin⟩ := hI.wire_deps.spec w hwd
    refine ⟨op, hop, fun u hu => hw ▸ hdeps u hu, fun owner heq => ?_⟩
    obtain ⟨h1, h2⟩ := hin owner heq
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    exact ⟨by simp [hin_m _ _ _ hb], hcmd_m _ _ _ h2⟩
  · intro x' hx' w b hwb
    rw [hw] at hwb
    exact hI.wires_val x' (fun i k b' hb' => hx' i k b' (hin_m _ _ _ hb')) w b hwb
  · intro w r hop
    rw [ho] at hop
    obtain ⟨h1, h2⟩ := hI.opened_spec w r hop
    exact ⟨h1, hw ▸ h2⟩
  · intro h hh
    simpa [ho] using hI.delivered_honest h hh
  · intro c' hc' ⟨w, hwc⟩
    rw [ho] at hwc
    exact hI.delivered_corrupt c' hc' ⟨w, hwc⟩

private theorem gmwStep_corrupt_queryOpen {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (κ : ℕ) {c : Fin n} (hc : c ∈ Cset) (w : ℕ) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimCorruptOpenReply C aS₁ c w)) iSt.2 =
      pure ((rSt.2.onInput c (.queryOpen w)).1, iSt.2) ∧
    GMWInv C Cset rSt (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    (gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hinv' : GMWInv C Cset rSt
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, iSt.2) :=
    { hI with sync := hsync_rt ▸ hI.sync }
  refine ⟨?_, hinv'⟩
  dsimp only [gmwSimCorruptOpenReply, AuthGMWState.onInput]
  rw [← hI.sync.cap_eq, ← hI.sync.opened_eq, ← hI.sync.aborted_eq]
  split_ifs with h1 h2 h3
  · subst h2
    obtain ⟨_, hdef⟩ := hI.opened_spec _ c h1.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      have hd := hI.delivered_allSub c (hI.delivered_corrupt c hc ⟨_, h1.2⟩)
      simpa [SFEState.allSubmitted] using hd
    have hval := hI.eval_wire_of_allSub hall hb
    rw [gmwExpectedVal_zeroBarrier] at hval
    subst hval
    simp only [liftNet, Machine.liftRightProgram_pure, hb, Option.map_some]
    rfl
  · simp only [liftNet, queryNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_fsfe_handle_inl_run _ _ hc,
      pure_bind]
    simp only [SFEState.input]
    let f := MPC.circuitFunctionality n wIn wOut C
    have hdel : iSt.2.delivered c = true := hI.delivered_corrupt c hc ⟨w, h1.2⟩
    have hall : ∀ i : Fin n, (iSt.2.inputs i).isSome = true := by
      simpa [SFEState.allSubmitted] using hI.delivered_allSub c hdel
    have hpo : iSt.2.partyOutput f c =
        some (.output (f (fun i => (iSt.2.inputs i).get (hall i)) c)) := by
      simp [SFEState.partyOutput, hdel, SFEState.eval?, hall]
    rw [show iSt.2.partyOutput (MPC.circuitFunctionality n wIn wOut C) c =
      some (.output (f (fun i => (iSt.2.inputs i).get (hall i)) c)) from hpo]
    obtain ⟨hmem, hdef⟩ := hI.opened_spec w c h1.2
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    have hval := hI.eval_wire_of_allSub hall hb
    simp only [gmwPartyOpenWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hmem
    rcases hmem with rfl | ⟨j, rfl⟩
    · exact absurd rfl h2
    · rw [gmwExpectedVal_outWire] at hval
      have hj : (finProdFinEquiv.symm (⟨gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C,
          by simp only [gmwCapVal] at h3; omega⟩ : Fin (n * wOut))).2 = j := by
        have heq : (⟨gmwOutWire n wIn wOut C c j - gmwOutBase n wIn C,
            by simp only [gmwCapVal] at h3; omega⟩ : Fin (n * wOut)) = finProdFinEquiv (c, j) :=
          Fin.ext (by simp only [gmwOutWire]; omega)
        simp [heq]
      simp only [Machine.liftRightProgram_pure, hb, Option.map_some, hval, hj, f]
      rfl
  · exfalso
    obtain ⟨hmem, _⟩ := hI.opened_spec w c h1.2
    simp only [gmwPartyOpenWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hmem
    rcases hmem with rfl | ⟨j, rfl⟩
    · exact h2 rfl
    · exact h3 ⟨by simp [gmwOutWire], by simp only [gmwOutWire, gmwCapVal]; omega⟩
  · exact Machine.runFrom_pure _ _ _
  · exact Machine.runFrom_pure _ _ _

private theorem gmwStep_backdoor_deliverWire {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset)
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (w : ℕ) (op : AuthGMWWireOp n) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverWire w op)).2)
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
        (aS₁.onBackdoor (.deliverWire w op)).2, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  set aS₂ := (aS₁.onBackdoor (.deliverWire w op)).2
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverWire w op)
  obtain ⟨hf_cmd, hf_in, hf_ov⟩ := AuthGMWState.onBackdoor_fields (.deliverWire w op) aS₁
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onBackdoor (.deliverWire w op))
    (fun _ _ => rfl) (fun _ _ _ => congrFun (congrFun hf_cmd _) _)
    (fun _ _ _ => congrFun (congrFun hf_in _) _)
    (fun _ _ _ _ => congrFun (congrFun (congrFun hf_ov _) _) _)
  dsimp only [AuthGMWState.onBackdoor]
  by_cases hcond : w < rSt.2.cap ∧ op.inBounds rSt.2.cap = true ∧ (!rSt.2.aborted) = true ∧
      (rSt.2.wires w).isNone = true ∧ ∀ i : Fin n, rSt.2.wireCmd w i = some op
  · rw [ite_eq_left hcond]
    cases hev : rSt.2.evalWireOp w op with
    | none =>
      have hsync_n : AuthSyncEq Cset rSt.2
          (gmwSimSyncHonest C Cset iSt.2.status.submitted
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂).toAuthState) := by
        rw [hsync_rt]
        dsimp only [AuthGMWState.onBackdoor] at hsync'
        rw [ite_eq_left hcond, hev] at hsync'
        exact hsync'
      exact { hI with sync := hsync_n }
    | some v =>
      have hsub₀ : rSt.1 h₀ = true := by
        cases hst : rSt.1 h₀ with
        | true => rfl
        | false =>
          have hnone := (hI.honest_unsub h₀ hh₀ hst).1 w
          have hall := hcond.2.2.2.2 h₀
          rw [hnone] at hall; cases hall
      have hspec : (w, op) ∈ gmwWireSpec n wIn wOut C := by
        have hcmd₀ := (hI.honest_sub h₀ hh₀ hsub₀).1 w
        rw [hcond.2.2.2.2 h₀] at hcmd₀
        exact gmwSpecOp_eq_some_iff.mp hcmd₀.symm
      let aR₂ : AuthGMWState n :=
        { rSt.2 with wires := fun w' => if w' = w then (some v) else rSt.2.wires w' }
      have hsync_fin : AuthSyncEq Cset aR₂
          (gmwSimSyncHonest C Cset iSt.2.status.submitted
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂).toAuthState) := by
        rw [hsync_rt]
        dsimp only [AuthGMWState.onBackdoor] at hsync'
        rw [ite_eq_left hcond, hev] at hsync'
        exact hsync'
      have hinB' : aR₂.InBounds (gmwCapVal n wIn wOut C) := by
        have h := hI.inBoundsR.onBackdoor (.deliverWire w op)
        dsimp only [AuthGMWState.onBackdoor] at h
        rw [ite_eq_left hcond, hev] at h
        exact h
      refine ⟨hinB', hI.submitted_eq, hI.honest_unsub, hI.honest_sub, hI.corrupt_inputs,
        hsync_fin, ?_, ?_, ?_, hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub,
        hI.aborted_eq, hI.inputVal_of_cmd_none⟩
      · refine ⟨fun w' hw' => ?_⟩
        by_cases hww : w' = w
        · subst hww
          refine ⟨op, hspec, fun u hu => ?_, fun owner heq => ?_⟩
          · have hud : (rSt.2.wires u).isSome = true := by
              cases op with
              | input _ => cases hu
              | gate g =>
                cases g with
                | const _ => cases hu
                | not u₁ =>
                  simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
                  subst hu; simp only [AuthGMWState.evalWireOp] at hev
                  obtain ⟨b, hb, _⟩ := Option.map_eq_some_iff.mp hev; simp [hb]
                | xor u₁ u₂ =>
                  simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
                  simp only [AuthGMWState.evalWireOp] at hev
                  cases h1 : rSt.2.wires u₁ <;> cases h2 : rSt.2.wires u₂ <;> simp [h1, h2] at hev
                  rcases hu with rfl | rfl <;> simp [h1, h2]
                | and u₁ u₂ =>
                  simp only [AuthGMWWireOp.deps, List.mem_cons, List.not_mem_nil, or_false] at hu
                  simp only [AuthGMWState.evalWireOp] at hev
                  cases h1 : rSt.2.wires u₁ <;> cases h2 : rSt.2.wires u₂ <;> simp [h1, h2] at hev
                  rcases hu with rfl | rfl <;> simp [h1, h2]
            by_cases huw : u = w' <;> simp [huw, hud]
          · subst heq
            simp only [AuthGMWState.evalWireOp] at hev
            exact ⟨by simp [hev], hcond.2.2.2.2 owner⟩
        · simp only [hww, ↓reduceIte] at hw'
          obtain ⟨op', hop', hdeps, hin⟩ := hI.wire_deps.spec w' hw'
          exact ⟨op', hop', fun u hu => by by_cases huw : u = w <;> simp [huw, hdeps u hu], hin⟩
      · intro x hx w' b hwb
        by_cases hww : w' = w
        · subst hww; simp only [↓reduceIte, Option.some.injEq] at hwb; subst hwb
          exact evalWireOp_eq_gmwExpectedVal (a := rSt.2) hx (hI.wires_val x hx) hspec hev
        · simp only [hww, ↓reduceIte] at hwb
          exact hI.wires_val x hx w' b hwb
      · intro w' r hop
        obtain ⟨h1, h2⟩ := hI.opened_spec w' r hop
        exact ⟨h1, by by_cases hww : w' = w <;> simp [hww, h2]⟩
  · rw [ite_eq_right hcond]
    have hsync_f : AuthSyncEq Cset rSt.2
        (gmwSimSyncHonest C Cset iSt.2.status.submitted
          (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂).toAuthState) := by
      rw [hsync_rt]
      dsimp only [AuthGMWState.onBackdoor] at hsync'
      rw [ite_eq_right hcond] at hsync'
      exact hsync'
    exact { hI with sync := hsync_f }

private theorem gmwStep_backdoor_deliverOpen {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {h₀ : Fin n} (hh₀ : h₀ ∉ Cset)
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (κ : ℕ) (w : ℕ) (r : Fin n) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    let aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
    let prog : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
      if aS₂.opened w r && !aS₁.opened w r then do
        gmwSimFlushCorrupt Cset aS₁
        if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) then do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr (.deliver r))
          pure ()
        else pure ()
      else pure ()
    ∃ sfe',
      (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
        (liftNet prog) iSt.2 = pure ((), sfe') ∧
      GMWInv C Cset (rSt.1, (rSt.2.onBackdoor (.deliverOpen w r)).2)
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂, sfe') := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  set aR₂ := (rSt.2.onBackdoor (.deliverOpen w r)).2
  set aS₂ := (aS₁.onBackdoor (.deliverOpen w r)).2
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor (.deliverOpen w r)
  obtain ⟨hf_cmd, hf_in, hf_ov⟩ := AuthGMWState.onBackdoor_fields (.deliverOpen w r) aS₁
  have hsync_rt : ∀ sfe' : SFEState n (BitString wIn),
      (∀ h ∉ Cset, sfe'.inputs h = iSt.2.inputs h) →
      gmwSimSyncHonest C Cset sfe'.status.submitted
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂).toAuthState = aS₂ :=
    fun sfe' hhon => gmwSimSyncHonest_ofAuthState_eq
      (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
      ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onBackdoor (.deliverOpen w r))
      (fun h hh => by simp only [SFEState.status, hhon h hh])
      (fun _ _ _ => congrFun (congrFun hf_cmd _) _)
      (fun _ _ _ => congrFun (congrFun hf_in _) _)
      (fun _ _ _ _ => congrFun (congrFun (congrFun hf_ov _) _) _)
  by_cases hflip : (aS₂.opened w r && !aS₁.opened w r) = true
  · have hcondR : w < rSt.2.cap ∧ (!rSt.2.aborted) = true ∧ (rSt.2.wires w).isSome = true ∧
        ∀ i : Fin n, rSt.2.openVote w r i = true := by
      by_cases hcondS : w < aS₁.cap ∧ (!aS₁.aborted) = true ∧ (aS₁.wires w).isSome = true ∧
          ∀ i : Fin n, aS₁.openVote w r i = true
      · simpa [hI.sync.cap_eq, hI.sync.aborted_eq, hI.sync.wires_isSome, hI.sync.openVote_eq]
          using hcondS
      · have heq : aS₂.opened w r = aS₁.opened w r := by
          dsimp only [aS₂, AuthGMWState.onBackdoor]
          rw [ite_eq_right hcondS]
        rw [heq] at hflip
        cases aS₁.opened w r <;> simp at hflip
    have hsub_hon : ∀ i ∉ Cset, rSt.1 i = true := fun i hi => by
      cases hst : rSt.1 i with
      | true => rfl
      | false =>
        exact absurd ((hI.honest_unsub i hi hst).2.2 w r) (by simp [hcondR.2.2.2 i])
    have hopen_mem : w ∈ gmwPartyOpenWires n wIn wOut C r := by
      have hv := (hI.honest_sub h₀ hh₀ (hsub_hon h₀ hh₀)).2.1 w r
      rw [hcondR.2.2.2 h₀] at hv
      exact of_decide_eq_true hv.symm
    have hallIn := hI.wire_deps.allInputs_of_openWire hopen_mem hcondR.2.2.1
    set sfe₁ : SFEState n (BitString wIn) :=
      { iSt.2 with
        inputs := fun i =>
          if (iSt.2.inputs i).isSome then iSt.2.inputs i
          else if i ∈ Cset ∧ i ∈ List.finRange n then
            some (fun k => (aS₁.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none }
    have hsfe₁_hon : ∀ h ∉ Cset, sfe₁.inputs h = iSt.2.inputs h := fun h hh => by
      dsimp only [sfe₁]
      cases iSt.2.inputs h <;> simp [hh]
    have hsfe₁_all : sfe₁.allSubmitted = true := by
      simp only [SFEState.allSubmitted, decide_eq_true_eq]
      intro i
      by_cases hi : i ∈ Cset
      · cases h : iSt.2.inputs i <;> simp [sfe₁, h, hi]
      · rw [hsfe₁_hon i hi]
        exact (hI.submitted_eq i hi).symm.trans (hsub_hon i hi)
    have hsfe₁_cor : ∀ c ∈ Cset, ∀ xc, sfe₁.inputs c = some xc →
        ∀ k, rSt.2.inputVal (gmwInputWire n wIn c k) c = some (xc k) := by
      intro c hc xc hxc k
      dsimp only [sfe₁] at hxc
      by_cases hs : (iSt.2.inputs c).isSome = true
      · rw [ite_eq_left hs] at hxc
        exact hI.corrupt_inputs c hc xc hxc k
      · rw [ite_eq_right hs, ite_eq_left ⟨hc, List.mem_finRange c⟩] at hxc
        cases hxc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallIn c k).1
        dsimp only
        rw [hb, show aS₁.inputVal (gmwInputWire n wIn c k) c = some b from
          (hI.sync.inputVal_corrupt (gmwInputWire n wIn c k) c hc).symm.trans hb]
        rfl
    have haR₂_eq : aR₂ = { rSt.2 with opened := fun w' r' =>
        if w' = w ∧ r' = r then true else rSt.2.opened w' r' } := by
      dsimp only [aR₂, AuthGMWState.onBackdoor]
      rw [ite_eq_left hcondR]
    have hfl : (corruptRouter Cset
        ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
        (liftNet (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset aS₁ (List.finRange n)))
        iSt.2 = pure ((), sfe₁) :=
      runFrom_gmwSimFlushCorruptAux C κ Cset aS₁ (List.finRange n) iSt.2
    have hinv_of : ∀ sfe' : SFEState n (BitString wIn),
        sfe'.inputs = sfe₁.inputs → sfe'.aborted = iSt.2.aborted →
        (∀ h ∉ Cset, sfe'.delivered h =
          decide (∀ u ∈ gmwPartyOpenWires n wIn wOut C h, aR₂.opened u h = true)) →
        (∀ c ∈ Cset, (∃ u, aR₂.opened u c = true) → sfe'.delivered c = true) →
        GMWInv C Cset (rSt.1, aR₂)
          (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₂, sfe') := by
      intro sfe' hins hab' hdh hdc
      have hhon' : ∀ h ∉ Cset, sfe'.inputs h = iSt.2.inputs h :=
        fun h hh => (congrFun hins h).trans (hsfe₁_hon h hh)
      have hsync_f := hsync_rt sfe' hhon'
      rw [haR₂_eq] at hdh hdc ⊢
      refine ⟨haR₂_eq ▸ hI.inBoundsR.onBackdoor (.deliverOpen w r),
        fun h hh => (hI.submitted_eq h hh).trans (congrArg Option.isSome (hhon' h hh)).symm,
        hI.honest_unsub,
        fun h hh ht => ⟨(hI.honest_sub h hh ht).1, (hI.honest_sub h hh ht).2.1,
          fun xh hxh => (hI.honest_sub h hh ht).2.2 xh (hhon' h hh ▸ hxh)⟩,
        fun c hc xc hxc => hsfe₁_cor c hc xc (hins ▸ hxc),
        hsync_f.symm ▸ haR₂_eq ▸ hsync', ⟨hI.wire_deps.spec⟩, hI.wires_val, ?_,
        hdh, hdc, fun _ _ => (by simpa [SFEState.allSubmitted, hins] using hsfe₁_all),
        hI.aborted_eq.trans hab'.symm, hI.inputVal_of_cmd_none⟩
      intro w' r' hop
      dsimp only at hop ⊢
      split_ifs at hop with hwr
      · obtain ⟨rfl, rfl⟩ := hwr
        exact ⟨hopen_mem, hcondR.2.2.1⟩
      · exact hI.opened_spec w' r' hop
    by_cases hdel : r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (aS₂.opened · r) = true
    · set sfe₂ : SFEState n (BitString wIn) :=
        { sfe₁ with delivered := Function.update sfe₁.delivered r true }
      refine ⟨sfe₂, ?_, hinv_of sfe₂ rfl rfl ?_ ?_⟩
      · rw [ite_eq_left hflip]
        simp only [gmwSimFlushCorrupt, liftNet, Machine.liftRightProgram_bind]
        dsimp only [liftNet] at hfl
        erw [Machine.runFrom_bind, hfl, pure_bind]
        rw [ite_eq_left hdel]
        simp only [queryNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
        erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_fsfe_handle_inr_run,
          pure_bind]
        have hab : (!sfe₁.aborted) = true := by simpa [sfe₁, hI.aborted_eq] using hcondR.2.1
        simp only [SFEState.backdoor, Bool.and_eq_true_iff.mpr ⟨hsfe₁_all, hab⟩, ↓reduceIte,
          Machine.liftRightProgram_pure]
        rfl
      · intro h hh
        by_cases hhr : h = r
        · subst hhr
          have hallS : ∀ u ∈ gmwPartyOpenWires n wIn wOut C h, aS₂.opened u h = true :=
            List.all_eq_true.mp (hdel.resolve_left hh)
          have hallR : ∀ u ∈ gmwPartyOpenWires n wIn wOut C h, aR₂.opened u h = true :=
            fun u hu => (congrFun (congrFun hsync'.opened_eq u) h).trans (hallS u hu)
          simp only [sfe₂, Function.update_self, decide_eq_true hallR]
        · simp only [sfe₂, sfe₁, Function.update_of_ne hhr, haR₂_eq, hhr, and_false, ↓reduceIte]
          exact hI.delivered_honest h hh
      · intro c hc ⟨w', hw'⟩
        by_cases hcr : c = r
        · subst hcr
          simp [sfe₂]
        · rw [haR₂_eq] at hw'
          simp only [hcr, and_false, ↓reduceIte] at hw'
          simpa [sfe₂, sfe₁, Function.update_of_ne hcr] using hI.delivered_corrupt c hc ⟨w', hw'⟩
    · refine ⟨sfe₁, ?_, hinv_of sfe₁ rfl rfl ?_ ?_⟩
      · rw [ite_eq_left hflip]
        simp only [gmwSimFlushCorrupt, liftNet, Machine.liftRightProgram_bind]
        dsimp only [liftNet] at hfl
        erw [Machine.runFrom_bind, hfl, pure_bind]
        rw [ite_eq_right hdel]
        rfl
      · intro h hh
        by_cases hhr : h = r
        · subst hhr
          have hnotall : ¬ ∀ u ∈ gmwPartyOpenWires n wIn wOut C h, aR₂.opened u h = true :=
            fun hall => hdel <| Or.inr <| List.all_eq_true.mpr fun u hu =>
              (congrFun (congrFun hsync'.opened_eq u) h).symm.trans (hall u hu)
          have hnotall0 : ¬ ∀ u ∈ gmwPartyOpenWires n wIn wOut C h, rSt.2.opened u h = true :=
            fun hall => hnotall fun u hu => by
              rw [haR₂_eq]
              dsimp only
              split_ifs <;> [rfl; exact hall u hu]
          simp [sfe₁, hI.delivered_honest h hh, hnotall, hnotall0]
        · simp only [sfe₁, haR₂_eq, hhr, and_false, ↓reduceIte]
          exact hI.delivered_honest h hh
      · intro c hc ⟨w', hw'⟩
        have hcr : c ≠ r := fun heq => hdel (Or.inl (heq ▸ hc))
        rw [haR₂_eq] at hw'
        simp only [hcr, and_false, ↓reduceIte] at hw'
        exact hI.delivered_corrupt c hc ⟨w', hw'⟩
  · have hsame : aR₂ = rSt.2 := by
      dsimp only [aR₂, AuthGMWState.onBackdoor]
      by_cases hcondR : w < rSt.2.cap ∧ (!rSt.2.aborted) = true ∧ (rSt.2.wires w).isSome = true ∧
          ∀ i : Fin n, rSt.2.openVote w r i = true
      · rw [ite_eq_left hcondR]
        have hcS : w < aS₁.cap ∧ (!aS₁.aborted) = true ∧ (aS₁.wires w).isSome = true ∧
            ∀ i : Fin n, aS₁.openVote w r i = true := by
          simpa [hI.sync.cap_eq, hI.sync.aborted_eq, hI.sync.wires_isSome,
            hI.sync.openVote_eq] using hcondR
        have h2 : aS₂.opened w r = true := by
          dsimp only [aS₂, AuthGMWState.onBackdoor]
          simp [hcS]
        have h1 : aS₁.opened w r = true := by
          cases h : aS₁.opened w r <;> simp [h, h2] at hflip ⊢
        have hopR : rSt.2.opened w r = true :=
          (congrFun (congrFun hI.sync.opened_eq w) r).trans h1
        cases hr2 : rSt.2
        simp only [AuthGMWState.mk.injEq, true_and, and_true]
        funext w' r'
        by_cases hwr : w' = w ∧ r' = r
        · obtain ⟨rfl, rfl⟩ := hwr
          simpa [hr2] using hopR.symm
        · simp [hwr]
      · rw [ite_eq_right hcondR]
    refine ⟨iSt.2, ?_, ?_⟩
    · rw [ite_eq_right hflip]
      rfl
    · rw [hsame]
      exact { hI with sync := hsync_rt iSt.2 (fun _ _ => rfl) ▸ hsame ▸ hsync' }

private theorem gmwStep_backdoor_abort {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    GMWInv C Cset (rSt.1, { rSt.2 with aborted := true })
      (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) { aS₁ with aborted := true },
        { iSt.2 with aborted := true }) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  obtain ⟨_, hsync'⟩ := hI.sync.onBackdoor .abort
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted)
    (sub' := { iSt.2 with aborted := true }.status.submitted)
    (a := iSt.1.toAuthState) (a' := { aS₁ with aborted := true })
    ((gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds).onBackdoor .abort)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨hI.inBoundsR.onBackdoor .abort, hI.submitted_eq, hI.honest_unsub, hI.honest_sub,
    hI.corrupt_inputs, by rw [hsync_rt]; exact hsync', ⟨hI.wire_deps.spec⟩, hI.wires_val,
    hI.opened_spec, hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub, rfl,
    hI.inputVal_of_cmd_none⟩

private theorem gmwStep_backdoor_query {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) (bq : AuthGMWBackQ n)
    (hbq : (∃ w op, bq = .queryWire w op) ∨ (∃ w r, bq = .queryOpen w r)) :
    let aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
    (rSt.2.onBackdoor bq).1 = (aS₁.onBackdoor bq).1 ∧
    (rSt.2.onBackdoor bq).2 = rSt.2 ∧
    (aS₁.onBackdoor bq).2 = aS₁ ∧
    GMWInv C Cset rSt (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, iSt.2) := by
  set aS₁ := gmwSimSyncHonest C Cset iSt.2.status.submitted iSt.1.toAuthState
  obtain ⟨hrep, _⟩ := hI.sync.onBackdoor bq
  have hsync_rt := gmwSimSyncHonest_ofAuthState_eq
    (C := C) (Cset := Cset) (sub := iSt.2.status.submitted) (a := iSt.1.toAuthState)
    (gmwSimSyncHonest_inBounds iSt.1.toAuthState_inBounds)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hst : ∀ a : AuthGMWState n, (a.onBackdoor bq).2 = a := fun a => by
    rcases hbq with ⟨w, op, rfl⟩ | ⟨w, r, rfl⟩ <;> dsimp only [AuthGMWState.onBackdoor] <;>
      split_ifs <;> rfl
  exact ⟨hrep, hst rSt.2, hst aS₁, { hI with sync := by rw [hsync_rt]; exact hI.sync }⟩

/-! ### Exact simulation theorem and call-bounded UC realization -/

private theorem gmwRealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwRealMachine n wIn wOut C κ Cset).init =
      pure ((fun _ : Fin n => false), { cap := gmwCapVal n wIn wOut C }) := by
  dsimp only [gmwRealMachine, maliciousGMWAuthProtocol, compose, corruptRouter, Machine.comp,
    hybridWrap, hybridWrapWith, maliciousGMWAuthHybrid, fAuthGMW, IdealFunctionality.toProtocol,
    gmwCap]
  simp only [pure_bind]

private theorem gmwIdealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwIdealMachine n wIn wOut C κ Cset).init =
      pure (({} : BoundedAuthState n (gmwCapVal n wIn wOut C)), {}) := by
  dsimp only [gmwIdealMachine, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
    corruptRouter, maliciousGMWAuthSim, fsfe, IdealFunctionality.toProtocol]
  simp only [pure_bind]

private theorem bind_eq_of_pure {M : Type → Type} [Monad M] [LawfulMonad M] {ρ S₁ S₂ β : Type}
    (Rel : S₁ → S₂ → Prop) {a₁ : M (ρ × S₁)} {a₂ : M (ρ × S₂)} {p₁ : ρ × S₁} {p₂ : ρ × S₂}
    {k₁ : ρ × S₁ → M β} {k₂ : ρ × S₂ → M β} (h₁ : a₁ = pure p₁) (h₂ : a₂ = pure p₂)
    (ho : p₁.1 = p₂.1) (hr : Rel p₁.2 p₂.2)
    (hk : ∀ r s₁ s₂, Rel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) : a₁ >>= k₁ = a₂ >>= k₂ := by
  obtain ⟨r₁, s₁⟩ := p₁
  obtain ⟨r₂, s₂⟩ := p₂
  rw [h₁, h₂, pure_bind, pure_bind, show r₁ = r₂ from ho]
  exact hk r₂ s₁ s₂ hr

private theorem gmwRealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (st, a) =
      pure (none, (st, a)) := by
  dsimp only [gmwRealMachine]
  rw [corruptRouter_handle_inl_of_mem _ _ hi]
  rfl

private theorem gmwIdealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure (none, (b, sfe)) := by
  erw [execMachine_handle_inl_of_mem _ _ _ _ hi]
  rfl

private theorem gmwIdealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure ((SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).1,
        (b, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).2)) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi]
  change (fun p : Option (SFEOutput (BitString wOut)) × SFEState n (BitString wIn) =>
    (p.1, (b, p.2))) <$>
      (pure (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe) :
        ProbOracleComp OracleSpec.empty _) = _
  rw [map_pure]

private theorem gmwIdealMachine_handle_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr q)).run (b, sfe) =
      (fun (((r, sA), sP) :
          (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)) ×
            SFEState n (BitString wIn)) =>
        (r, (sA, sP))) <$>
        (corruptRouter Cset
          ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftNet (((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b)) sfe := rfl

private theorem gmwRealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (st, a) =
      (fun p : (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n =>
        (p.1.1, (p.1.2, p.2))) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine]
  rw [corruptRouter_handle_inl_of_notMem _ _ hi]
  rfl

private theorem gmwRealMachine_handle_inr_inl_mem_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
      (fun p : (Option (SFEOutput (BitString wOut)) × (Fin n → Bool)) × AuthGMWState n =>
        (.inl p.1.1, (p.1.2, p.2))) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (((maliciousGMWAuthHybrid n wIn wOut C κ Cset).handle (.inl (i, x))).run st))
          a := by
  dsimp only [gmwRealMachine]
  erw [corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run]
  erw [Functor.map_map]
  rfl

private theorem gmwRealMachine_handle_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : SFEInput (BitString wIn)) (st : Fin n → Bool) (a : AuthGMWState n) :
    ∃ st', (∀ h ∉ Cset, st' h = st h) ∧
      ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inl (i, x)))).run (st, a) =
        pure (.inl none, (st', a)) := by
  by_cases hi : i ∈ Cset
  · cases x with
    | input v =>
      by_cases hst : st i
      · refine ⟨st, fun _ _ => rfl, ?_⟩
        rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi (.input v) st a]
        dsimp only [maliciousGMWAuthHybrid, StateT.run]
        simp only [hst, ↓reduceIte, liftParty_pure]
        erw [Machine.runFrom_pure, map_pure]
        rfl
      · refine ⟨Function.update st i true,
          fun h hh => Function.update_of_ne (fun (heq : h = i) => hh (heq ▸ hi)) _ _, ?_⟩
        rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi (.input v) st a]
        dsimp only [maliciousGMWAuthHybrid, StateT.run]
        simp only [hst, Bool.false_eq_true, ↓reduceIte]
        have hrun :
            (corruptRouter Cset
              ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
              (liftParty (do
                sendAuthCmds i (gmwPartyCmds n wIn wOut C i v)
                return ((none : Option (SFEOutput (BitString wOut))),
                  Function.update st i true))) a =
              pure (((none : Option (SFEOutput (BitString wOut))),
                Function.update st i true), a) := by
          rw [liftParty_bind]
          erw [Machine.runFrom_bind, runFrom_sendAuthCmds_mem κ Cset hi, pure_bind]
          rw [liftParty_pure]
          exact Machine.runFrom_pure _ _ _
        rw [hrun, map_pure]; rfl
    | query =>
      refine ⟨st, fun _ _ => rfl, ?_⟩
      rw [gmwRealMachine_handle_inr_inl_mem_eq C κ Cset hi .query st a]
      dsimp only [maliciousGMWAuthHybrid, StateT.run]
      have hrun :
          (corruptRouter Cset
            ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
            (liftParty (do
              let res ← pollOpenList i (gmwPartyOpenWires n wIn wOut C i)
              return ((match res with
                | some (.output (_ :: bs)) =>
                  some (.output fun j : Fin wOut => bs.getD j.val false)
                | some .aborted => some .aborted
                | _ => none : Option (SFEOutput (BitString wOut))), st))) a =
            pure (((none : Option (SFEOutput (BitString wOut))), st), a) := by
        rw [liftParty_bind]
        erw [Machine.runFrom_bind, runFrom_pollOpenList_mem κ Cset hi, pure_bind]
        simp only [gmwPartyOpenWires, List.cons_ne_nil, ↓reduceIte, liftParty_pure]
        exact Machine.runFrom_pure _ _ _
      erw [hrun, map_pure]; rfl
  · refine ⟨st, fun _ _ => rfl, ?_⟩
    dsimp only [gmwRealMachine]
    rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    rfl

private theorem gmwRealMachine_handle_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inl ())))).run (st, a) =
      pure (.inr (.inl ()), (st, a)) := by
  dsimp only [gmwRealMachine]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    maliciousGMWAuthHybrid, StateT.run]
  change (fun p : (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) ×
        ((Fin n → Bool) × AuthGMWState n) => (Sum.inr p.1, p.2)) <$>
      ((fun p : ((Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) × (Fin n → Bool)) ×
          AuthGMWState n => (p.1.1, (p.1.2, p.2))) <$>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftParty (pure (Sum.inl (), st))) a) = _
  rw [liftParty_pure]
  erw [Machine.runFrom_pure, map_pure]

private theorem gmwRealMachine_handle_inr_inr_inr_inl {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inl (i, x)))))).run (st, a) =
      if i ∈ Cset then pure (.inr (.inr (.inl (a.onInput i x).1)), (st, (a.onInput i x).2))
      else pure (.inr (.inr (.inl none)), (st, a)) := by
  dsimp only [gmwRealMachine]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run, StateT.lift]
  simp only [Functor.map_map, bind_pure_comp]
  erw [Machine.runFrom_map, Machine.runFrom_query]
  by_cases hi : i ∈ Cset
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inr_inl_of_mem _ _ hi, StateT.run_map, Functor.map_map]
    change (fun _ => _) <$> (pure (a.onInput i x) : ProbOracleComp OracleSpec.empty _) = _
    rw [map_pure]; rfl
  · simp only [hi, ↓reduceIte]
    erw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
    change (fun _ : RoutedNetR AuthGMWOutput (AuthGMWBackR n) × AuthGMWState n => _) <$>
      (pure (Sum.inl none, a) : ProbOracleComp OracleSpec.empty
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n) × AuthGMWState n)) = _
    rw [map_pure]; rfl

private theorem gmwRealMachine_handle_inr_inr_inr_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (bq : AuthGMWBackQ n) (st : Fin n → Bool) (a : AuthGMWState n) :
    ((gmwRealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr bq))))).run (st, a) =
      pure (.inr (.inr (.inr (a.onBackdoor bq).1)), (st, (a.onBackdoor bq).2)) := by
  dsimp only [gmwRealMachine]
  erw [corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [maliciousGMWAuthProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
    StateT.run, StateT.lift]
  simp only [Functor.map_map, bind_pure_comp]
  erw [Machine.runFrom_map, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  change (fun _ => _) <$> (pure (a.onBackdoor bq) : ProbOracleComp OracleSpec.empty _) = _
  rw [map_pure]; rfl

private theorem exec_maliciousGMWAuth_eq_univ {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Finset.univ Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Finset.univ Z κ z := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  erw [gmwRealMachine_init C κ Finset.univ, gmwIdealMachine_init C κ Finset.univ,
    ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine Machine.runFrom_intertwine (gmwRealMachine n wIn wOut C κ Finset.univ)
    (gmwIdealMachine n wIn wOut C κ Finset.univ) (fun _ => True)
    (fun rSt iSt => rSt.2 = iSt.1.toAuthState) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (fun _ => false, { cap := gmwCapVal n wIn wOut C }) ({}, {})
    (by simp [BoundedAuthState.toAuthState]; rfl)
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
  intro q rSt iSt k l _ hEq hcont
  obtain ⟨st, a⟩ : (Fin n → Bool) × AuthGMWState n := rSt
  obtain ⟨b, sfe⟩ : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn) := iSt
  have hEq' : a = b.toAuthState := hEq
  rcases q with ⟨i, x⟩ | nq
  · have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    exact bind_eq_of_pure (fun r s => r.2 = s.1.toAuthState)
      (gmwRealMachine_handle_inl_mem C κ Finset.univ hmem x st a)
      (gmwIdealMachine_handle_inl_mem C κ Finset.univ hmem x b sfe) rfl hEq' hcont
  · rcases nq with ⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · obtain ⟨st', _, hR⟩ := gmwRealMachine_handle_inr_inl C κ Finset.univ i x st a
      have hI :
          ((gmwIdealMachine n wIn wOut C κ Finset.univ).handle (.inr (.inl (i, x)))).run (b, sfe) =
            pure (.inl none, (b, sfe)) := by
        erw [gmwIdealMachine_handle_inr]
        dsimp only [maliciousGMWAuthSim, StateT.run, liftNet]
        rw [ite_eq_left rfl, Machine.liftRightProgram_pure]
        erw [Machine.runFrom_pure, map_pure]
        rfl
      exact bind_eq_of_pure (fun r s => r.2 = s.1.toAuthState) hR hI rfl hEq' hcont
    · have hR := gmwRealMachine_handle_inr_inr_inl C κ Finset.univ st a
      have hI :
          ((gmwIdealMachine n wIn wOut C κ Finset.univ).handle
              (.inr (.inr (.inl ())))).run (b, sfe) =
            pure (.inr (.inl ()), (b, sfe)) := by
        erw [gmwIdealMachine_handle_inr]
        dsimp only [maliciousGMWAuthSim, StateT.run, liftNet]
        rw [ite_eq_left rfl, Machine.liftRightProgram_pure]
        erw [Machine.runFrom_pure, map_pure]
        rfl
      exact bind_eq_of_pure (fun r s => r.2 = s.1.toAuthState) hR hI rfl hEq' hcont
    · have hR : ((gmwRealMachine n wIn wOut C κ Finset.univ).handle
            (.inr (.inr (.inr (.inl (i, x)))))).run (st, a) =
          pure (.inr (.inr (.inl (a.onInput i x).1)), (st, (a.onInput i x).2)) := by
        simpa using gmwRealMachine_handle_inr_inr_inr_inl C κ Finset.univ i x st a
      have hI : ((gmwIdealMachine n wIn wOut C κ Finset.univ).handle
            (.inr (.inr (.inr (.inl (i, x)))))).run (b, sfe) =
          pure (.inr (.inr (.inl (b.toAuthState.onInput i x).1)),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
              (b.toAuthState.onInput i x).2, sfe)) := by
        erw [gmwIdealMachine_handle_inr]
        dsimp only [maliciousGMWAuthSim, StateT.run, liftNet]
        rw [ite_eq_left rfl, Machine.liftRightProgram_pure]
        erw [Machine.runFrom_pure, map_pure]
        rfl
      exact bind_eq_of_pure (fun r s => r.2 = s.1.toAuthState) hR hI (by rw [hEq'])
        (by rw [hEq']; exact (BoundedAuthState.toAuthState_ofAuthState
          (b.toAuthState_inBounds.onInput i x)).symm) hcont
    · have hR := gmwRealMachine_handle_inr_inr_inr_inr C κ Finset.univ bq st a
      have hI : ((gmwIdealMachine n wIn wOut C κ Finset.univ).handle
            (.inr (.inr (.inr (.inr bq))))).run (b, sfe) =
          pure (.inr (.inr (.inr (b.toAuthState.onBackdoor bq).1)),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
              (b.toAuthState.onBackdoor bq).2, sfe)) := by
        erw [gmwIdealMachine_handle_inr]
        dsimp only [maliciousGMWAuthSim, StateT.run, liftNet]
        rw [ite_eq_left rfl, Machine.liftRightProgram_pure]
        erw [Machine.runFrom_pure, map_pure]
        rfl
      exact bind_eq_of_pure (fun r s => r.2 = s.1.toAuthState) hR hI (by rw [hEq'])
        (by rw [hEq']; exact (BoundedAuthState.toAuthState_ofAuthState
          (b.toAuthState_inBounds.onBackdoor bq)).symm) hcont

private theorem GMWInv.of_honest_st_eq {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {st st' : Fin n → Bool} {a : AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset (st, a) iSt) (heq : ∀ h ∉ Cset, st' h = st h) :
    GMWInv C Cset (st', a) iSt :=
  ⟨hI.inBoundsR, fun h hh => (heq h hh).trans (hI.submitted_eq h hh),
    fun h hh hf => hI.honest_unsub h hh ((heq h hh).symm.trans hf),
    fun h hh ht => hI.honest_sub h hh ((heq h hh).symm.trans ht),
    hI.corrupt_inputs, hI.sync, hI.wire_deps, hI.wires_val, hI.opened_spec,
    hI.delivered_honest, hI.delivered_corrupt, hI.delivered_allSub, hI.aborted_eq,
    hI.inputVal_of_cmd_none⟩

private theorem gmwStep_nonUniv {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) {Cset : Finset (Fin n)}
    (hne : Cset ≠ Finset.univ)
    (q : (Fin n × SFEInput (BitString wIn)) ⊕ GMWAuthRealQ n wIn)
    {rSt : (Fin n → Bool) × AuthGMWState n}
    {iSt : BoundedAuthState n (gmwCapVal n wIn wOut C) × SFEState n (BitString wIn)}
    (hI : GMWInv C Cset rSt iSt) :
    ∃ rep rSt' iSt',
      ((gmwRealMachine n wIn wOut C κ Cset).handle q).run rSt = pure (rep, rSt') ∧
      ((gmwIdealMachine n wIn wOut C κ Cset).handle q).run iSt = pure (rep, iSt') ∧
      GMWInv C Cset rSt' iSt' := by
  rcases rSt with ⟨st, a⟩
  rcases iSt with ⟨b, sfe⟩
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Fin n, h₀ ∉ Cset := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rcases q with ⟨i, x⟩ | nq
  · by_cases hi : i ∈ Cset
    · exact ⟨none, (st, a), (b, sfe), gmwRealMachine_handle_inl_mem C κ Cset hi x st a,
        gmwIdealMachine_handle_inl_mem C κ Cset hi x b sfe, hI⟩
    · cases x with
      | input v =>
        let rSt' := if st i then (st, a)
          else (Function.update st i true, applyAuthCmds i (gmwPartyCmds n wIn wOut C i v) a)
        let iSt' := (b, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i (.input v) sfe).2)
        refine ⟨none, rSt', iSt', ?_, ?_, gmwStep_honest_input hI hi v⟩
        · erw [gmwRealMachine_handle_inl_notMem C κ Cset hi (.input v) st a]
          dsimp only [maliciousGMWAuthHybrid, StateT.run]
          by_cases hst : st i
          · simp only [rSt', hst, ↓reduceIte, liftParty_pure]
            erw [Machine.runFrom_pure, map_pure]
            rfl
          · simp only [rSt', hst, Bool.false_eq_true, ↓reduceIte, liftParty_bind]
            erw [Machine.runFrom_bind, runFrom_sendAuthCmds κ Cset hi, pure_bind]
            simp only [liftParty_pure]
            erw [Machine.runFrom_pure, map_pure]
            rfl
        · erw [gmwIdealMachine_handle_inl_notMem C κ Cset hi (.input v) b sfe]
          have hfst : (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i (.input v) sfe).1 =
              none := by dsimp only [SFEState.input]; split_ifs <;> rfl
          rw [hfst]; rfl
      | query =>
        let f := MPC.circuitFunctionality n wIn wOut C
        refine ⟨sfe.partyOutput f i, (st, a), (b, sfe), ?_, ?_, hI⟩
        · have hbnd : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i, w < a.cap := fun w hw => by
            rw [hI.inBoundsR.cap_eq]; exact gmwOpenSpec_lt_cap (mem_gmwOpenSpec_iff.mpr hw)
          have hdef : ∀ w ∈ gmwPartyOpenWires n wIn wOut C i,
              a.opened w i = true → (a.wires w).isSome :=
            fun w _ hop => (hI.opened_spec w i hop).2
          erw [gmwRealMachine_handle_inl_notMem C κ Cset hi .query st a]
          dsimp only [maliciousGMWAuthHybrid, StateT.run]
          rw [liftParty_bind]
          erw [Machine.runFrom_bind,
            runFrom_pollOpenList κ Cset hi (gmwPartyOpenWires n wIn wOut C i) a hbnd hdef,
            pure_bind]
          simp only [liftParty_pure]
          erw [Machine.runFrom_pure, map_pure]
          exact congrArg (fun r => pure (r, (st, a))) (gmwStep_honest_query hI hi)
        · exact gmwIdealMachine_handle_inl_notMem C κ Cset hi .query b sfe
  · have hideal_pure : ∀ (nq : GMWAuthRealQ n wIn) (rep : GMWAuthRealR n wOut)
        (b' : BoundedAuthState n (gmwCapVal n wIn wOut C)),
        ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b = pure (rep, b') →
        ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
          pure (rep, (b', sfe)) := fun nq rep b' heq => by
      erw [gmwIdealMachine_handle_inr, heq]
      dsimp only [liftNet]
      erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, map_pure]
      rfl
    have hideal_poll : ∀ (nq : GMWAuthRealQ n wIn)
        (k : SFEStatus n → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
          (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)))
        (rep : GMWAuthRealR n wOut) (b' : BoundedAuthState n (gmwCapVal n wIn wOut C))
        (sfe' : SFEState n (BitString wIn)),
        ((maliciousGMWAuthSim n wIn wOut C κ Cset).handle nq).run b =
          (gmwPollSFEStatus >>= k) →
        (corruptRouter Cset
            ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
            (liftNet (k sfe.status)) sfe = pure ((rep, b'), sfe') →
        ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr nq)).run (b, sfe) =
          pure (rep, (b', sfe')) := fun nq k rep b' sfe' hdef hk => by
      erw [gmwIdealMachine_handle_inr, hdef]
      dsimp only [liftNet]
      erw [Machine.liftRightProgram_bind, Machine.runFrom_bind,
        runFrom_gmwPollSFEStatus C κ Cset sfe, pure_bind, hk, map_pure]
      rfl
    rcases nq with ⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩
    · obtain ⟨st', hst', hR⟩ := gmwRealMachine_handle_inr_inl C κ Cset i x st a
      exact ⟨.inl none, (st', a), (b, sfe), hR,
        hideal_pure _ _ _ (by simp [maliciousGMWAuthSim, StateT.run, hne]),
        hI.of_honest_st_eq hst'⟩
    · exact ⟨.inr (.inl ()), (st, a), (b, sfe), gmwRealMachine_handle_inr_inr_inl C κ Cset st a,
        hideal_pure _ _ _ (by simp [maliciousGMWAuthSim, StateT.run, hne]), hI⟩
    · by_cases hi : i ∈ Cset
      · set aS₁ := gmwSimSyncHonest C Cset sfe.status.submitted b.toAuthState
        by_cases hqo : ∃ w, x = .queryOpen w
        · rcases hqo with ⟨w, rfl⟩
          obtain ⟨hrun, hinv'⟩ := gmwStep_corrupt_queryOpen hI κ hi w
          refine ⟨.inr (.inr (.inl (a.onInput i (.queryOpen w)).1)), (st, a),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, sfe), ?_, ?_, hinv'⟩
          · have hst : (a.onInput i (.queryOpen w)).2 = a := by
              dsimp only [AuthGMWState.onInput]
              split_ifs <;> rfl
            have hR := gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i (.queryOpen w) st a
            rw [ite_eq_left hi, hst] at hR
            exact hR
          · refine hideal_poll _ _ _ _ _
              (by
                simp only [maliciousGMWAuthSim, StateT.run, hne, hi, ↓reduceIte]
                rfl) ?_
            dsimp only [liftNet]
            rw [Machine.liftRightProgram_bind]
            erw [Machine.runFrom_bind, hrun, pure_bind]
            rw [Machine.liftRightProgram_pure]
            exact Machine.runFrom_pure _ _ _
        · have hnotqo : ∀ w, x ≠ .queryOpen w := fun w h => hqo ⟨w, h⟩
          obtain ⟨hrep, hinv'⟩ := gmwStep_corrupt_input hI hi x hnotqo
          refine ⟨.inr (.inr (.inl (a.onInput i x).1)), (st, (a.onInput i x).2),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
              (aS₁.onInput i x).2, sfe), ?_, ?_, hinv'⟩
          · have hR := gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a
            rw [ite_eq_left hi] at hR
            exact hR
          · refine hideal_poll _ _ _ _ _
              (by
                simp only [maliciousGMWAuthSim, StateT.run, hne, hi, ↓reduceIte]
                rfl) ?_
            cases x with
            | queryOpen w => exact absurd rfl (hnotqo w)
            | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
              dsimp only [liftNet]
              rw [Machine.liftRightProgram_pure, show (aS₁.onInput i _).1 = (a.onInput i _).1
                from hrep.symm]
              exact Machine.runFrom_pure _ _ _
      · refine ⟨.inr (.inr (.inl none)), (st, a), (b, sfe), ?_,
          hideal_pure _ _ _ (by simp [maliciousGMWAuthSim, StateT.run, hne, hi]), hI⟩
        have hR := gmwRealMachine_handle_inr_inr_inr_inl C κ Cset i x st a
        rw [ite_eq_right hi] at hR
        exact hR
    · set aS₁ := gmwSimSyncHonest C Cset sfe.status.submitted b.toAuthState
      by_cases hbq : (∃ w' op', bq = .queryWire w' op') ∨ (∃ w' r', bq = .queryOpen w' r')
      · obtain ⟨hrep, hR2, hS2, hinv'⟩ := gmwStep_backdoor_query hI bq hbq
        refine ⟨.inr (.inr (.inr (a.onBackdoor bq).1)), (st, a),
          (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) aS₁, sfe), ?_,
          hideal_poll _ _ _ _ _ (by
            simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
            rfl) ?_, hinv'⟩
        · have hR := gmwRealMachine_handle_inr_inr_inr_inr C κ Cset bq st a
          rw [hR2] at hR
          exact hR
        · rcases hbq with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
          · dsimp only [liftNet]
            rw [Machine.liftRightProgram_pure, ← hrep, hS2]
            exact Machine.runFrom_pure _ _ _
      · cases bq with
        | queryWire w op => exact absurd (Or.inl ⟨w, op, rfl⟩) hbq
        | queryOpen w r => exact absurd (Or.inr ⟨w, r, rfl⟩) hbq
        | deliverWire w op =>
          have hinv' := gmwStep_backdoor_deliverWire hh₀ hI w op
          have hrep : (a.onBackdoor (.deliverWire w op)).1 =
              (aS₁.onBackdoor (.deliverWire w op)).1 := (hI.sync.onBackdoor (.deliverWire w op)).1
          refine ⟨.inr (.inr (.inr (a.onBackdoor (.deliverWire w op)).1)),
            (st, (a.onBackdoor (.deliverWire w op)).2),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
              (aS₁.onBackdoor (.deliverWire w op)).2, sfe),
            gmwRealMachine_handle_inr_inr_inr_inr C κ Cset (.deliverWire w op) st a,
            hideal_poll _ _ _ _ _ (by
              simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
              rfl) ?_, hinv'⟩
          dsimp only [liftNet]
          rw [Machine.liftRightProgram_pure, ← hrep]
          exact Machine.runFrom_pure _ _ _
        | deliverOpen w r =>
          obtain ⟨sfe', hrun, hinv'⟩ := gmwStep_backdoor_deliverOpen hh₀ hI κ w r
          refine ⟨.inr (.inr (.inr .ack)), (st, (a.onBackdoor (.deliverOpen w r)).2),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
              (aS₁.onBackdoor (.deliverOpen w r)).2, sfe'), ?_,
            hideal_poll _ _ _ _ _ (by
              simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
              rfl) ?_, hinv'⟩
          · have hfst : (a.onBackdoor (.deliverOpen w r)).1 = .ack := by
              dsimp only [AuthGMWState.onBackdoor]
              split_ifs <;> rfl
            have hR := gmwRealMachine_handle_inr_inr_inr_inr C κ Cset (.deliverOpen w r) st a
            rw [hfst] at hR
            exact hR
          · have hstep : ∀ (p : ProbOracleComp _ Unit)
                (res : GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)),
                (corruptRouter Cset
                  ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
                  (liftNet p) sfe = pure ((), sfe') →
                (corruptRouter Cset
                  ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
                  (liftNet (p >>= fun _ => pure res)) sfe = pure (res, sfe') := fun p res hp => by
              dsimp only [liftNet] at hp ⊢
              rw [Machine.liftRightProgram_bind]
              erw [Machine.runFrom_bind, hp, pure_bind]
              rw [Machine.liftRightProgram_pure]
              exact Machine.runFrom_pure _ _ _
            exact (congrArg (fun p =>
              (corruptRouter Cset
                ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
                (liftNet p) sfe)
              (by
                dsimp only [aS₁]
                split_ifs <;> simp only [bind_assoc, pure_bind])).trans (hstep _ _ hrun)
        | abort =>
          refine ⟨.inr (.inr (.inr .ack)), (st, { a with aborted := true }),
            (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C) { aS₁ with aborted := true },
              { sfe with aborted := true }),
            gmwRealMachine_handle_inr_inr_inr_inr C κ Cset .abort st a,
            hideal_poll _ _ _ _ _ (by
              simp only [maliciousGMWAuthSim, StateT.run, hne, ↓reduceIte]
              rfl) ?_, gmwStep_backdoor_abort hI⟩
          dsimp only [liftNet, queryNet]
          rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
          erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_fsfe_handle_inr_run,
            pure_bind]
          dsimp only [SFEState.backdoor]
          rw [Machine.liftRightProgram_pure]
          exact Machine.runFrom_pure _ _ _

/-- **Exact zero-error execution equality:** for every static coalition `Cset`, environment `Z`,
security parameter `κ`, and auxiliary input `z`, executing `maliciousGMWAuthProtocol` with the
dummy adversary equals executing `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`maliciousGMWAuthSim`. -/
theorem exec_maliciousGMWAuth_eq {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Cset Z κ z =
      exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Cset Z κ z := by
  by_cases huniv : Cset = Finset.univ
  · subst huniv; exact exec_maliciousGMWAuth_eq_univ C Z κ z
  · rw [exec_dummyAdversary]
    dsimp only [exec, Machine.run, Machine.link]
    congr 1
    erw [gmwRealMachine_init C κ Cset, gmwIdealMachine_init C κ Cset,
      ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
    rw [← bind_pure_comp, ← bind_pure_comp]
    refine Machine.runFrom_intertwine (gmwRealMachine n wIn wOut C κ Cset)
      (gmwIdealMachine n wIn wOut C κ Cset) (fun _ => True) (GMWInv C Cset) (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      (fun _ => false, { cap := gmwCapVal n wIn wOut C }) ({}, {}) (gmwInv_init C Cset)
      (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
    intro q rSt iSt k l _ hI hcont
    obtain ⟨rep, rSt', iSt', hR, hId, hI'⟩ := gmwStep_nonUniv C κ huniv q hI
    exact bind_eq_of_pure (GMWInv C Cset) hR hId rfl hI' hcont

/-- **Exact zero-error UC realization of `fsfe` in the `fAuthGMW`-hybrid model:**
`maliciousGMWAuthProtocol n wIn wOut C` realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)`
against all static corruptions `Cset : Finset (Fin n)` with explicit straight-line simulator
`maliciousGMWAuthSim` (call budget `n + 2`) and zero distinguishing advantage. Holds in this
library's static-corruption, call-bounded, pull-only UC execution model; uniform strict-PPT
certificates are in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/Certificates.lean`. -/
theorem realizes_maliciousGMW_in_authGMW (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Realizes (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)) := by
  rw [Realizes, emulates_iff_emulatesDummy]
  refine ⟨maliciousGMWAuthSim n wIn wOut C, Polynomial.C (n + 2),
    maliciousGMWAuthSim_polyBounded n wIn wOut C, fun _ =>
      ⟨fun _ => 0, negligible_zero, fun Cset Z _ κ z => ?_⟩⟩
  rw [advantage, exec_maliciousGMWAuth_eq, Game.advantage_self]

/-! ### Honest-run completeness -/

/-- Submit `SFEInput.input (x i)` on every party port `i ∈ L`. -/
@[expose] def sendPartyInputs {n wIn wOut : ℕ} {AdvQ AdvR : Type} (x : Fin n → BitString wIn) :
    List (Fin n) →
      ProbOracleComp (execSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
        Unit
  | [] => pure ()
  | i :: is => do
    let _ ← queryParty (Out := SFEOutput (BitString wOut)) (AdvQ := AdvQ) (AdvR := AdvR)
      i (.input (x i))
    sendPartyInputs x is

/-- Send a list of adversary network queries, discarding replies. -/
@[expose] def sendAdvQueries {n wIn wOut : ℕ} {AdvQ AdvR : Type} :
    List AdvQ →
      ProbOracleComp (execSpec n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
        Unit
  | [] => pure ()
  | q :: qs => do
    let _ ← queryAdv (n := n) (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
      (AdvR := AdvR) q
    sendAdvQueries qs

/-- Honest-execution completeness environment (`C = ∅`): every party submits `x i`, the backdoor
delivers every wire in `gmwWireSpec` in topological order and opens every wire in
`gmwPartyOpenWires target` to `target`, and `target` polls `MPC.circuitFunctionality ... x
target`. -/
@[expose] def maliciousGMWAuthHonestEnv (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) :
    Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) := fun _ _ => do
  sendPartyInputs x (List.finRange n)
  sendAdvQueries ((gmwWireSpec n wIn wOut C).map fun p =>
    Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverWire p.1 p.2))))
  sendAdvQueries ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
    Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverOpen w target))))
  let out ← queryParty target .query
  return decide (out = some (.output (MPC.circuitFunctionality n wIn wOut C x target)))

private theorem runFrom_sendPartyInputs_real {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (x : Fin n → BitString wIn)
    (L : List (Fin n)) (hnd : L.Nodup) (st : Fin n → Bool) (a : AuthGMWState n)
    (hcap : a.cap = gmwCapVal n wIn wOut C)
    (hfree : ∀ i ∈ L, st i = false ∧ (∀ w, a.wireCmd w i = none) ∧ (∀ w, a.inputVal w i = none) ∧
      (∀ w r, a.openVote w r i = false)) :
    ∃ (st' : Fin n → Bool) (a' : AuthGMWState n),
      (gmwRealMachine n wIn wOut C κ ∅).runFrom
        (sendPartyInputs (wOut := wOut) x L) (st, a) = pure ((), (st', a')) ∧
      a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.opened = a.opened ∧ a'.aborted = a.aborted ∧
      (∀ w j, a'.wireCmd w j = if j ∈ L then gmwSpecOp n wIn wOut C w else a.wireCmd w j) ∧
      (∀ w j, a'.inputVal w j =
        if j ∈ L then
          if h : w < n * wIn then
            if (finProdFinEquiv.symm ⟨w, h⟩).1 = j then some (x j (finProdFinEquiv.symm ⟨w, h⟩).2)
            else none
          else none
        else a.inputVal w j) ∧
      (∀ w r j, a'.openVote w r j =
        if j ∈ L then decide (w ∈ gmwPartyOpenWires n wIn wOut C r) else a.openVote w r j) := by
  induction L generalizing st a with
  | nil => exact ⟨st, a, rfl, rfl, rfl, rfl, rfl, fun _ _ => by simp, fun _ _ => by simp,
      fun _ _ _ => by simp⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnotmem, hnd'⟩ := hnd
    obtain ⟨hst_i, hcmd_i, hin_i, hov_i⟩ := hfree i List.mem_cons_self
    have hcmds := applyAuthCmds_gmwPartyCmds i (x i) hcap hcmd_i hin_i hov_i
    set a₁ := applyAuthCmds i (gmwPartyCmds n wIn wOut C i (x i)) a
    have hstep : ((gmwRealMachine n wIn wOut C κ ∅).handle (.inl (i, .input (x i)))).run (st, a) =
        pure (none, (Function.update st i true, a₁)) := by
      erw [gmwRealMachine_handle_inl_notMem C κ ∅ (Finset.notMem_empty i) (.input (x i)) st a]
      dsimp only [maliciousGMWAuthHybrid, StateT.run]
      simp only [hst_i, Bool.false_eq_true, ↓reduceIte, liftParty_bind]
      erw [Machine.runFrom_bind, runFrom_sendAuthCmds κ ∅ (Finset.notMem_empty i), pure_bind]
      simp only [liftParty_pure]
      erw [Machine.runFrom_pure, map_pure]
    have hfree' : ∀ j ∈ rest, Function.update st i true j = false ∧ (∀ w, a₁.wireCmd w j = none) ∧
        (∀ w, a₁.inputVal w j = none) ∧ (∀ w r, a₁.openVote w r j = false) := by
      intro j hj
      have hne : j ≠ i := fun heq => hnotmem (heq ▸ hj)
      obtain ⟨h1, h2, h3, h4⟩ := hfree j (List.mem_cons_of_mem _ hj)
      exact ⟨by simp [Function.update_of_ne hne, h1],
        fun w => by rw [hcmds.2.2.2.2.1]; simp [hne, h2],
        fun w => by rw [hcmds.2.2.2.2.2.1]; simp [hne, h3],
        fun w r => by rw [hcmds.2.2.2.2.2.2]; simp [hne, h4]⟩
    obtain ⟨st', a', hrun, hc, hw, ho, hab, hcmd', hin', hov'⟩ :=
      ih hnd' (Function.update st i true) a₁ (hcmds.1.trans hcap) hfree'
    refine ⟨st', a', ?_, hc.trans hcmds.1, hw.trans hcmds.2.1, ho.trans hcmds.2.2.1,
      hab.trans hcmds.2.2.2.1, fun w j => ?_, fun w j => ?_, fun w r j => ?_⟩
    · dsimp only [sendPartyInputs]
      erw [Machine.runFrom_bind, Machine.runFrom_query, hstep, pure_bind]
      exact hrun
    · rw [hcmd', hcmds.2.2.2.2.1]
      by_cases hj : j ∈ rest
      · simp [hj]
      · by_cases hji : j = i <;> simp [hj, hji]
    · rw [hin', hcmds.2.2.2.2.2.1]
      by_cases hj : j ∈ rest
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simp [hj]
        · simp [hj, hji]
    · rw [hov', hcmds.2.2.2.2.2.2]
      by_cases hj : j ∈ rest
      · simp [hj]
      · by_cases hji : j = i <;> simp [hj, hji]

private theorem runFrom_sendBackdoor_real {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ)
    (qs : List (AuthGMWBackQ n)) (st : Fin n → Bool) (a : AuthGMWState n) :
    (gmwRealMachine n wIn wOut C κ ∅).runFrom
      (sendAdvQueries (wIn := wIn) (wOut := wOut) (AdvQ := GMWAuthRealQ n wIn)
        (AdvR := GMWAuthRealR n wOut) (qs.map fun q => Sum.inr (Sum.inr (Sum.inr q)))) (st, a) =
      pure ((), (st, qs.foldl (fun s q => (s.onBackdoor q).2) a)) := by
  induction qs generalizing a with
  | nil => rfl
  | cons q rest ih =>
    dsimp only [List.map_cons, sendAdvQueries, List.foldl_cons]
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      gmwRealMachine_handle_inr_inr_inr_inr C κ ∅ q st a, pure_bind]
    exact ih (a.onBackdoor q).2

private theorem foldl_deliverWire_sorted {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {x : Fin n → BitString wIn}
    (L : List (ℕ × AuthGMWWireOp n)) (a : AuthGMWState n)
    (hsub : ∀ p ∈ L, p ∈ gmwWireSpec n wIn wOut C)
    (hsorted : (L.map Prod.fst).Pairwise (· < ·))
    (hcap : a.cap = gmwCapVal n wIn wOut C) (hab : a.aborted = false)
    (hcmd : ∀ p ∈ L, ∀ i : Fin n, a.wireCmd p.1 i = some p.2)
    (hin : ∀ i k, a.inputVal (gmwInputWire n wIn i k) i = some (x i k))
    (hval : ∀ w b, a.wires w = some b → b = gmwExpectedVal n wIn wOut C x w)
    (hdeps : ∀ p ∈ L, ∀ u ∈ p.2.deps, (a.wires u).isSome = true ∨ ∃ op', (u, op') ∈ L ∧ u < p.1) :
    let a' := L.foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a
    a'.cap = a.cap ∧ a'.aborted = false ∧ a'.openVote = a.openVote ∧ a'.opened = a.opened ∧
    (∀ u, (a.wires u).isSome = true → (a'.wires u).isSome = true) ∧
    (∀ p ∈ L, (a'.wires p.1).isSome = true) ∧
    (∀ w b, a'.wires w = some b → b = gmwExpectedVal n wIn wOut C x w) := by
  induction L generalizing a with
  | nil => exact ⟨rfl, hab, rfl, rfl, fun _ h => h, (fun _ h => nomatch h), hval⟩
  | cons hd rest ih =>
    obtain ⟨w₀, op₀⟩ := hd
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hsorted
    obtain ⟨hlt_rest, hsorted'⟩ := hsorted
    have hmem₀ := hsub (w₀, op₀) List.mem_cons_self
    have hbnd₀ := gmwWireSpec_inBounds hmem₀
    have hcmd₀ := hcmd (w₀, op₀) List.mem_cons_self
    have hdeps₀ : ∀ u ∈ op₀.deps, (a.wires u).isSome = true := by
      intro u hu
      rcases hdeps (w₀, op₀) List.mem_cons_self u hu with h | ⟨op', hmem, hlt⟩
      · exact h
      · rcases List.mem_cons.mp hmem with heq | hmem'
        · exact absurd ((Prod.mk.inj heq).1 ▸ hlt) (Nat.lt_irrefl _)
        · exact absurd (hlt_rest u ⟨(u, op'), hmem', rfl⟩) (Nat.not_lt_of_gt hlt)
    have heval_some : (a.evalWireOp w₀ op₀).isSome = true := by
      cases op₀ with
      | input owner =>
        simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hmem₀
        rcases hmem₀ with ((⟨u, heq⟩ | ((heq | ⟨_, heq⟩) | heq)) | ⟨k, hk⟩) | ⟨_, heq⟩
        · obtain ⟨rfl, hop⟩ := Prod.mk.inj heq
          cases hop
          have hpos : gmwInputWire n wIn (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 =
              u.val := by simp only [gmwInputWire, Prod.mk.eta, Equiv.apply_symm_apply]
          simp only [AuthGMWState.evalWireOp, hpos ▸ hin (finProdFinEquiv.symm u).1
            (finProdFinEquiv.symm u).2, Option.isSome_some]
        · cases (Prod.mk.inj heq).2
        · cases (Prod.mk.inj heq).2
        · cases (Prod.mk.inj heq).2
        · cases hl : C.program.lines k with
          | mk op' ws =>
            rw [hl] at hk
            cases op' <;> simp [gmwLinePairs] at hk
        · cases (Prod.mk.inj heq).2
      | gate g =>
        cases g with
        | const b => rfl
        | not u =>
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdeps₀ u (by simp [AuthGMWWireOp.deps]))
          simp [AuthGMWState.evalWireOp, hb]
        | xor u₁ u₂ =>
          obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp (hdeps₀ u₁ (by simp [AuthGMWWireOp.deps]))
          obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp (hdeps₀ u₂ (by simp [AuthGMWWireOp.deps]))
          simp [AuthGMWState.evalWireOp, hb₁, hb₂]
        | and u₁ u₂ =>
          obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp (hdeps₀ u₁ (by simp [AuthGMWWireOp.deps]))
          obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp (hdeps₀ u₂ (by simp [AuthGMWWireOp.deps]))
          simp [AuthGMWState.evalWireOp, hb₁, hb₂]
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp heval_some
    set a₁ := (a.onBackdoor (.deliverWire w₀ op₀)).2
    have ha₁ : a₁.cap = a.cap ∧ a₁.aborted = false ∧ a₁.openVote = a.openVote ∧
        a₁.opened = a.opened ∧ a₁.wireCmd = a.wireCmd ∧ a₁.inputVal = a.inputVal ∧
        (a₁.wires w₀).isSome = true ∧
        (∀ u, (a.wires u).isSome = true → (a₁.wires u).isSome = true) ∧
        (∀ w b, a₁.wires w = some b → b = gmwExpectedVal n wIn wOut C x w) := by
      dsimp only [a₁, AuthGMWState.onBackdoor]
      by_cases hnone : (a.wires w₀).isNone = true
      · have hcond : w₀ < a.cap ∧ op₀.inBounds a.cap = true ∧ (!a.aborted) = true ∧
            (a.wires w₀).isNone = true ∧ ∀ i : Fin n, a.wireCmd w₀ i = some op₀ :=
          ⟨hcap ▸ hbnd₀.1, hcap ▸ hbnd₀.2, by simp [hab], hnone, hcmd₀⟩
        rw [ite_eq_left hcond, hv₀]
        refine ⟨rfl, hab, rfl, rfl, rfl, rfl, by simp, fun u hu => ?_, fun w b hwb => ?_⟩
        · by_cases huw : u = w₀ <;> simp [huw, hu]
        · dsimp only at hwb
          by_cases hww : w = w₀
          · subst hww
            simp only [↓reduceIte, Option.some.injEq] at hwb
            subst hwb
            exact evalWireOp_eq_gmwExpectedVal
              (fun i k b' hb' => Option.some.inj ((hin i k).symm.trans hb')) hval hmem₀ hv₀
          · simp only [hww, ↓reduceIte] at hwb
            exact hval w b hwb
      · have hsome : (a.wires w₀).isSome = true := by
          cases hw : a.wires w₀ <;> simp [hw] at hnone ⊢
        have hnotc : ¬ (w₀ < a.cap ∧ op₀.inBounds a.cap = true ∧ (!a.aborted) = true ∧
            (a.wires w₀).isNone = true ∧ ∀ i : Fin n, a.wireCmd w₀ i = some op₀) :=
          fun hc => hnone hc.2.2.2.1
        rw [ite_eq_right hnotc]
        exact ⟨rfl, hab, rfl, rfl, rfl, rfl, hsome, fun _ h => h, hval⟩
    obtain ⟨ha1c, ha1ab, ha1ov, ha1o, ha1cmd, ha1in, ha1w0, ha1mono, ha1val⟩ := ha₁
    have hstep : ((w₀, op₀) :: rest).foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a =
        rest.foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a₁ := rfl
    rw [hstep]
    have ih' := ih a₁ (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hsorted'
      (ha1c.trans hcap) ha1ab
      (fun p hp i => ha1cmd ▸ hcmd p (List.mem_cons_of_mem _ hp) i)
      (fun i k => ha1in ▸ hin i k) ha1val
      (fun p hp u hu => by
        rcases hdeps p (List.mem_cons_of_mem _ hp) u hu with h | ⟨op', hmem, hlt⟩
        · exact Or.inl (ha1mono u h)
        · rcases List.mem_cons.mp hmem with heq | hmem'
          · exact Or.inl ((Prod.mk.inj heq).1 ▸ ha1w0)
          · exact Or.inr ⟨op', hmem', hlt⟩)
    obtain ⟨hc, hab', hov, ho, hmono, hrest, hval'⟩ := ih'
    refine ⟨hc.trans ha1c, hab', hov.trans ha1ov, ho.trans ha1o,
      fun u hu => hmono u (ha1mono u hu), fun p hp => ?_, hval'⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hmono w₀ ha1w0
    · exact hrest p hp'

private theorem foldl_deliverOpen_list {n : ℕ} (r : Fin n) (ws : List ℕ) (a : AuthGMWState n)
    (hbnd : ∀ w ∈ ws, w < a.cap) (hab : a.aborted = false)
    (hdef : ∀ w ∈ ws, (a.wires w).isSome = true)
    (hov : ∀ w ∈ ws, ∀ i : Fin n, a.openVote w r i = true) :
    let a' := ws.foldl (fun s w => (s.onBackdoor (.deliverOpen w r)).2) a
    a'.cap = a.cap ∧ a'.wires = a.wires ∧ a'.aborted = false ∧
    (∀ w, a.opened w r = true → a'.opened w r = true) ∧
    (∀ w ∈ ws, a'.opened w r = true) := by
  induction ws generalizing a with
  | nil => exact ⟨rfl, rfl, hab, fun _ h => h, (fun _ h => nomatch h)⟩
  | cons w₀ rest ih =>
    have hcond : w₀ < a.cap ∧ !a.aborted ∧ (a.wires w₀).isSome ∧
        ∀ i : Fin n, a.openVote w₀ r i = true :=
      ⟨hbnd w₀ List.mem_cons_self, by simp [hab], hdef w₀ List.mem_cons_self,
        hov w₀ List.mem_cons_self⟩
    set a₁ := (a.onBackdoor (.deliverOpen w₀ r)).2
    have ha₁ : a₁ = { a with
        opened := fun w' r' => if w' = w₀ ∧ r' = r then true else a.opened w' r' } := by
      simp [a₁, AuthGMWState.onBackdoor, hcond]
    have hstep : (w₀ :: rest).foldl (fun s w => (s.onBackdoor (.deliverOpen w r)).2) a =
        rest.foldl (fun s w => (s.onBackdoor (.deliverOpen w r)).2) a₁ := rfl
    rw [hstep]
    have ih' := ih a₁ (fun u hu => by rw [ha₁]; exact hbnd u (List.mem_cons_of_mem _ hu))
      (by rw [ha₁]; exact hab) (fun u hu => by rw [ha₁]; exact hdef u (List.mem_cons_of_mem _ hu))
      (fun u hu i => by rw [ha₁]; exact hov u (List.mem_cons_of_mem _ hu) i)
    obtain ⟨hc, hw, hab', hmono, hrest⟩ := ih'
    refine ⟨hc.trans (by rw [ha₁]), hw.trans (by rw [ha₁]), hab',
      fun u hu => hmono u (by rw [ha₁]; dsimp only; split_ifs <;> [rfl; exact hu]),
      fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hmono u (by rw [ha₁]; simp)
    · exact hrest u hu'

/-- **Honest-run completeness of `maliciousGMWAuthProtocol`:** with `C = ∅`, all parties submitting
`x`, and the backdoor delivering all circuit wires and party `target`'s openings, party `target`
outputs `MPC.circuitFunctionality n wIn wOut C x target` with probability `1`. -/
theorem eval_exec_maliciousGMWAuthHonestEnv (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) ∅
      (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link, maliciousGMWAuthHonestEnv]
  erw [gmwRealMachine_init C κ ∅, ProbOracleComp.sample_pure, pure_bind]
  obtain ⟨st₁, a₁, hrun₁, hcap₁, hw₁, ho₁, hab₁, hcmd₁, hin₁, hov₁⟩ :=
    runFrom_sendPartyInputs_real C κ x (List.finRange n) (List.nodup_finRange n)
      (fun _ => false) { cap := gmwCapVal n wIn wOut C } rfl
      (fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩)
  have hrun₂ := runFrom_sendBackdoor_real C κ
    ((gmwWireSpec n wIn wOut C).map fun p => AuthGMWBackQ.deliverWire p.1 p.2) st₁ a₁
  have hfold_w : ((gmwWireSpec n wIn wOut C).map fun p => AuthGMWBackQ.deliverWire p.1 p.2).foldl
      (fun s q => (s.onBackdoor q).2) a₁ =
      (gmwWireSpec n wIn wOut C).foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a₁ :=
    List.foldl_map (f := fun p : ℕ × AuthGMWWireOp n => AuthGMWBackQ.deliverWire p.1 p.2)
      (g := fun s q => (s.onBackdoor q).2) (init := a₁) (l := gmwWireSpec n wIn wOut C)
  set a₂ := (gmwWireSpec n wIn wOut C).foldl (fun s p => (s.onBackdoor (.deliverWire p.1 p.2)).2) a₁
  obtain ⟨hw2c, hw2ab, hw2ov, hw2o, hw2mono, hw2all, hw2val⟩ :=
    foldl_deliverWire_sorted (C := C) (x := x) (gmwWireSpec n wIn wOut C) a₁
      (fun _ h => h) (gmwWireSpec_sorted n wIn wOut C) hcap₁ hab₁
      (fun p hp i => by simp [hcmd₁, gmwSpecOp_eq_some_iff.mpr hp])
      (fun i k => by
        rw [hin₁]
        simp only [List.mem_finRange, ↓reduceIte, gmwInputWire, (finProdFinEquiv (i, k)).isLt,
          ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply])
      (fun w b hw => nomatch hw₁ ▸ hw)
      (fun p hp u hu => Or.inr (let ⟨op', h'⟩ := gmwWireSpec_deps_mem hp hu
        ⟨op', h', (gmwWireSpec_mem_lt_cap hp).2 u hu⟩))
  have hrun₃ := runFrom_sendBackdoor_real C κ
    ((gmwPartyOpenWires n wIn wOut C target).map fun w => AuthGMWBackQ.deliverOpen w target) st₁ a₂
  have hfold_o : ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
      AuthGMWBackQ.deliverOpen w target).foldl (fun s q => (s.onBackdoor q).2) a₂ =
      (gmwPartyOpenWires n wIn wOut C target).foldl
        (fun s w => (s.onBackdoor (.deliverOpen w target)).2) a₂ :=
    List.foldl_map (f := fun w => AuthGMWBackQ.deliverOpen w target)
      (g := fun s q => (s.onBackdoor q).2) (init := a₂)
      (l := gmwPartyOpenWires n wIn wOut C target)
  set a₃ := (gmwPartyOpenWires n wIn wOut C target).foldl
    (fun s w => (s.onBackdoor (.deliverOpen w target)).2) a₂
  have hop_def : ∀ w ∈ gmwPartyOpenWires n wIn wOut C target, (a₂.wires w).isSome = true := by
    intro w hw
    simp only [gmwPartyOpenWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with rfl | ⟨j, rfl⟩
    · exact hw2all _ (mem_gmwWireSpec_zeroBarrier n wIn wOut C)
    · exact hw2all _ (by
        simp only [gmwWireSpec, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        exact Or.inr ⟨finProdFinEquiv (target, j), rfl⟩)
  obtain ⟨ho3c, ho3w, ho3ab, ho3mono, ho3all⟩ :=
    foldl_deliverOpen_list target (gmwPartyOpenWires n wIn wOut C target) a₂
      (fun w hw => (hw2c.trans hcap₁).symm ▸ gmwOpenSpec_lt_cap (mem_gmwOpenSpec_iff.mpr hw))
      hw2ab hop_def
      (fun w hw i => (congrFun (congrFun (congrFun hw2ov w) target) i).trans
        ((hov₁ w target i).trans (by simp [hw])))
  have hquery : ((gmwRealMachine n wIn wOut C κ ∅).handle (.inl (target, .query))).run (st₁, a₃) =
      pure (some (.output (MPC.circuitFunctionality n wIn wOut C x target)), (st₁, a₃)) := by
    erw [gmwRealMachine_handle_inl_notMem C κ ∅ (Finset.notMem_empty target) .query st₁ a₃]
    dsimp only [maliciousGMWAuthHybrid, StateT.run]
    rw [liftParty_bind]
    erw [Machine.runFrom_bind,
      runFrom_pollOpenList κ ∅ (Finset.notMem_empty target)
        (gmwPartyOpenWires n wIn wOut C target) a₃
        (fun w hw => (ho3c.trans (hw2c.trans hcap₁)).symm ▸
          gmwOpenSpec_lt_cap (mem_gmwOpenSpec_iff.mpr hw))
        (fun w hw _ => ho3w ▸ hop_def w hw),
      pure_bind]
    rw [ite_eq_left ho3all]
    simp only [liftParty_pure, gmwPartyOpenWires, List.map_cons, List.map_map]
    erw [Machine.runFrom_pure, map_pure]
    dsimp only
    congr 4
    funext j
    have hmem : gmwOutWire n wIn wOut C target j ∈ gmwPartyOpenWires n wIn wOut C target := by
      simp [gmwPartyOpenWires]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hop_def _ hmem)
    have hval := hw2val _ b hb
    rw [gmwExpectedVal_outWire] at hval
    rw [show a₃.wires = a₂.wires from ho3w]
    simp [List.getD_eq_getElem?_getD, j.isLt, hb, hval]
  have hgoal : (gmwRealMachine n wIn wOut C κ ∅).runFrom
      (do
        sendPartyInputs x (List.finRange n)
        sendAdvQueries ((gmwWireSpec n wIn wOut C).map fun p =>
          Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverWire p.1 p.2))))
        sendAdvQueries ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
          Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverOpen w target))))
        let out ← queryParty target .query
        return decide (out = some (.output (MPC.circuitFunctionality n wIn wOut C x target))))
      ((fun _ : Fin n => false), { cap := gmwCapVal n wIn wOut C }) =
      pure (true, (st₁, a₃)) := by
    erw [Machine.runFrom_bind, hrun₁, pure_bind, Machine.runFrom_bind,
      show ((gmwWireSpec n wIn wOut C).map fun p =>
          Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverWire p.1 p.2)))) =
        ((gmwWireSpec n wIn wOut C).map fun p => AuthGMWBackQ.deliverWire p.1 p.2).map
          (fun q => Sum.inr (Sum.inr (Sum.inr q))) from
        (List.map_map (g := fun q => Sum.inr (Sum.inr (Sum.inr q)))
          (f := fun p : ℕ × AuthGMWWireOp n => AuthGMWBackQ.deliverWire p.1 p.2)).symm,
      hrun₂, hfold_w, pure_bind, Machine.runFrom_bind,
      show ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
          Sum.inr (Sum.inr (Sum.inr (AuthGMWBackQ.deliverOpen w target)))) =
        ((gmwPartyOpenWires n wIn wOut C target).map fun w =>
          AuthGMWBackQ.deliverOpen w target).map (fun q => Sum.inr (Sum.inr (Sum.inr q))) from
        (List.map_map (g := fun q => Sum.inr (Sum.inr (Sum.inr q)))
          (f := fun w => AuthGMWBackQ.deliverOpen w target)).symm,
      hrun₃, hfold_o, pure_bind, Machine.runFrom_bind, Machine.runFrom_query, hquery, pure_bind,
      Machine.runFrom_pure]
    simp only [decide_true]
    rfl
  erw [hgoal, map_pure]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure]

/-! ### Concrete circuit witnesses (2-party AND and 3-party De Morgan circuit) -/

/-- Concrete 2-party Boolean AND circuit (`(x₀, x₁) ↦ (x₀ && x₁, x₀ && x₁)`). -/
private def gmwExampleAnd2 : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun s => if s = 0 then .input 0 else .input 1⟩
  outputs := fun _ => .gate 0

/-- Concrete 3-party De Morgan circuit (`(x₀, x₁, x₂) ↦ (x₀ || x₁) && !x₂` for all 3 parties). -/
private def gmwExampleCircuit3 : Circuit Boolean.signature (3 * 1) (3 * 1) where
  size := 3
  program :=
    ((Program.empty.gate ⟨Boolean.Op.or, fun s => if s = 0 then .input 0 else .input 1⟩).gate
      ⟨Boolean.Op.not, fun _ => .input 2⟩).gate
      ⟨Boolean.Op.and, fun s => if s = 0 then .gate 0 else .gate 1⟩
  outputs := fun _ => .gate 2

/-- Witness 1: 2-party AND honest delivery produces `x₀ && x₁` with probability `1`. -/
private example (x : Fin 2 → BitString 1) (target : Fin 2) (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol 2 1 1 gmwExampleAnd2) (dummyAdversary 2 _ _) ∅
      (maliciousGMWAuthHonestEnv 2 1 1 gmwExampleAnd2 x target) κ z).eval = PMF.pure true :=
  eval_exec_maliciousGMWAuthHonestEnv 2 1 1 gmwExampleAnd2 x target κ z

/-- Witness 2: 2-party AND with corrupt party `0` aborting causes honest party `1` to observe
`some .aborted` with probability `1` in both real and simulated executions. -/
private example (κ : ℕ) (z : List Bool) :
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) := fun _ _ => do
      let _ ← queryParty (1 : Fin 2) (.input (fun _ => true))
      let _ ← queryAdv (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
      let out ← queryParty (1 : Fin 2) .query
      return decide (out = some .aborted)
    (exec (maliciousGMWAuthProtocol 2 1 1 gmwExampleAnd2) (dummyAdversary 2 _ _) {0} Z κ z).eval =
      PMF.pure true := by
  intro Z
  rw [exec_maliciousGMWAuth_eq gmwExampleAnd2 {0} Z κ z]
  dsimp only [exec, Machine.run, Machine.link, Z]
  erw [gmwIdealMachine_init gmwExampleAnd2 κ {0}, ProbOracleComp.sample_pure, pure_bind]
  let s1 : SFEState 2 (BitString 1) :=
    { inputs := Function.update (fun _ => none) 1 (some fun _ => true) }
  have h1not : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h1 : ((gmwIdealMachine 2 1 1 gmwExampleAnd2 κ {0}).handle
      (.inl (1, .input fun _ => true))).run ({}, {}) = pure (none, ({}, s1)) := by
    erw [gmwIdealMachine_handle_inl_notMem gmwExampleAnd2 κ {0} h1not (.input fun _ => true) {} {}]
    rfl
  have h2 : ((gmwIdealMachine 2 1 1 gmwExampleAnd2 κ {0}).handle
      (.inr (.inr (.inr (.inr .abort))))).run ({}, s1) =
      pure (.inr (.inr (.inr .ack)),
        (BoundedAuthState.ofAuthState (gmwCapVal 2 1 1 gmwExampleAnd2)
          { gmwSimSyncHonest gmwExampleAnd2 {0} s1.status.submitted
              ({} : BoundedAuthState 2 (gmwCapVal 2 1 1 gmwExampleAnd2)).toAuthState with
            aborted := true },
         { s1 with aborted := true })) := by
    have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    erw [gmwIdealMachine_handle_inr]
    dsimp only [maliciousGMWAuthSim, StateT.run, liftNet, queryNet]
    rw [ite_eq_right hne, Machine.liftRightProgram_bind]
    erw [Machine.runFrom_bind, runFrom_gmwPollSFEStatus gmwExampleAnd2 κ {0} s1, pure_bind]
    rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_fsfe_handle_inr_run, pure_bind]
    dsimp only [SFEState.backdoor]
    rw [Machine.liftRightProgram_pure]
    erw [Machine.runFrom_pure, map_pure]
    rfl
  have h3 : ∀ b, ((gmwIdealMachine 2 1 1 gmwExampleAnd2 κ {0}).handle (.inl (1, .query))).run
      (b, { s1 with aborted := true }) =
      pure (some .aborted, (b, { s1 with aborted := true })) := by
    intro b
    erw [gmwIdealMachine_handle_inl_notMem gmwExampleAnd2 κ {0} h1not .query b
      { s1 with aborted := true }]
    rfl
  have hgoal : (gmwIdealMachine 2 1 1 gmwExampleAnd2 κ {0}).runFrom
      (do
        let _ ← queryParty (1 : Fin 2) (.input (fun _ => true))
        let _ ← queryAdv (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
        let out ← queryParty (1 : Fin 2) .query
        return decide (out = some .aborted))
      ({}, {}) =
      pure (true,
        (BoundedAuthState.ofAuthState (gmwCapVal 2 1 1 gmwExampleAnd2)
          { gmwSimSyncHonest gmwExampleAnd2 {0} s1.status.submitted
              ({} : BoundedAuthState 2 (gmwCapVal 2 1 1 gmwExampleAnd2)).toAuthState with
            aborted := true },
         { s1 with aborted := true })) := by
    erw [Machine.runFrom_bind, Machine.runFrom_query, h1, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, h2, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, h3, pure_bind,
      Machine.runFrom_pure]
    simp; rfl
  erw [hgoal, map_pure]
  simp [Machine.closeProgram_pure, ProbComp.eval_pure]

/-- Witness 3: full corruption `C = Finset.univ` on 2-party AND preserves exact execution
equality. -/
private example
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1)) (κ : ℕ) (z : List Bool) :
    exec (maliciousGMWAuthProtocol 2 1 1 gmwExampleAnd2) (dummyAdversary 2 _ _) Finset.univ Z κ z =
      exec (fsfe (MPC.circuitFunctionality 2 1 1 gmwExampleAnd2)).toProtocol
        (maliciousGMWAuthSim 2 1 1 gmwExampleAnd2) Finset.univ Z κ z :=
  exec_maliciousGMWAuth_eq gmwExampleAnd2 Finset.univ Z κ z

/-- Witness 4: 3-party De Morgan circuit `(x₀ || x₁) && !x₂` satisfies UC realization and honest
completeness. -/
private example (x : Fin 3 → BitString 1) (target : Fin 3) (κ : ℕ) (z : List Bool) :
    Realizes (maliciousGMWAuthProtocol 3 1 1 gmwExampleCircuit3)
      (fsfe (MPC.circuitFunctionality 3 1 1 gmwExampleCircuit3)) ∧
    (exec (maliciousGMWAuthProtocol 3 1 1 gmwExampleCircuit3) (dummyAdversary 3 _ _) ∅
      (maliciousGMWAuthHonestEnv 3 1 1 gmwExampleCircuit3 x target) κ z).eval = PMF.pure true :=
  ⟨realizes_maliciousGMW_in_authGMW 3 1 1 gmwExampleCircuit3,
   eval_exec_maliciousGMWAuthHonestEnv 3 1 1 gmwExampleCircuit3 x target κ z⟩

end Cslib.Crypto.Protocols.UC

end
