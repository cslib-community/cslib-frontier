/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.GameShape
public import CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Interactive.GKR.PublicCoinHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Native public-coin (`GameShape`) repeated-squaring GKR protocol

This module packages the repeated-squaring GKR matrix-power protocol
(`Cslib.Interactive.GKR.MatrixPower`, `Cslib.Interactive.GKR.WordRounds`,
`Cslib.Interactive.GKR.MatrixPowerProver`) directly as an explicit two-player public-coin
extensive-form game (`Cslib.Complexity.GameShape`) without Goldwasser–Sipser compilation:
every verifier challenge is a raw block of `cw = coinBits p (t * (m + 1))` fair public coins
reduced modulo `p = bertrandPrime (16 * m * t + 4)`.

* `publicCoinShape m t K` lists `2 * K + 1` alternating moves (verifier first): `(.verifier, 0)`,
  `t` levels of `m` degree-`2` sumcheck rounds and one degree-`2 * m` line round, and zero-bit
  alternating padding past `t * (m + 1)` round pairs.
* `publicCoinVerify` deterministically verifies the raw transcript left to right in polynomial time
  when `F.IsPolyTime encI`.
* `publicCoinProver` extracts the reduced public coins from a transcript prefix into a synthetic
  `Interaction.History` and delegates directly to `MatrixPower.honestReply`, inheriting its
  `2 ^ O(F.dim a.index)` native runtime (`exists_computableInO_honestReply`) and exact polynomial
  specifications (`honestReply_sumcheck_spec`, `honestReply_line_spec`).
* `exists_publicCoin_of_family` certifies exact completeness `1` (`evalNatWithProver =
  2 ^ verifierBits`) with move-length-bounded replies and soundness at most `1 / 4` against all
  unbounded provers for families whose matrices have row sums at most `1`.

## Main definitions

* `Cslib.Interactive.GKR.MatrixPower.publicCoinShape`: explicit `2 * K + 1`-move alternating
  `GameShape` for repeated squaring.
* `Cslib.Interactive.GKR.MatrixPower.publicCoinVerify`: deterministic public-coin transcript
  verifier.
* `Cslib.Interactive.GKR.MatrixPower.publicCoinProver`: deterministic `GameShape` honest prover
  wrapping `MatrixPower.honestReply`.

## Main results

* `Cslib.Interactive.GKR.MatrixPower.publicCoinShape_map_fst`,
  `Cslib.Interactive.GKR.MatrixPower.publicCoinShape_pt`: alternating player pattern and unary
  polynomial-time computability of `publicCoinShape`.
* `Cslib.Interactive.GKR.MatrixPower.exists_publicCoin_of_family`: deterministic polynomial-time
  verifier, `2 ^ O(m)` honest prover with move-length bound, completeness `1`, and soundness
  `≤ 1 / 4`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6
-/

public section

open MvPolynomial Cslib.BitString Cslib.Complexity Cslib.Complexity.GameShape
open Turing Turing.MultiTapeTM
open Cslib.Complexity.Interaction (History encReplyInput)
open Cslib.Interactive.Sumcheck (WordState encWordState)
open Polynomial (evalCoeffListMod)
open scoped Fin.NatCast

namespace Cslib.Interactive.GKR.MatrixPower

/-! ### Public-coin game shape, deterministic verifier, and honest prover -/

section PublicCoinDefs

/-- Explicit `2 * K + 1`-move alternating `GameShape` (Arthur first) for `t` levels of `m`-bit
repeated matrix squaring over `ZMod (bertrandPrime (16 * m * t + 4))`, padded with zero-bit
alternating moves past `t * (m + 1)` round pairs. -/
@[expose] def publicCoinShape (m t K : ℕ) : GameShape :=
  let p := bertrandPrime (16 * m * t + 4)
  let ew := elemWidth p
  let cw := coinBits p (t * (m + 1))
  (List.range (2 * K + 1)).map fun j =>
    if j % 2 = 0 then
      if j = 0 then (.verifier, 0)
      else if (j - 1) / 2 < t * (m + 1) then (.verifier, cw)
      else (.verifier, 0)
    else
      let q := j / 2
      if q < t * (m + 1) then
        (.prover, (if q % (m + 1) < m then 3 else m + m + 1) * ew)
      else (.prover, 0)

private def scShape (p cw : ℕ) : ℕ → GameShape
  | 0 => []
  | k + 1 => (.prover, 3 * elemWidth p) :: (.verifier, cw) :: scShape p cw k

private def levelShape (p m cw : ℕ) : GameShape :=
  scShape p cw m ++ [(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)]

private def protocolShape (p m cw : ℕ) : ℕ → GameShape
  | 0 => []
  | t + 1 => levelShape p m cw ++ protocolShape p m cw t

private def padShape : ℕ → GameShape
  | 0 => []
  | r + 1 => (.prover, 0) :: (.verifier, 0) :: padShape r

private def levelBits (p m cw : ℕ) : ℕ :=
  m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)

private def roundOffset (p m cw ℓ k : ℕ) : ℕ :=
  ℓ * levelBits p m cw + k * (3 * elemWidth p + cw)

private def coinOffset (p m cw ℓ k : ℕ) : ℕ :=
  roundOffset p m cw ℓ k + (if k < m then 3 else m + m + 1) * elemWidth p

private def pairAt (p m t cw q : ℕ) : GameShape :=
  if q < t * (m + 1) then
    [(.prover, (if q % (m + 1) < m then 3 else m + m + 1) * elemWidth p), (.verifier, cw)]
  else [(.prover, 0), (.verifier, 0)]

private def pairsFrom (p m t cw a : ℕ) : ℕ → GameShape
  | 0 => []
  | n + 1 => pairAt p m t cw a ++ pairsFrom p m t cw (a + 1) n

private theorem publicCoinShape_eq_pairsFrom (m t K : ℕ) :
    let p := bertrandPrime (16 * m * t + 4)
    let cw := coinBits p (t * (m + 1))
    publicCoinShape m t K = (.verifier, 0) :: pairsFrom p m t cw 0 K := by
  intro p cw
  let f (j : ℕ) : GamePlayer × ℕ :=
    if j % 2 = 0 then
      if j = 0 then (.verifier, 0)
      else if (j - 1) / 2 < t * (m + 1) then (.verifier, cw)
      else (.verifier, 0)
    else
      let q := j / 2
      if q < t * (m + 1) then
        (.prover, (if q % (m + 1) < m then 3 else m + m + 1) * elemWidth p)
      else (.prover, 0)
  have haux : ∀ a n, (List.range (2 * n)).map (fun i => f (2 * a + 1 + i)) =
      pairsFrom p m t cw a n := by
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ_eq_map, List.map_cons,
        List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      have h1 : f (2 * a + 1 + 0) =
          if a < t * (m + 1) then
            (.prover, (if a % (m + 1) < m then 3 else m + m + 1) * elemWidth p)
          else (.prover, 0) := by
        simp only [f, add_zero, show (2 * a + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
          show (2 * a + 1) / 2 = a by omega]
      have h2 : f (2 * a + 1 + (0 + 1)) =
          if a < t * (m + 1) then (.verifier, cw) else (.verifier, 0) := by
        simp only [f, show (2 * a + 1 + (0 + 1)) % 2 = 0 by omega, ↓reduceIte,
          show 2 * a + 1 + (0 + 1) ≠ 0 by omega,
          show (2 * a + 1 + (0 + 1) - 1) / 2 = a by omega]
      have htail : (List.range (2 * n)).map (((fun i => f (2 * a + 1 + i)) ∘ Nat.succ) ∘ Nat.succ) =
          (List.range (2 * n)).map (fun i => f (2 * (a + 1) + 1 + i)) :=
        List.map_congr_left fun i _ => congrArg f (by omega)
      have h2' : f (2 * a + 1 + Nat.succ 0) =
          if a < t * (m + 1) then (.verifier, cw) else (.verifier, 0) := h2
      simp only [pairsFrom, pairAt]
      change f (2 * a + 1 + 0) :: f (2 * a + 1 + Nat.succ 0) ::
          (List.range (2 * n)).map (((fun i => f (2 * a + 1 + i)) ∘ Nat.succ) ∘ Nat.succ) = _
      rw [h1, h2', htail, ih (a + 1)]
      split_ifs <;> rfl
  change (List.range (2 * K + 1)).map f = _
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  have h0 : (List.range (2 * K)).map (f ∘ Nat.succ) =
      (List.range (2 * K)).map (fun i => f (2 * 0 + 1 + i)) :=
    List.map_congr_left fun i _ => congrArg f (by omega)
  exact h0.trans (haux 0 K)

private theorem pairsFrom_add (p m t cw a n₁ n₂ : ℕ) :
    pairsFrom p m t cw a (n₁ + n₂) =
      pairsFrom p m t cw a n₁ ++ pairsFrom p m t cw (a + n₁) n₂ := by
  induction n₁ generalizing a with
  | zero => simp [pairsFrom]
  | succ n₁ ih =>
    rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega, pairsFrom, pairsFrom, ih (a + 1),
      List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

private theorem pairsFrom_sc (p m t cw ℓ k : ℕ) (hℓ : ℓ < t) :
    ∀ r, k + r ≤ m → pairsFrom p m t cw ((m + 1) * ℓ + k) r = scShape p cw r
  | 0, _ => rfl
  | r + 1, hr => by
    have hlt : (m + 1) * ℓ + k < t * (m + 1) := by nlinarith
    have hmod : ((m + 1) * ℓ + k) % (m + 1) = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [pairsFrom, pairAt, ite_eq_left hlt, hmod, ite_eq_left (by omega : k < m),
      show (m + 1) * ℓ + k + 1 = (m + 1) * ℓ + (k + 1) by omega,
      pairsFrom_sc p m t cw ℓ (k + 1) hℓ r (by omega)]
    rfl

private theorem pairsFrom_protocol (p m t cw ℓ : ℕ) :
    ∀ r, ℓ + r ≤ t → pairsFrom p m t cw ((m + 1) * ℓ) ((m + 1) * r) = protocolShape p m cw r
  | 0, _ => by simp [pairsFrom, protocolShape]
  | r + 1, hr => by
    rw [show (m + 1) * (r + 1) = (m + 1) + (m + 1) * r by ring, pairsFrom_add, pairsFrom_add,
      show (m + 1) * ℓ + (m + 1) = (m + 1) * (ℓ + 1) by ring,
      pairsFrom_protocol p m t cw (ℓ + 1) r (by omega),
      show (m + 1) * ℓ = (m + 1) * ℓ + 0 by omega,
      pairsFrom_sc p m t cw ℓ 0 (by omega) m (by omega)]
    have hlt : (m + 1) * ℓ + m < t * (m + 1) := by nlinarith
    have hmod : ((m + 1) * ℓ + m) % (m + 1) = m := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.add_zero, pairsFrom, pairAt, ite_eq_left hlt, hmod, lt_self_iff_false,
      ↓reduceIte, List.append_nil, protocolShape, levelShape]

private theorem pairsFrom_pad (p m t cw a : ℕ) (ha : t * (m + 1) ≤ a) :
    ∀ r, pairsFrom p m t cw a r = padShape r
  | 0 => rfl
  | r + 1 => by
    rw [pairsFrom, pairAt, ite_eq_right (by omega), pairsFrom_pad p m t cw (a + 1) (by omega) r]
    rfl

private theorem publicCoinShape_eq (m t K : ℕ) (hK : t * (m + 1) ≤ K) :
    let p := bertrandPrime (16 * m * t + 4)
    let cw := coinBits p (t * (m + 1))
    publicCoinShape m t K =
      (.verifier, 0) :: (protocolShape p m cw t ++ padShape (K - t * (m + 1))) := by
  intro p cw
  rw [publicCoinShape_eq_pairsFrom]
  congr 1
  have hK' : K = (m + 1) * t + (K - t * (m + 1)) := by
    rw [Nat.mul_comm]
    omega
  conv_lhs => rw [hK', pairsFrom_add]
  rw [zero_add, pairsFrom_pad p m t cw ((m + 1) * t) (by rw [Nat.mul_comm]) (K - t * (m + 1))]
  simpa only [Nat.mul_zero] using
    congrArg (· ++ padShape (K - t * (m + 1))) (pairsFrom_protocol p m t cw 0 t (by omega))

/-- `publicCoinShape m t K` always alternates players starting with the verifier, of length
`2 * K + 1`. -/
theorem publicCoinShape_map_fst (m t K : ℕ) :
    (publicCoinShape m t K).map Prod.fst = GamePlayer.alternating .verifier (2 * K + 1) := by
  have hlen : ((publicCoinShape m t K).map Prod.fst).length = 2 * K + 1 := by
    simp only [publicCoinShape, List.length_map, List.length_range]
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ => ?_
  have halt : ∀ (pl : GamePlayer) (n i : ℕ) (hi : i < n),
      (GamePlayer.alternating pl n)[i]'(by simpa only [GamePlayer.length_alternating] using hi) =
        if i % 2 = 0 then pl else pl.other := by
    intro pl n
    induction n generalizing pl with
    | zero =>
      intro _ h
      omega
    | succ n ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [GamePlayer.alternating, List.getElem_cons_succ, ih pl.other i (by omega)]
        cases pl <;> rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
          simp [GamePlayer.other, h, Nat.add_mod]
  rw [halt .verifier (2 * K + 1) i (by omega)]
  simp only [publicCoinShape, List.getElem_map, List.getElem_range]
  split_ifs <;> rfl

/-- `publicCoinShape` is computable in polynomial time from unary `(m, t, K)`. -/
theorem publicCoinShape_pt :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => publicCoinShape q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encGameShape := by
  open ComputableInPolyTime in
  let E := encProd (encProd encUnary encUnary) encUnary
  let E' := encProd E encUnary
  have hm : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) E encUnary := by polytime
  have ht : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) E encUnary := by polytime
  have hK : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) E encUnary := by polytime
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bertrandPrime (16 * q.1.1 * q.1.2 + 4))
      E encNat := unary_to_binary.comp (unary_bertrandPrime (by polytime))
  have hew := elemWidth_pt hp
  have hcw := coinBits_pt hp (unary_to_binary.comp (ht.unary_mul' (hm.unary_add' (const 1))))
  refine mapWithInput (encA := encUnary) (encB := encProd encGamePlayer encUnary)
    (range.comp (by polytime)) ?_
  have _hm' := hm.comp (fst E encUnary)
  have _ht' := ht.comp (fst E encUnary)
  have _hew' := hew.comp (fst E encUnary)
  have _hcw' := hcw.comp (fst E encUnary)
  have hj : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => u.2) E' encUnary := snd _ _
  have hc0 : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 % 2 = 0)) E' encBool :=
    decide_eq' (by polytime) (const (encOut := encUnary) 0)
  have hc1 : ComputableInPolyTime (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 = 0)) E' encBool :=
    decide_eq' hj (const (encOut := encUnary) 0)
  have hc2 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide ((u.2 - 1) / 2 < u.1.1.2 * (u.1.1.1 + 1))) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hc3 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 / 2 < u.1.1.2 * (u.1.1.1 + 1))) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hc4 : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ => decide (u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1)) E' encBool :=
    unary_lt' (by polytime) (by polytime)
  have hv0 : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => (GamePlayer.verifier, (0 : ℕ))) E'
      (encProd encGamePlayer encUnary) := const (GamePlayer.verifier, (0 : ℕ))
  have hvc : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        (GamePlayer.verifier, coinBits (bertrandPrime (16 * u.1.1.1 * u.1.1.2 + 4))
          (u.1.1.2 * (u.1.1.1 + 1)))) E' (encProd encGamePlayer encUnary) :=
    (const GamePlayer.verifier).prod _hcw'
  have hp0 : ComputableInPolyTime
      (fun _ : ((ℕ × ℕ) × ℕ) × ℕ => (GamePlayer.prover, (0 : ℕ))) E'
      (encProd encGamePlayer encUnary) := const (GamePlayer.prover, (0 : ℕ))
  have hdeg : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        if u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1 then 3 else u.1.1.1 + u.1.1.1 + 1) E' encUnary :=
    ite_decide hc4 (const 3) (by polytime)
  have hpc : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × ℕ) × ℕ =>
        (GamePlayer.prover,
          (if u.2 / 2 % (u.1.1.1 + 1) < u.1.1.1 then 3 else u.1.1.1 + u.1.1.1 + 1) *
            elemWidth (bertrandPrime (16 * u.1.1.1 * u.1.1.2 + 4)))) E'
      (encProd encGamePlayer encUnary) :=
    (const GamePlayer.prover).prod (hdeg.unary_mul' _hew')
  exact ite_decide hc0 (ite_decide hc1 hv0 (ite_decide hc2 hvc hv0)) (ite_decide hc3 hpc hp0)

/-- Sumcheck-stage state pairing `Sumcheck.WordState` with the remaining transcript suffix. -/
private structure SCState where
  ws : WordState
  rem : List Bool

private enc_structure encSCState : SCState where
  ws : encWordState,
  rem : encBits

/-- Level-loop verifier state pairing `(point, value, ok)` with the remaining transcript suffix. -/
private structure PCState where
  point : List ℕ
  value : ℕ
  ok : Bool
  rem : List Bool

private enc_structure encPCState : PCState where
  point : encNatList,
  value : encNat,
  ok : encBool,
  rem : encBits

private def scRound (p cw : ℕ) (st : SCState) : SCState :=
  let pw := 3 * elemWidth p
  let raw := st.rem.take pw
  let rest := st.rem.drop pw
  let r := binaryValue (rest.take cw) % max p 1
  ⟨st.ws.advance p (decodeCoeffs p 2 raw) r, rest.drop cw⟩

private def runSC (p cw : ℕ) : ℕ → SCState → SCState
  | 0, st => st
  | k + 1, st => runSC p cw k (scRound p cw st)

private theorem foldl_scRound_eq_runSC (p cw k : ℕ) (st : SCState) :
    (List.range k).foldl (fun s _ => scRound p cw s) st = runSC p cw k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih, runSC]

private def lineRound (p m cw : ℕ) (pt : List ℕ) (st : SCState) : PCState :=
  let pw := (m + m + 1) * elemWidth p
  let raw := st.rem.take pw
  let rest := st.rem.drop pw
  let r := binaryValue (rest.take cw) % max p 1
  let rs := decodeCoeffs p (m + m) raw
  let ok := st.ws.ok && decide (evalCoeffListMod p 0 rs * evalCoeffListMod p 1 rs % p =
    st.ws.claim % p)
  ⟨lineMod p (m + m) (pt.take m ++ st.ws.challenges)
      (st.ws.challenges ++ (pt.drop m).take m) r,
    evalCoeffListMod p r rs, ok, rest.drop cw⟩

private def levelRound (p m cw : ℕ) (st : PCState) : PCState :=
  lineRound p m cw st.point ((List.range m).foldl (fun s _ => scRound p cw s)
    ⟨⟨[], st.value, st.ok⟩, st.rem⟩)

private def runLevels (p m cw : ℕ) : ℕ → PCState → PCState
  | 0, st => st
  | t + 1, st => runLevels p m cw t (levelRound p m cw st)

private theorem foldl_levelRound_eq_runLevels (p m cw t : ℕ) (st : PCState) :
    (List.range t).foldl (fun s _ => levelRound p m cw s) st = runLevels p m cw t st := by
  induction t generalizing st with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih, runLevels]

/-- Extract the `q`-th reduced public-coin challenge from a transcript prefix. -/
private def coinAt (p m cw : ℕ) (pref : List Bool) (q : ℕ) : ℕ :=
  let off := coinOffset p m cw (q / (m + 1)) (q % (m + 1))
  binaryValue ((pref.drop off).take cw) % max p 1

/-- Reconstruct the synthetic `Interaction.History` of `Q` completed `(prover, verifier)` rounds
from a public-coin transcript prefix so `MatrixPower.honestReply` can be invoked directly. -/
private def prefixHistory (p m cw Q : ℕ) (pref : List Bool) : History :=
  (List.range Q).foldl (fun acc q => acc ++ [([], []), (encNat (coinAt p m cw pref q), [])]) []

variable {I : Type}

/-- **Deterministic public-coin transcript verifier** for `MatrixPower.Family`: verifies the
address lengths, executes `F.steps a.index` repeated-squaring levels directly on the raw transcript
`tr` over `ZMod (modulus F a.index)`, and checks `F.evalBase` at the final point. -/
def publicCoinVerify (F : Family I) (a : Instance I) (tr : List Bool) : Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let cw := coinBits p (t * (m + 1))
  if decide (a.row.length = m ∧ a.col.length = m) then
    let init : PCState := ⟨(a.row ++ a.col).map Bool.toNat, 1, true, tr⟩
    let final := (List.range t).foldl (fun s _ => levelRound p m cw s) init
    final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)
  else false

/-- **Deterministic public-coin `GameShape` honest prover** for `MatrixPower.Family`: translates the
completed public-coin challenges in `pref` into a synthetic `Interaction.History` and delegates
directly to `MatrixPower.honestReply`. -/
def publicCoinProver (F : Family I) (a : Instance I) (j : ℕ) (pref : List Bool) : List Bool :=
  let p := modulus F a.index
  let m := F.dim a.index
  let t := F.steps a.index
  let total := t * (m + 1)
  let cw := coinBits p total
  let q := j / 2
  if decide (j % 2 = 1) && decide (q < total) then
    honestReply F a (prefixHistory p m cw (min q total) pref) []
  else []

end PublicCoinDefs

/-! ### Polynomial-time verifier and `2 ^ O(m)` honest prover -/

section PublicCoinRuntime

open ComputableInPolyTime

variable {I : Type}

attribute [local fun_prop]
  elemWidth_pt coinBits_pt lineMod_pt decodeCoeffs_pt ComputableInPolyTime.evalCoeffListMod
  Sumcheck.WordState.computableInPolyTime_advance
  Sumcheck.encWordState_mk_polyTime Sumcheck.encWordState_challenges_polyTime
  Sumcheck.encWordState_claim_polyTime Sumcheck.encWordState_ok_polyTime
  encSCState_mk_polyTime encSCState_ws_polyTime encSCState_rem_polyTime
  encPCState_mk_polyTime encPCState_point_polyTime encPCState_value_polyTime
  encPCState_ok_polyTime encPCState_rem_polyTime

private lemma scRound_pt :
    ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => scRound u.1.1.1 u.1.1.2 u.1.2)
      (encProd (encProd (encProd encNat encUnary) encSCState) encUnary) encSCState := by
  let E := encProd (encProd (encProd encNat encUnary) encSCState) encUnary
  have hp : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.1.1) E encNat := by
    polytime
  have hcw : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.1.2) E encUnary := by
    polytime
  have hrem : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => u.1.2.rem) E encBits := by
    polytime
  have hpw : ComputableInPolyTime (fun u : ((ℕ × ℕ) × SCState) × ℕ => 3 * elemWidth u.1.1.1)
      E encUnary := (const 3).unary_mul' (elemWidth_pt hp)
  have hraw := bitsTakeWithInput hrem hpw
  have hrest := bitsDropWithInput hrem hpw
  have hr : ComputableInPolyTime
      (fun u : ((ℕ × ℕ) × SCState) × ℕ =>
        binaryValue ((u.1.2.rem.drop (3 * elemWidth u.1.1.1)).take u.1.1.2) % max u.1.1.1 1)
      E encNat :=
    binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput hrest hcw)) (binary_max' hp (const 1))
  exact encSCState_mk_polyTime
    (WordState.computableInPolyTime_advance (by polytime) hp
      (decodeCoeffs_pt hp (const 2) hraw) hr)
    (bitsDropWithInput hrest hcw)

private lemma scLoop_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p m cw : γ → ℕ} {init : γ → SCState}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encSCState)
    (hnil : ∀ x, (init x).ws.challenges = []) :
    ComputableInPolyTime
      (fun x => (List.range (m x)).foldl (fun s _ => scRound (p x) (cw x) s) (init x))
      encIn encSCState := by
  have _hP := hp.polyBounded_length
  have _hQ := (binary_max' hp (const 1)).polyBounded_length
  have _hM := hm.polyBounded_length
  have _hI := hinit.polyBounded_length
  have hspec := foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : ℕ × ℕ) (s : SCState) (_ : ℕ) => scRound par.1 par.2 s)
    (hp.prod hcw) (range.comp hm) hinit scRound_pt
    (fun x pre s => s.ws.challenges.length = pre.length ∧
      (∀ v ∈ s.ws.challenges, (encNat v).length ≤ (encNat (max (p x) 1)).length) ∧
      (encNat s.ws.claim).length ≤ (encNat (p x)).length + (encSCState (init x)).length + 1 ∧
      s.rem.length ≤ (init x).rem.length)
    (fun x => ⟨by simp [hnil x], fun _ hv => by simp [hnil x] at hv, by
      have h1 : (encNat (init x).ws.claim).length ≤ (encSCState (init x)).length := by
        have := Sumcheck.encWordState_claim_length_le (init x).ws
        enc_len [encSCState_apply, encSCStateFields] at this ⊢
      omega, le_rfl⟩)
    (fun x pre s _ _ ⟨hl, hch, _, hrm⟩ => ⟨by simp [scRound, WordState.advance, hl],
      fun v hv => by
        simp only [scRound, WordState.advance, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hch v hv
        · exact length_encNat_mono (Nat.mod_lt _ (by omega)).le,
      by
        simp only [scRound, WordState.advance]
        exact evalCoeffListMod_size_le.trans (by omega),
      by
        simp only [scRound, List.length_drop]
        omega⟩)
    (size := fun x =>
      8 * (m x * (2 * (encNat (max (p x) 1)).length + 1)) +
      8 * ((encNat (p x)).length + (encSCState (init x)).length + 1) + 64)
    (by growth_poly)
    (fun x pre s hpre ⟨hl, hch, hcl, hrm⟩ => by
      have hpl : s.ws.challenges.length ≤ m x := by
        have := hpre.length_le
        simp only [Function.comp_apply, List.length_range] at this
        omega
      have hB1 : (encList encNat s.ws.challenges).length ≤
          m x * (2 * (encNat (max (p x) 1)).length + 1) := length_encList_le_mul encNat hpl hch
      have hremB : s.rem.length ≤ (encSCState (init x)).length := by
        enc_len [encSCState_apply, encSCStateFields] at hrm ⊢
      change (encSCState s).length ≤ _
      generalize (encSCState (init x)).length = L at hcl hremB ⊢
      simp only [encSCState_apply, encSCStateFields, Sumcheck.encWordState_apply,
        Sumcheck.encWordStateFields, length_encProd, encBits_apply, encBool_apply,
        List.length_singleton]
      omega)
  exact hspec.1

private lemma levelRound_pt :
    ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => levelRound u.1.1.1.1 u.1.1.1.2 u.1.1.2 u.1.2)
      (encProd (encProd (encProd (encProd encNat encUnary) encUnary) encPCState) encUnary)
      encPCState := by
  let E := encProd (encProd (encProd (encProd encNat encUnary) encUnary) encPCState) encUnary
  have hp : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.1) E encNat :=
    by polytime
  have hm : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.2) E encUnary :=
    by polytime
  have hcw : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.2) E encUnary :=
    by polytime
  have hsc := scLoop_pt hp hm hcw
    (init := fun u => ⟨⟨[], u.1.2.value, u.1.2.ok⟩, u.1.2.rem⟩) (by polytime) (fun _ => rfl)
  have hpw := (show ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.1.1.2 + u.1.1.1.2 + 1) E encUnary by
    polytime).unary_mul' (elemWidth_pt hp)
  have hraw := bitsTakeWithInput (encSCState_rem_polyTime hsc) hpw
  have hrest := bitsDropWithInput (encSCState_rem_polyTime hsc) hpw
  have hr : ComputableInPolyTime
      (fun u => binaryValue ((((List.range u.1.1.1.2).foldl (fun s _ =>
          scRound u.1.1.1.1 u.1.1.2 s) ⟨⟨[], u.1.2.value, u.1.2.ok⟩, u.1.2.rem⟩).rem.drop
          ((u.1.1.1.2 + u.1.1.1.2 + 1) * elemWidth u.1.1.1.1)).take u.1.1.2) % max u.1.1.1.1 1)
      E encNat := binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput hrest hcw))
    (binary_max' hp (const 1))
  have hrs := decodeCoeffs_pt hp (hm.unary_add' hm) hraw
  have hws := encSCState_ws_polyTime hsc
  have hch := Sumcheck.encWordState_challenges_polyTime hws
  have hpt : ComputableInPolyTime (fun u : (((ℕ × ℕ) × ℕ) × PCState) × ℕ => u.1.2.point)
      E encNatList := by polytime
  have hleft := (listAppend encNat).comp ((listTakeWithInput hpt hm).prod hch)
  have hright := (listAppend encNat).comp
    (hch.prod (listTakeWithInput (listDropWithInput hpt hm) hm))
  have hev0 := ComputableInPolyTime.evalCoeffListMod hp (const 0) hrs
  have hev1 := ComputableInPolyTime.evalCoeffListMod hp (const 1) hrs
  have hevr := ComputableInPolyTime.evalCoeffListMod hp hr hrs
  have hchk := decide_eq' (binary_mod' (binary_mul' hev0 hev1) hp)
    (binary_mod' (Sumcheck.encWordState_claim_polyTime hws) hp)
  have hok := bool_and' (Sumcheck.encWordState_ok_polyTime hws) hchk
  exact encPCState_mk_polyTime (lineMod_pt hp (hm.unary_add' hm) hleft hright hr) hevr hok
    (bitsDropWithInput hrest hcw)

/-- `publicCoinVerify F` runs in deterministic polynomial time whenever `F.IsPolyTime encI`. -/
private theorem publicCoinVerify_pt (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ComputableInPolyTime (fun x : Instance I × List Bool => publicCoinVerify F x.1 x.2)
      (encProd (encInstance I encI) encBits) encBool := by
  let E := encProd (encInstance I encI) encBits
  have ha : ComputableInPolyTime (fun x : Instance I × List Bool => x.1) E
      (encInstance I encI) := fst _ _
  have htr : ComputableInPolyTime (fun x : Instance I × List Bool => x.2) E encBits := snd _ _
  have hι := encInstance_index_polyTime I encI ha
  have hp := (modulus_polyTime F hF).comp ha
  have hm := hF.dim.comp hι
  have ht := hF.steps.comp hι
  have hcw := coinBits_pt hp (unary_to_binary.comp (ht.unary_mul' (hm.unary_add' (const 1))))
  have hpt0 : ComputableInPolyTime
      (fun x : Instance I × List Bool => (x.1.row ++ x.1.col).map Bool.toNat) E encNatList :=
    (map (unary_to_binary.comp bool_toUnary)).comp (bitsToList.comp (by polytime))
  have hinit : ComputableInPolyTime
      (fun x : Instance I × List Bool =>
        (⟨(x.1.row ++ x.1.col).map Bool.toNat, 1, true, x.2⟩ : PCState)) E encPCState :=
    encPCState_mk_polyTime hpt0 (const 1) (const true) htr
  have hrem_sc (p cw : ℕ) (k : ℕ) (s : SCState) :
      ((List.range k).foldl (fun u _ => scRound p cw u) s).rem.length ≤ s.rem.length := by
    rw [foldl_scRound_eq_runSC]
    induction k generalizing s with
    | zero => exact le_rfl
    | succ k ih => exact (ih _).trans (by
      simp only [scRound, List.length_drop]
      omega)
  have _hP := hp.polyBounded_length
  have _hQ := (binary_max' hp (const 1)).polyBounded_length
  have _hM := hm.polyBounded_length
  have _hP0 := hpt0.polyBounded_length
  have _hTr := htr.polyBounded_length
  have hfinal := foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × ℕ) (s : PCState) (_ : ℕ) =>
      levelRound par.1.1 par.1.2 par.2 s)
    ((hp.prod hm).prod hcw) (range.comp ht) hinit levelRound_pt
    (fun x s => s.point.length ≤ ((x.1.row ++ x.1.col).map Bool.toNat).length +
        (F.dim x.1.index + F.dim x.1.index) ∧
      (∀ v ∈ s.point, (encNat v).length ≤ (encNat (max (modulus F x.1.index) 1)).length + 1) ∧
      (encNat s.value).length ≤ (encNat (modulus F x.1.index)).length + 2 ∧
      s.rem.length ≤ x.2.length)
    (fun x => ⟨Nat.le_add_right _ _, fun v hv => by
      simp only [List.mem_map] at hv
      obtain ⟨b, _, rfl⟩ := hv
      cases b <;> simp [encNat_apply], by simp [encNat_apply], le_rfl⟩)
    (fun x s _ _ ⟨_, _, _, hrm⟩ => ⟨by
      simp only [levelRound, lineRound, length_lineMod]
      exact Nat.le_add_left _ _, fun v hv => by
      simp only [levelRound, lineRound] at hv
      have hpos : 0 < modulus F x.1.index := (modulus_spec F x.1.index).1.pos
      exact (length_encNat_mono (mem_lineMod_lt hpos _ _ _ v hv).le).trans
        ((length_encNat_mono (le_max_left _ _)).trans (Nat.le_succ _)),
      by
        simp only [levelRound, lineRound]
        have hevL := @evalCoeffListMod_size_le (modulus F x.1.index)
        exact hevL.trans (Nat.add_le_add_left (by decide) _),
      by
        simp only [levelRound, lineRound, List.length_drop]
        have hscL := hrem_sc (modulus F x.1.index)
          (coinBits (modulus F x.1.index) (F.steps x.1.index * (F.dim x.1.index + 1)))
          (F.dim x.1.index) ⟨⟨[], s.value, s.ok⟩, s.rem⟩
        exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (hscL.trans hrm))⟩)
    (size := fun x =>
      16 * (((encNatList ((x.1.row ++ x.1.col).map Bool.toNat)).length +
          (F.dim x.1.index + F.dim x.1.index)) *
        (2 * ((encNat (max (modulus F x.1.index) 1)).length + 1) + 1)) +
      16 * ((encNat (modulus F x.1.index)).length + 2) + 16 * x.2.length + 64)
    (by growth_poly)
    (fun x s ⟨hpl, hpv, hvl, hrm⟩ => by
      have hB1 : (encNatList s.point).length ≤
          ((encNatList ((x.1.row ++ x.1.col).map Bool.toNat)).length +
            (F.dim x.1.index + F.dim x.1.index)) *
          (2 * ((encNat (max (modulus F x.1.index) 1)).length + 1) + 1) :=
        length_encList_le_mul encNat (hpl.trans (Nat.add_le_add_right
          (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _) _)) hpv
      change (encPCState s).length ≤ _
      simp only [encPCState_apply, encPCStateFields, length_encProd, encBits_apply, encBool_apply,
        List.length_singleton]
      omega)
  have hev := hF.evalBase.comp (hι.prod (hp.prod (encPCState_point_polyTime hfinal)))
  have hbody := bool_and' (encPCState_ok_polyTime hfinal)
    (decide_eq' (binary_mod' hev hp) (binary_mod' (encPCState_value_polyTime hfinal) hp))
  have hrowL := length_bits.comp (encInstance_row_polyTime I encI ha)
  have hcolL := length_bits.comp (encInstance_col_polyTime I encI ha)
  have hlen : ComputableInPolyTime
      (fun x : Instance I × List Bool =>
        decide (x.1.row.length = F.dim x.1.index ∧ x.1.col.length = F.dim x.1.index)) E encBool :=
    (bool_and' (decide_eq' hrowL hm) (decide_eq' hcolL hm)).of_enc_eq fun x =>
      congrArg encBool (by simp only [Function.comp_apply, Bool.decide_and])
  exact (hlen.ite hbody (const false)).of_enc_eq fun x => congrArg encBool (by
    simp only [publicCoinVerify, Function.comp_apply])

private lemma prefixHistory_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {m cw Q : γ → ℕ} {pref : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encUnary)
    (hpref : ComputableInPolyTime pref encIn encBits) :
    ComputableInPolyTime (fun x => prefixHistory (p x) (m x) (cw x) (Q x) (pref x))
      encIn (encList (encProd encBits encBits)) := by
  let encH := encList (encProd encBits encBits)
  let P := (((ℕ × ℕ) × ℕ) × List Bool)
  let encP := encProd (encProd (encProd encNat encUnary) encUnary) encBits
  have hpar : ComputableInPolyTime (fun x => (((p x, m x), cw x), pref x)) encIn encP :=
    ((hp.prod hm).prod hcw).prod hpref
  have hstep : ComputableInPolyTime
      (fun u : (P × History) × ℕ =>
        u.1.2 ++ [([], []), (encNat (coinAt u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.2), [])])
      (encProd (encProd encP encH) encUnary) encH := by
    let E' := encProd (encProd encP encH) encUnary
    have hp' : ComputableInPolyTime (fun u : (P × History) × ℕ => u.1.1.1.1.1) E' encNat := by
      polytime
    have hm' : ComputableInPolyTime (fun u : (P × History) × ℕ => u.1.1.1.1.2) E' encUnary := by
      polytime
    have hcw' : ComputableInPolyTime (fun u : (P × History) × ℕ => u.1.1.1.2) E' encUnary := by
      polytime
    have hpr' : ComputableInPolyTime (fun u : (P × History) × ℕ => u.1.1.2) E' encBits := by
      polytime
    have hq' : ComputableInPolyTime (fun u : (P × History) × ℕ => u.2) E' encUnary := snd _ _
    have hew' := elemWidth_pt hp'
    have hoff : ComputableInPolyTime
        (fun u : (P × History) × ℕ =>
          coinOffset u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2
            (u.2 / (u.1.1.1.1.2 + 1)) (u.2 % (u.1.1.1.1.2 + 1))) E' encUnary := by
      have hm1 := hm'.unary_add' (const 1)
      have hℓ := hq'.unary_div' hm1
      have hk := hq'.unary_mod' hm1
      have hsw := ((const 3).unary_mul' hew').unary_add' hcw'
      have hlb := (hm'.unary_mul' hsw).unary_add'
        (((hm'.unary_add' hm').unary_add' (const 1)).unary_mul' hew' |>.unary_add' hcw')
      have hd := ite_decide (unary_lt' hk hm') (const 3)
        ((hm'.unary_add' hm').unary_add' (const 1))
      exact ((hℓ.unary_mul' hlb).unary_add' (hk.unary_mul' hsw)).unary_add' (hd.unary_mul' hew')
    have hcoin : ComputableInPolyTime
        (fun u : (P × History) × ℕ => coinAt u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.2)
        E' encNat :=
      binary_mod' (bitsBinaryValue.comp (bitsTakeWithInput (bitsDropWithInput hpr' hoff) hcw'))
        (binary_max' hp' (const 1))
    have hbits : ComputableInPolyTime
        (fun u : (P × History) × ℕ =>
          encNat (coinAt u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.2)) E' encBits :=
      hcoin.of_enc_eq fun _ => rfl
    have he2 : ComputableInPolyTime
        (fun u : (P × History) × ℕ =>
          (encNat (coinAt u.1.1.1.1.1 u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.2), ([] : List Bool)))
        E' (encProd encBits encBits) := hbits.prod (const [])
    exact (listAppend (encProd encBits encBits)).comp
      (((snd _ _).comp (fst _ _)).prod ((const ([], [])).cons' (he2.cons' (const []))))
  have _hQb := hQ.polyBounded_length
  have _hMax := (binary_max' hp (const 1)).polyBounded_length
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : P) (acc : History) (q : ℕ) =>
      acc ++ [([], []), (encNat (coinAt par.1.1.1 par.1.1.2 par.1.2 par.2 q), [])])
    hpar (range.comp hQ) (const []) hstep
    (fun x pre acc => acc.length = 2 * pre.length ∧
      ∀ e ∈ acc, (encProd encBits encBits e).length ≤
        2 * (encNat (max (p x) 1)).length + 8)
    (fun _ => ⟨rfl, fun _ h => by simp at h⟩)
    (fun x pre acc q _ ⟨hl, he⟩ => ⟨by
      simp only [List.length_append, List.length_cons, List.length_nil, hl]
      omega, fun e hm => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl | rfl
      · exact he e hm
      · enc_len
      · have hle : (encNat (coinAt (p x) (m x) (cw x) (pref x) q)).length ≤
            (encNat (max (p x) 1)).length :=
          length_encNat_mono (Nat.mod_lt _ (by omega : 0 < max (p x) 1)).le
        change (encProd encBits encBits
          (encNat (coinAt (p x) (m x) (cw x) (pref x) q), [])).length ≤ _
        enc_len [hle]⟩)
    (size := fun x => 2 * Q x * (2 * (2 * (encNat (max (p x) 1)).length + 8) + 1) + 1)
    (by growth_poly)
    (fun x pre acc hpre ⟨hl, he⟩ => by
      have hpl : acc.length ≤ 2 * Q x := by
        have := hpre.length_le
        simp only [Function.comp_apply, List.length_range] at this
        omega
      exact (length_encList_le_mul (encProd encBits encBits) hpl he).trans (Nat.le_succ _))).1

/-- `publicCoinProver F` runs in `2 ^ O(F.dim a.index) * poly(|enc (a, j, pref)|)` native time and
space (with binary-encoded move index `j`). -/
private theorem exists_computableInO_publicCoinProver (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : (Instance I × ℕ) × List Bool => publicCoinProver F x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance I encI) encNat) encBits) encBits
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D) := by
  let X := (Instance I × ℕ) × List Bool
  let E := encProd (encProd (encInstance I encI) encNat) encBits
  let R := encReplyInput (encInstance I encI)
  have ha : ComputableInPolyTime (fun x : X => x.1.1) E (encInstance I encI) :=
    (fst _ _).comp (fst _ _)
  have hj : ComputableInPolyTime (fun x : X => x.1.2) E encNat := (snd _ _).comp (fst _ _)
  have hpr : ComputableInPolyTime (fun x : X => x.2) E encBits := snd _ _
  have hι := encInstance_index_polyTime I encI ha
  have hp := (modulus_polyTime F hF).comp ha
  have hm := hF.dim.comp hι
  have ht := hF.steps.comp hι
  have htot := ht.unary_mul' (hm.unary_add' (const 1))
  have hcw := coinBits_pt hp (unary_to_binary.comp htot)
  have hq : ComputableInPolyTime (fun x : X => x.1.2 / 2) E encNat := binary_div' hj (const 2)
  have hQ := binary_min_unary' htot hq |>.of_enc_eq fun x => congrArg encUnary (Nat.min_comm _ _)
  let prep : X → Instance I × (History × List Bool) := fun x =>
    (x.1.1, prefixHistory (modulus F x.1.1.index) (F.dim x.1.1.index)
      (coinBits (modulus F x.1.1.index) (F.steps x.1.1.index * (F.dim x.1.1.index + 1)))
      (min (x.1.2 / 2) (F.steps x.1.1.index * (F.dim x.1.1.index + 1))) x.2, [])
  have hprep_pt : ComputableInPolyTime prep E R :=
    ha.prod ((prefixHistory_pt hp hm hcw hQ hpr).prod (const []))
  obtain ⟨dp, hprepO⟩ := hprep_pt.exists_computableInO_pow
  obtain ⟨cL, hL⟩ := hprepO.length_le
  obtain ⟨Cf, Df, hfO⟩ := exists_computableInO_honestReply F hF
  have hcond_pt : ComputableInPolyTime
      (fun x : X => decide (x.1.2 % 2 = 1) &&
        decide (x.1.2 / 2 < F.steps x.1.1.index * (F.dim x.1.1.index + 1))) E encBool :=
    bool_and' (decide_eq' (binary_mod' hj (const 2)) (const 1))
      (binary_lt' hq (unary_to_binary.comp htot))
  obtain ⟨dc, hcondO⟩ := hcond_pt.exists_computableInO_pow
  let D := max (max dp dc) (Df * (dp + 1) + 1)
  let G (x : X) := 2 ^ (D * F.dim x.1.1.index) * ((E x).length + 1) ^ D
  have hpoly {e} (he : e ≤ D) : (fun x : X => ((E x).length + 1) ^ e) ≼ G :=
    BigOLe.of_le fun x =>
      ((Nat.pow_le_pow_right (Nat.succ_pos _) he).trans_eq (one_mul _).symm).trans
        (Nat.mul_le_mul_right _ (Nat.one_le_two_pow))
  have hrep := hfO.comp hprepO
  have hcall : ComputableInOWithOutput
      (fun x : X => honestReply F (prep x).1 (prep x).2.1 (prep x).2.2) E encBits G G := by
    refine hrep.weaken ?_ ?_ <;>
      refine BigOLe.add (hpoly (by omega))
        ((BigOLe.of_le fun x => ?_).trans ((BigOLe.refl G).const_mul (Cf * (cL + cL + 1) ^ Df)))
    all_goals
      have h1 : 1 ≤ ((E x).length + 1) ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hRx : (R (prep x)).length + 1 ≤ (cL + cL + 1) * ((E x).length + 1) ^ dp := by
        have := hL x
        nlinarith
      calc Cf * 2 ^ (Df * F.dim x.1.1.index) * ((R (prep x)).length + 1) ^ Df
          ≤ Cf * 2 ^ (Df * F.dim x.1.1.index) *
              ((cL + cL + 1) * ((E x).length + 1) ^ dp) ^ Df :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRx Df)
        _ = Cf * (cL + cL + 1) ^ Df *
              (2 ^ (Df * F.dim x.1.1.index) * ((E x).length + 1) ^ (dp * Df)) := by
            rw [Nat.mul_pow, ← pow_mul]
            ring
        _ ≤ Cf * (cL + cL + 1) ^ Df * G x := by
            have hD1 : Df ≤ D := (Nat.le_mul_of_pos_right Df (Nat.succ_pos dp)).trans
              ((Nat.le_succ _).trans (le_max_right _ _))
            have hD2 : dp * Df ≤ D := by
              rw [Nat.mul_comm]
              exact (Nat.mul_le_mul_left Df (Nat.le_succ dp)).trans
                ((Nat.le_succ _).trans (le_max_right _ _))
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hD1))
              (Nat.pow_le_pow_right (Nat.succ_pos _) hD2))
  have hdom : (fun x : X => ((E x).length + 1) ^ dc + (G x + ((E x).length + 1))) ≼ G := by
    have hc := hpoly (e := dc) (by omega)
    have hz : (fun _ : X => 1) ≼ G := BigOLe.of_le fun x =>
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have hl : (fun x : X => (E x).length) ≼ G :=
      (BigOLe.of_le fun x => by
        simp only [pow_one]
        omega).trans (hpoly (e := 1) (by omega))
    bigO
  have hite := ComputableInOWithOutput.ite hcondO hcall
    (ComputableInOWithOutput.const (encIn := E) (encMid := encBits) [])
  have hdom' : (fun x : X => ((E x).length + 1) ^ dc +
      if (decide (x.1.2 % 2 = 1) &&
          decide (x.1.2 / 2 < F.steps x.1.1.index * (F.dim x.1.1.index + 1))) = true
        then G x else (E x).length) ≼ G :=
    (BigOLe.of_le fun x => by split_ifs <;> omega).trans hdom
  exact ⟨D, (hite.weaken hdom' hdom').of_enc_eq fun x => congrArg encBits (by
    simp only [publicCoinProver, prep])⟩

end PublicCoinRuntime

/-! ### Exact soundness (`≤ 1 / 4`) and perfect completeness (`1`) -/

section PublicCoinSoundComplete

variable {I : Type}

private theorem scRound_ofFn {p cw : ℕ} (hp : 0 < p) (ws : WordState)
    (y : Fin (3 * elemWidth p) → Bool) (r : Fin cw → Bool) (tail : List Bool) :
    scRound p cw ⟨ws, List.ofFn y ++ (List.ofFn r ++ tail)⟩ =
      ⟨ws.advance p (decodeCoeffs p 2 (List.ofFn y)) (binaryValue (List.ofFn r) % p), tail⟩ := by
  simp only [scRound, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    max_eq_left (Nat.succ_le_of_lt hp)]

private theorem lineRound_ofFn {p m cw : ℕ} (hp : 0 < p) (pt : List ℕ) (ws : WordState)
    (y : Fin ((m + m + 1) * elemWidth p) → Bool) (r : Fin cw → Bool) (tail : List Bool) :
    lineRound p m cw pt ⟨ws, List.ofFn y ++ (List.ofFn r ++ tail)⟩ =
      ⟨lineMod p (m + m) (pt.take m ++ ws.challenges)
          (ws.challenges ++ (pt.drop m).take m) (binaryValue (List.ofFn r) % p),
        evalCoeffListMod p (binaryValue (List.ofFn r) % p) (decodeCoeffs p (m + m) (List.ofFn y)),
        ws.ok && decide (evalCoeffListMod p 0 (decodeCoeffs p (m + m) (List.ofFn y)) *
          evalCoeffListMod p 1 (decodeCoeffs p (m + m) (List.ofFn y)) % p = ws.claim % p),
        tail⟩ := by
  simp only [lineRound, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    max_eq_left (Nat.succ_le_of_lt hp)]

private theorem vecOfList_append_eq {p m : ℕ} {u v : List ℕ} (hu : u.length = m) :
    vecOfList p (m + m) (u ++ v) = Fin.append (vecOfList p m u) (vecOfList p m v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j.val < u.length := hu.symm ▸ j.isLt
    simp only [Fin.append_left, vecOfList, Fin.val_castAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hj]
  · have hj : u.length ≤ m + j.val := hu.symm ▸ Nat.le_add_right m j.val
    simp only [Fin.append_right, vecOfList, Fin.val_natAdd, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hj, hu, Nat.add_sub_cancel_left]

private theorem partialSum_zero_summandAt {p m : ℕ} [Fact p.Prime]
    (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p)) (pt : List ℕ) :
    Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt)) (vecOfList p 0 []) =
      MvPolynomial.eval (vecOfList p (m + m) pt) (multilinearExtension (table (N * N))) := by
  rw [Sumcheck.partialSum]
  have hev : (∑ b : Fin (m - 0) → Bool,
      MvPolynomial.eval (Sumcheck.point (vecOfList p 0 []) b)
        (summandAt N (vecOfList p (m + m) pt))) =
      ∑ b : Fin m → Bool,
        MvPolynomial.eval (bitPoint b) (summandAt N (vecOfList p (m + m) pt)) :=
    Fintype.sum_equiv (Equiv.arrowCongr (finCongr (Nat.sub_zero m)) (Equiv.refl Bool)) _ _
      fun b => congrArg (MvPolynomial.eval · _) (funext fun j => by
        simp [Sumcheck.point, bitPoint, bitVal])
  rw [hev, summandAt, sum_eval_summand]
  exact congrArg (MvPolynomial.eval · _) Fin.append_castAdd_natAdd

private theorem runSC_ok_false (p cw k : ℕ) (ws : WordState) (rem : List Bool)
    (hok : ws.ok = false) : (runSC p cw k ⟨ws, rem⟩).ws.ok = false := by
  induction k generalizing ws rem with
  | zero => exact hok
  | succ k ih => exact ih _ _ (by simp [WordState.advance, hok])

private theorem evalRat_padShape (r : ℕ) (f : List Bool → ℚ) :
    evalRat true (padShape r) f = f [] := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simpa only [padShape, List.nil_append] using
      (evalRat_insert_zero true [] ((.verifier, 0) :: padShape r) .prover f).trans
        ((evalRat_insert_zero true [] (padShape r) .verifier f).trans (ih f))

private theorem evalRat_runSC_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (P : MvPolynomial (Fin m) (ZMod p)) (hP : ∀ j, P.degreeOf j ≤ 2)
    (k : ℕ) (i : ℕ) (hik : i + k = m) (ws : WordState) (hlen : ws.challenges.length = i)
    (hbad : ws.ok = false ∨
      Sumcheck.partialSum P (vecOfList p i ws.challenges) ≠ (ws.claim : ZMod p))
    (cont : SCState → List Bool → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (h0 : ∀ s t, s.ws.ok = false → cont s t = 0)
    (h1 : ∀ s t, cont s t ≤ 1)
    (hcont : ∀ s t, s.ws.challenges.length = m →
      (s.ws.ok = false ∨ Sumcheck.partialSum P (vecOfList p m s.ws.challenges) ≠
        (s.ws.claim : ZMod p)) → cont s t ≤ B) (tail : List Bool) :
    evalRat true (scShape p cw k) (fun s => cont (runSC p cw k ⟨ws, s ++ tail⟩) []) ≤
      B + (k : ℚ) * ((2 : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  induction k generalizing i ws with
  | zero =>
    subst hik
    simpa only [scShape, evalRat_nil, Nat.cast_zero, zero_mul, add_zero, runSC] using
      hcont ⟨ws, [] ++ tail⟩ [] hlen hbad
  | succ k ih =>
    rw [scShape, evalRat_prover_true]
    refine Finset.sup'_le _ _ fun y _ => ?_
    rw [evalRat_verifier]
    have hrec (r : Fin cw → Bool) :
        evalRat true (scShape p cw k) (fun s =>
            cont (runSC p cw (k + 1) ⟨ws, (List.ofFn y ++ (List.ofFn r ++ s)) ++ tail⟩) []) =
          evalRat true (scShape p cw k) (fun s =>
            cont (runSC p cw k ⟨ws.advance p (decodeCoeffs p 2 (List.ofFn y))
              (binaryValue (List.ofFn r) % p), s ++ tail⟩) []) := by
      congr 1 with s : 1
      rw [runSC, List.append_assoc, List.append_assoc, scRound_ofFn hp.out.pos]
    simp_rw [hrec]
    let g := Polynomial.ofNatCoeffList p (decodeCoeffs p 2 (List.ofFn y))
    have hg : g.natDegree ≤ 2 := natDegree_ofNatCoeffList_decodeCoeffs_le 2 _
    let h := Sumcheck.roundPoly P (vecOfList p i ws.challenges)
    have hh : h.natDegree ≤ 2 := Sumcheck.natDegree_roundPoly_le 2 P hP (by omega) _
    by_cases hok : ws.ok = true ∧ g.eval 0 + g.eval 1 = (ws.claim : ZMod p)
    · have hps : Sumcheck.partialSum P (vecOfList p i ws.challenges) ≠ (ws.claim : ZMod p) :=
        hbad.resolve_left (by simp [hok.1])
      have hne : g ≠ h := fun heq => hps
        ((Sumcheck.roundPoly_eval_zero_add_one P (by omega) _).symm.trans (by
          change h.eval 0 + h.eval 1 = _
          rw [← heq]
          exact hok.2))
      refine (evalRat_verifier_disagree_le hne hg hh
        (B := B + (k : ℚ) * ((2 : ℚ) / p + (p : ℚ) / 2 ^ cw))
        (by positivity) (fun _ => evalRat_le_one _ _ fun _ => h1 _ _) fun r hne_r => ?_).trans_eq
        (by
          push_cast
          ring)
      refine ih (i + 1) (by omega) _ (by simp [WordState.advance, hlen]) (Or.inr fun heq => ?_)
      simp only [WordState.advance, vecOfList_append_singleton hlen] at heq
      rw [Sumcheck.eval_roundPoly_eq P (vecOfList p i ws.challenges)] at hne_r
      rw [show (((evalCoeffListMod p (binaryValue (List.ofFn r) % p)
          (decodeCoeffs p 2 (List.ofFn y)) : ℕ) : ZMod p)) =
          g.eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) from
        Polynomial.natCast_evalCoeffListMod ..] at heq
      exact hne_r heq.symm
    · have hall (r : Fin cw → Bool) :
          (ws.advance p (decodeCoeffs p 2 (List.ofFn y)) (binaryValue (List.ofFn r) % p)).ok =
            false := by
        rw [Bool.eq_false_iff]
        intro htrue
        have ⟨ha, hb⟩ := (WordState.advance_ok_iff (d := 2) ws _ _ hg).mp htrue
        exact hok ⟨ha, hb.2⟩
      have hzero : ∀ r : Fin cw → Bool,
          evalRat true (scShape p cw k) (fun s =>
            cont (runSC p cw k ⟨ws.advance p (decodeCoeffs p 2 (List.ofFn y))
              (binaryValue (List.ofFn r) % p), s ++ tail⟩) []) ≤ 0 := fun r =>
        (evalRat_mono true _ (f' := fun _ => 0) fun s =>
          (h0 _ _ (runSC_ok_false _ _ _ _ _ (hall r))).le).trans (evalRat_const _ _ 0).le
      have hsum : (∑ r : Fin cw → Bool,
          evalRat true (scShape p cw k) (fun s =>
            cont (runSC p cw k ⟨ws.advance p (decodeCoeffs p 2 (List.ofFn y))
              (binaryValue (List.ofFn r) % p), s ++ tail⟩) [])) / (2 : ℚ) ^ cw ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun r _ => hzero r) (by positivity)
      exact hsum.trans (by positivity)

private theorem runSC_append (p cw : ℕ) :
    ∀ k (ws : WordState) (s rest : List Bool), s.length = k * (3 * elemWidth p + cw) →
      runSC p cw k ⟨ws, s ++ rest⟩ = ⟨(runSC p cw k ⟨ws, s⟩).ws, rest⟩
  | 0, ws, s, rest, hs => by
    have hnil : s = [] := List.eq_nil_of_length_eq_zero (by simpa using hs)
    subst hnil
    rfl
  | k + 1, ws, s, rest, hs => by
    set w := 3 * elemWidth p + cw
    have hsw : w ≤ s.length := by
      rw [hs, Nat.succ_mul]
      exact Nat.le_add_left w (k * w)
    have hle1 : 3 * elemWidth p ≤ s.length := (Nat.le_add_right _ cw).trans hsw
    have hle2 : cw ≤ (s.drop (3 * elemWidth p)).length := by
      rw [List.length_drop]
      omega
    have hstep : scRound p cw ⟨ws, s ++ rest⟩ =
        ⟨(scRound p cw ⟨ws, s⟩).ws, (s.drop w) ++ rest⟩ := by
      simp only [scRound, w, List.take_append_of_le_length hle1,
        List.drop_append_of_le_length hle1, List.take_append_of_le_length hle2,
        List.drop_append_of_le_length hle2, List.drop_drop]
    have hlen' : (s.drop w).length = k * w := by
      rw [List.length_drop, hs, Nat.succ_mul]
      omega
    have hstep0 : scRound p cw ⟨ws, s⟩ = ⟨(scRound p cw ⟨ws, s⟩).ws, s.drop w⟩ := by
      simp only [scRound, w, List.drop_drop]
    rw [runSC, hstep, runSC_append p cw k _ _ rest hlen', runSC, ← hstep0]

private theorem transcriptLength_scShape (p cw : ℕ) :
    ∀ k, transcriptLength (scShape p cw k) = k * (3 * elemWidth p + cw)
  | 0 => by simp [scShape, transcriptLength]
  | k + 1 => by
    have ih := transcriptLength_scShape p cw k
    simp only [scShape, transcriptLength, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [transcriptLength] at ih
    linarith

private theorem runLevels_ok_false (p m cw : ℕ) :
    ∀ k (st : PCState), st.ok = false → (runLevels p m cw k st).ok = false
  | 0, _, h => h
  | k + 1, st, h => runLevels_ok_false p m cw k _ (by
      simp only [levelRound, foldl_scRound_eq_runSC, lineRound,
        runSC_ok_false p cw m ⟨[], st.value, st.ok⟩ st.rem h, Bool.false_and])

private theorem evalRat_lineRound_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (N : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (pt : List ℕ) (hpt : pt.length = m + m) (ws : WordState) (hws : ws.challenges.length = m)
    (hbad : ws.ok = false ∨ Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt))
      (vecOfList p m ws.challenges) ≠ (ws.claim : ZMod p))
    (rest : GameShape) (f : PCState → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (h0 : ∀ st, st.ok = false → f st = 0) (h1 : ∀ st, f st ≤ 1)
    (hcont : ∀ (pt' : List ℕ) (val' : ℕ) (ok' : Bool), pt'.length = m + m →
      (ok' = false ∨ MvPolynomial.eval (vecOfList p (m + m) pt')
        (multilinearExtension (table N)) ≠ (val' : ZMod p)) →
      evalRat true rest (fun s => f ⟨pt', val', ok', s⟩) ≤ B) :
    evalRat true ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++ rest)
        (fun s => f (lineRound p m cw pt ⟨ws, s⟩)) ≤
      B + ((m + m : ℚ) / p + (p : ℚ) / 2 ^ cw) := by
  simp only [List.cons_append, List.nil_append, evalRat_prover_true]
  refine Finset.sup'_le _ _ fun y _ => ?_
  rw [evalRat_verifier]
  have hrec (r : Fin cw → Bool) :
      evalRat true rest (fun s => f (lineRound p m cw pt
          ⟨ws, List.ofFn y ++ (List.ofFn r ++ s)⟩)) =
        evalRat true rest (fun s => f
          ⟨lineMod p (m + m) (pt.take m ++ ws.challenges)
              (ws.challenges ++ (pt.drop m).take m) (binaryValue (List.ofFn r) % p),
            evalCoeffListMod p (binaryValue (List.ofFn r) % p)
              (decodeCoeffs p (m + m) (List.ofFn y)),
            ws.ok && decide (evalCoeffListMod p 0 (decodeCoeffs p (m + m) (List.ofFn y)) *
              evalCoeffListMod p 1 (decodeCoeffs p (m + m) (List.ofFn y)) % p = ws.claim % p),
            s⟩) := by
    congr 1 with s : 1
    rw [lineRound_ofFn hp.out.pos]
  simp_rw [hrec]
  let q := Polynomial.ofNatCoeffList p (decodeCoeffs p (m + m) (List.ofFn y))
  have hq : q.natDegree ≤ m + m := natDegree_ofNatCoeffList_decodeCoeffs_le (m + m) _
  let xEnd : LevelEnd (ZMod p) m :=
    ⟨vecOfList p (m + m) pt, ⟨vecOfList p m ws.challenges, (ws.claim : ZMod p)⟩⟩
  let qHon := restrictLine xEnd.left xEnd.right (table N)
  have hqHon : qHon.natDegree ≤ m + m := natDegree_restrictLine_le _ _ _
  have hl : xEnd.left = vecOfList p (m + m) (pt.take m ++ ws.challenges) := by
    rw [vecOfList_append_eq (by simp [hpt]), vecOfList_take_castAdd]
  have hr : xEnd.right = vecOfList p (m + m) (ws.challenges ++ (pt.drop m).take m) := by
    rw [vecOfList_append_eq hws, vecOfList_drop_natAdd]
  by_cases hok : ws.ok = true ∧ q.eval 0 * q.eval 1 = (ws.claim : ZMod p)
  · have hne_end : xEnd ∉ endLang N := fun hm =>
      hbad.resolve_left (by simp [hok.1]) hm.choose_spec
    have hne : q ≠ qHon := fun heq => hne_end <|
      (mem_endLang N xEnd).mpr ((eval_restrictLine_mul N xEnd).symm.trans (by
        change qHon.eval 0 * qHon.eval 1 = _
        rw [← heq]
        exact hok.2))
    refine (evalRat_verifier_disagree_le (d := m + m) hne hq hqHon hB
      (fun _ => evalRat_le_one _ _ fun _ => h1 _) fun r hne_r => ?_).trans_eq
      (by
        push_cast
        rfl)
    refine hcont _ _ _ (length_lineMod ..) (Or.inr fun heq => hne_r ?_)
    rw [vecOfList_lineMod, ← hl, ← hr, ← eval_restrictLine] at heq
    have hqr : (((evalCoeffListMod p (binaryValue (List.ofFn r) % p)
        (decodeCoeffs p (m + m) (List.ofFn y)) : ℕ) : ZMod p)) =
        q.eval ((binaryValue (List.ofFn r) % p : ℕ) : ZMod p) :=
      Polynomial.natCast_evalCoeffListMod ..
    exact hqr.symm.trans heq.symm
  · have hall : (ws.ok && decide (evalCoeffListMod p 0 (decodeCoeffs p (m + m) (List.ofFn y)) *
        evalCoeffListMod p 1 (decodeCoeffs p (m + m) (List.ofFn y)) % p = ws.claim % p)) =
        false := by
      refine Bool.eq_false_iff.mpr fun h => ?_
      have h' : ws.ok = true ∧
          evalCoeffListMod p 0 (decodeCoeffs p (m + m) (List.ofFn y)) *
            evalCoeffListMod p 1 (decodeCoeffs p (m + m) (List.ofFn y)) % p = ws.claim % p := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
      refine hok ⟨h'.1, ?_⟩
      have hcast := (ZMod.natCast_eq_natCast_iff' ..).mpr h'.2
      rwa [Nat.cast_mul, Polynomial.natCast_evalCoeffListMod,
        Polynomial.natCast_evalCoeffListMod, Nat.cast_zero, Nat.cast_one] at hcast
    have hzero (pt' : List ℕ) (val' : ℕ) :
        evalRat true rest (fun s => f ⟨pt', val', false, s⟩) ≤ 0 :=
      (evalRat_mono true _ (f' := fun _ => 0) fun s => (h0 _ rfl).le).trans (evalRat_const _ _ 0).le
    simp_rw [hall]
    exact (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun _ _ => hzero _ _)
      (by positivity)).trans (by positivity)

private theorem evalRat_runLevels_bad {p m cw : ℕ} [hp : Fact p.Prime]
    (M : Matrix (Fin m → Bool) (Fin m → Bool) (ZMod p))
    (evalFinal : List ℕ → ℕ)
    (hfin : ∀ u, (evalFinal u : ZMod p) =
      eval (vecOfList p (m + m) u) (multilinearExtension (table M))) :
    ∀ (t : ℕ) (pt : List ℕ), pt.length = m + m → ∀ (val : ℕ) (ok : Bool),
      (ok = false ∨ eval (vecOfList p (m + m) pt)
        (multilinearExtension (table (M ^ 2 ^ t))) ≠ (val : ZMod p)) →
      evalRat true (protocolShape p m cw t) (fun s =>
          let final := runLevels p m cw t ⟨pt, val, ok, s⟩
          ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)) ≤
        (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
  | 0, pt, _, val, ok, hbad => by
    rw [protocolShape, evalRat_nil, Nat.cast_zero, zero_mul]
    change ((ok && decide (evalFinal pt % p = val % p)).toNat : ℚ) ≤ 0
    rcases hbad with rfl | hne
    · simp
    · simp only [pow_zero, pow_one] at hne
      have hf : decide (evalFinal pt % p = val % p) = false :=
        decide_eq_false fun h =>
          hne ((hfin pt).symm.trans ((ZMod.natCast_eq_natCast_iff' ..).mpr h))
      simp only [hf, Bool.and_false, Bool.toNat_false, Nat.cast_zero, le_rfl]
  | t + 1, pt, hpt, val, ok, hbad => by
    let N := M ^ 2 ^ t
    have hsq : M ^ 2 ^ (t + 1) = N * N := by rw [pow_succ, pow_mul, sq]
    let Bline : ℚ := (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
    let f (st : PCState) : ℚ :=
      let final := runLevels p m cw t st
      ((final.ok && decide (evalFinal final.point % p = final.value % p)).toNat : ℚ)
    let fsc (sc : SCState) : ℚ :=
      evalRat true ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++
        protocolShape p m cw t)
        fun s => f (lineRound p m cw pt ⟨sc.ws, s⟩)
    have hsc_bad : ok = false ∨ Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt))
        (vecOfList p 0 []) ≠ (val : ZMod p) := hbad.imp_right fun hne heq =>
      hne (by
        rw [hsq, ← partialSum_zero_summandAt N pt]
        exact heq)
    have hto (b : Bool) : (b.toNat : ℚ) ≤ 1 := by cases b <;> norm_num
    rw [protocolShape, levelShape, List.append_assoc, evalRat_append]
    refine (evalRat_mono_of_length true _ fun s hs => ?_).trans
      ((evalRat_runSC_bad (summandAt N (vecOfList p (m + m) pt)) (degreeOf_summand_le _ _ _)
        m 0 (zero_add m) ⟨[], val, ok⟩ rfl hsc_bad (fun sc _ => fsc sc)
        (B := Bline + ((m + m : ℚ) / p + (p : ℚ) / 2 ^ cw)) (by
          dsimp only [Bline]
          positivity)
        (fun sc _ hokf => by
          refine le_antisymm ?_ (evalRat_nonneg true _ fun _ => by
            dsimp only [f]
            positivity)
          refine (evalRat_mono true _ (f' := fun _ => 0) fun w => ?_).trans (evalRat_const _ _ 0).le
          dsimp only [f]
          rw [runLevels_ok_false p m cw t _ (by simp only [lineRound, hokf, Bool.false_and])]
          simp)
        (fun _ _ => evalRat_le_one _ _ fun _ => hto _)
        (fun sc _ hsclen hscb => evalRat_lineRound_bad N pt hpt sc.ws hsclen hscb _ f
          (B := Bline) (by
            dsimp only [Bline]
            positivity)
          (fun st h => by
            dsimp only [f]
            rw [runLevels_ok_false p m cw t st h]
            simp)
          (fun _ => hto _)
          (fun pt' val' ok' hpt' =>
            evalRat_runLevels_bad (cw := cw) M evalFinal hfin t pt' hpt' val' ok')) []).trans_eq
        (by
          dsimp only [Bline]
          push_cast
          ring))
    rw [transcriptLength_scShape] at hs
    refine le_of_eq (congrArg (evalRat true _) (funext fun rest => congrArg f ?_))
    simp only [levelRound, foldl_scRound_eq_runSC, runSC_append p cw m _ s rest hs,
      List.append_nil]

private theorem sum_pow_le_one {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℕ}
    (hM : ∀ u, ∑ v, M u v ≤ 1) : ∀ k u, ∑ v, (M ^ k) u v ≤ 1
  | 0, u => by simp [Matrix.one_apply]
  | k + 1, u => by
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ c, ∑ v, (M ^ k) u c * M c v = ∑ c, (M ^ k) u c * ∑ v, M c v := by
          simp_rw [← Finset.mul_sum]
      _ ≤ ∑ c, (M ^ k) u c * 1 := Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hM c)
      _ ≤ 1 := by simpa only [mul_one] using sum_pow_le_one hM k u

private theorem publicCoinVerify_sound (F : Family I) (a : Instance I) {K : ℕ}
    (hK : F.steps a.index * (F.dim a.index + 1) ≤ K)
    (hrow : ∀ u, ∑ v, F.matrix a.index u v ≤ 1) (ha : ¬ a.Holds F) :
    4 * evalNat (publicCoinShape (F.dim a.index) (F.steps a.index) K)
        (fun tr => (publicCoinVerify F a tr).toNat) ≤
      2 ^ verifierBits (publicCoinShape (F.dim a.index) (F.steps a.index) K) := by
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set cw := coinBits p (t * (m + 1))
  set g := publicCoinShape m t K
  have hrat : evalRat true g (fun tr => ((publicCoinVerify F a tr).toNat : ℚ)) ≤ 1 / 4 := by
    by_cases hlen : a.row.length = m ∧ a.col.length = m
    · obtain ⟨hprime, hgt⟩ := modulus_spec F a.index
      have : Fact p.Prime := ⟨hprime⟩
      have hpos : 0 < p := hprime.pos
      have hmod : (((F.matrix a.index ^ 2 ^ t) (ofList m a.row) (ofList m a.col) : ℕ) :
          ZMod p) ≠ 1 := by
        have hle := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (ofList m a.col))).trans (sum_pow_le_one hrow (2 ^ t) (ofList m a.row))
        have hne : (F.matrix a.index ^ 2 ^ t) (ofList m a.row) (ofList m a.col) ≠ 1 :=
          fun h => ha ⟨hlen.1, hlen.2, h⟩
        rw [show (F.matrix a.index ^ 2 ^ t) (ofList m a.row) (ofList m a.col) = 0 by omega,
          Nat.cast_zero]
        exact zero_ne_one
      let M := (F.matrix a.index).map (Nat.cast : ℕ → ZMod p)
      have hbad : eval (vecOfList p (m + m) ((a.row ++ a.col).map Bool.toNat))
          (multilinearExtension (table (M ^ 2 ^ t))) ≠ ((1 : ℕ) : ZMod p) := by
        have hmp : (M ^ 2 ^ t) (ofList m a.row) (ofList m a.col) =
            ((F.matrix a.index ^ 2 ^ t) (ofList m a.row) (ofList m a.col) : ZMod p) := by
          change ((Nat.castRingHom (ZMod p)).mapMatrix (F.matrix a.index) ^ 2 ^ t) _ _ = _
          rw [← map_pow]
          rfl
        rw [vecOfList_map_toNat p (by simp [hlen.1, hlen.2]), ofList_append hlen.1 hlen.2,
          eval_multilinearExtension, table_append, hmp, Nat.cast_one]
        exact hmod
      have hshape : g = (.verifier, 0) :: (protocolShape p m cw t ++ padShape (K - t * (m + 1))) :=
        publicCoinShape_eq m t K hK
      have hev : evalRat true g (fun tr => ((publicCoinVerify F a tr).toNat : ℚ)) =
          evalRat true (protocolShape p m cw t) (fun s =>
            let final := runLevels p m cw t ⟨(a.row ++ a.col).map Bool.toNat, 1, true, s⟩
            ((final.ok && decide (F.evalBase a.index p final.point % p =
              final.value % p)).toNat : ℚ)) := by
        have hfn (s : List Bool) : ((publicCoinVerify F a s).toNat : ℚ) =
            let final := runLevels p m cw t ⟨(a.row ++ a.col).map Bool.toNat, 1, true, s⟩
            ((final.ok && decide (F.evalBase a.index p final.point % p =
              final.value % p)).toNat : ℚ) := by
          unfold publicCoinVerify
          have hrl' : a.row.length = F.dim a.index := hlen.1
          have hcl' : a.col.length = F.dim a.index := hlen.2
          simp only [hrl', hcl', and_self, decide_true, ↓reduceIte, foldl_levelRound_eq_runLevels]
          rfl
        rw [hshape]
        simpa only [List.nil_append, evalRat_append, evalRat_padShape, List.append_nil, hfn] using
          evalRat_insert_zero true [] (protocolShape p m cw t ++ padShape (K - t * (m + 1)))
            .verifier (fun tr => ((publicCoinVerify F a tr).toNat : ℚ))
      rw [hev]
      have hpt0 : ((a.row ++ a.col).map Bool.toNat).length = m + m := by
        simp only [List.length_map, List.length_append, hlen.1, hlen.2]
      refine (evalRat_runLevels_bad M (F.evalBase a.index p)
        (fun u => F.evalBase_spec a.index p hprime u) t _ hpt0 1 true (Or.inr hbad)).trans ?_
      have hcw_le : (t * (m + 1) : ℚ) * ((p : ℚ) / 2 ^ cw) ≤ 1 / p := by
        have hN := mul_sq_le_two_pow_coinBits (M := t * (m + 1)) hpos
        have hpQ : (0 : ℚ) < p := by exact_mod_cast hpos
        have hpowQ : (0 : ℚ) < (2 : ℚ) ^ cw := by positivity
        rw [← mul_div_assoc, div_le_div_iff₀ hpowQ hpQ]
        have hQ : ((t * (m + 1) * p ^ 2 : ℕ) : ℚ) ≤ ((2 ^ cw : ℕ) : ℚ) := by exact_mod_cast hN
        push_cast at hQ
        nlinarith
      have hpQ : (0 : ℚ) < p := by exact_mod_cast hpos
      have hgtQ : (16 * (m : ℚ) * (t : ℚ) + 4) < (p : ℚ) := by
        have hgt' : ((16 * m * t + 4 : ℕ) : ℚ) < (p : ℚ) := by exact_mod_cast hgt
        push_cast at hgt'
        exact hgt'
      calc (t : ℚ) * ((4 * m : ℚ) / p + ((m + 1 : ℕ) : ℚ) * ((p : ℚ) / 2 ^ cw))
          = (4 * m * t : ℚ) / p + (t * (m + 1) : ℚ) * ((p : ℚ) / 2 ^ cw) := by
            push_cast
            ring
        _ ≤ (4 * m * t : ℚ) / p + 1 / p := add_le_add le_rfl hcw_le
        _ = (4 * m * t + 1 : ℚ) / p := by ring
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hpQ (by norm_num)]
          nlinarith
    · have hzero (tr : List Bool) : ((publicCoinVerify F a tr).toNat : ℚ) = 0 := by
        simp only [publicCoinVerify]
        have hfalse : decide (a.row.length = F.dim a.index ∧ a.col.length = F.dim a.index) =
            false := decide_eq_false hlen
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero]
      simp_rw [hzero]
      rw [evalRat_const]
      norm_num
  have hQ : ((4 * evalNat g (fun tr => (publicCoinVerify F a tr).toNat) : ℕ) : ℚ) ≤
      ((2 ^ verifierBits g : ℕ) : ℚ) := by
    push_cast
    rw [evalNat_eq_two_pow_mul_evalRat]
    have hp : (0 : ℚ) < (2 : ℚ) ^ verifierBits g := by positivity
    nlinarith
  exact_mod_cast hQ

private theorem evalNatWithProver_append (P : ℕ → List Bool → List Bool)
    (g h : GameShape) (j : ℕ) (pref : List Bool) (f : List Bool → ℕ) :
    evalNatWithProver P (g ++ h) j pref f =
      evalNatWithProver P g j pref fun s =>
        evalNatWithProver P h (j + g.length) (pref ++ s) fun t => f (s ++ t) := by
  induction g generalizing j pref f with
  | nil => simp [evalNatWithProver, evalWithProver]
  | cons x g ih =>
    obtain ⟨_ | _, n⟩ := x
    · simp only [List.cons_append, evalNatWithProver, evalWithProver, List.length_cons]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h' := ih (j + 1) (pref ++ List.ofFn r) fun t => f (List.ofFn r ++ t)
      rw [show j + 1 + g.length = j + (g.length + 1) by omega] at h'
      simpa only [evalNatWithProver, List.append_assoc] using h'
    · simp only [List.cons_append, evalNatWithProver, evalWithProver, List.length_cons]
      have h' := ih (j + 1) (pref ++ List.ofFn (ofList n (P j pref)))
        fun t => f (List.ofFn (ofList n (P j pref)) ++ t)
      rw [show j + 1 + g.length = j + (g.length + 1) by omega] at h'
      simpa only [evalNatWithProver, List.append_assoc] using h'

private theorem evalNatWithProver_padShape (P : ℕ → List Bool → List Bool) :
    ∀ (r j : ℕ) (pref : List Bool) (f : List Bool → ℕ),
      evalNatWithProver P (padShape r) j pref f = f []
  | 0, _, _, _ => rfl
  | r + 1, j, pref, f => by
    simp only [padShape, evalNatWithProver, evalWithProver, List.ofFn_zero, List.append_nil,
      List.nil_append, Finset.univ_unique, Finset.sum_singleton]
    exact evalNatWithProver_padShape P r (j + 2) pref f

private theorem historyChallenges_prefixHistory_append (h : History)
    (e₁ e₂ : List Bool × List Bool) :
    Even h.length → historyChallenges (h ++ [e₁, e₂]) =
      historyChallenges h ++ [Decoder.nat.decode e₂.1] := by
  induction h using historyChallenges.induct with
  | case1 _ _ _ h ih =>
    intro hh
    simp only [List.length_cons, Nat.even_add_one, not_not] at hh
    simp only [List.cons_append, historyChallenges, ih hh]
  | case2 h hne =>
    intro hh
    rcases h with _ | ⟨x, _ | ⟨y, h⟩⟩
    · rfl
    · simp at hh
    · exact absurd rfl (hne x y.1 y.2 h)

private theorem prefixHistory_spec (p m cw : ℕ) (pref : List Bool) :
    ∀ Q, (prefixHistory p m cw Q pref).length = 2 * Q ∧
      historyChallenges (prefixHistory p m cw Q pref) =
        (List.range Q).map (coinAt p m cw pref)
  | 0 => ⟨rfl, rfl⟩
  | Q + 1 => by
    obtain ⟨hl, hc⟩ := prefixHistory_spec p m cw pref Q
    have hstep : prefixHistory p m cw (Q + 1) pref =
        prefixHistory p m cw Q pref ++ [([], []), (encNat (coinAt p m cw pref Q), [])] := by
      simp only [prefixHistory, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    refine ⟨by
      simp [hl]
      omega, ?_⟩
    rw [historyChallenges_prefixHistory_append _ _ _ ⟨Q, by omega⟩, hc, Decoder.nat.decode_enc,
      List.range_succ, List.map_append, List.map_singleton]

private theorem levelPoint_append_eq (p m : ℕ) (pt cs e : List ℕ) :
    ∀ ℓ, (m + 1) * ℓ ≤ cs.length → levelPoint p m pt (cs ++ e) ℓ = levelPoint p m pt cs ℓ
  | 0, _ => rfl
  | ℓ + 1, h => by
    have h' : (m + 1) * ℓ + (m + 1) ≤ cs.length := by
      rw [mul_add, mul_one] at h
      exact h
    rw [levelPoint, levelPoint, levelPoint_append_eq p m pt cs e ℓ (by omega),
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
        simp
        omega)]

private theorem length_scShape (p cw : ℕ) : ∀ k, (scShape p cw k).length = 2 * k
  | 0 => rfl
  | k + 1 => by
    simp only [scShape, List.length_cons, length_scShape p cw k]
    omega

private theorem coinOffset_step_le {p m cw ℓ k q : ℕ} (hk : k ≤ m) (hq : q < (m + 1) * ℓ + k) :
    coinOffset p m cw (q / (m + 1)) (q % (m + 1)) + cw ≤ roundOffset p m cw ℓ k := by
  set a := q / (m + 1)
  set b := q % (m + 1)
  have hdiv : (m + 1) * a + b = q := Nat.div_add_mod q (m + 1)
  have hb : b ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
  simp only [coinOffset, roundOffset, levelBits]
  by_cases ha : a < ℓ
  · have ha1 : a + 1 ≤ ℓ := ha
    have hmul : (a + 1) * (m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)) ≤
        ℓ * (m * (3 * elemWidth p + cw) + ((m + m + 1) * elemWidth p + cw)) :=
      Nat.mul_le_mul_right _ ha1
    rw [Nat.add_mul, one_mul] at hmul
    split_ifs with hbm
    · have : (b + 1) * (3 * elemWidth p + cw) ≤ m * (3 * elemWidth p + cw) :=
        Nat.mul_le_mul_right _ hbm
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : b * (3 * elemWidth p + cw) ≤ m * (3 * elemWidth p + cw) :=
        Nat.mul_le_mul_right _ hb
      omega
  · have haeq : a = ℓ := by nlinarith
    subst haeq
    have hbk : b < k := by omega
    rw [ite_eq_left (by omega : b < m)]
    have : (b + 1) * (3 * elemWidth p + cw) ≤ k * (3 * elemWidth p + cw) :=
      Nat.mul_le_mul_right _ hbk
    rw [Nat.add_mul, one_mul] at this
    omega

private theorem map_coinAt_append_round {p m cw ℓ k : ℕ} (hp : 0 < p) (hk : k ≤ m)
    (pref y rBits : List Bool) (hpref : pref.length = roundOffset p m cw ℓ k)
    (hy : y.length = (if k < m then 3 else m + m + 1) * elemWidth p) (hr : rBits.length = cw) :
    (List.range ((m + 1) * ℓ + k + 1)).map (coinAt p m cw (pref ++ (y ++ rBits))) =
      (List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref) ++ [binaryValue rBits % p] := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun q hq => ?_
    have hle := coinOffset_step_le (p := p) (m := m) (cw := cw) hk (List.mem_range.mp hq)
    simp only [coinAt]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
      simp
      omega)]
  · have hqdiv : ((m + 1) * ℓ + k) / (m + 1) = ℓ := by
      rw [Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
    have hqmod : ((m + 1) * ℓ + k) % (m + 1) = k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [List.cons.injEq, and_true, coinAt, hqdiv, hqmod, coinOffset, ← List.append_assoc,
      max_eq_left (Nat.succ_le_of_lt hp)]
    have hpy : (pref ++ y).length = roundOffset p m cw ℓ k +
        (if k < m then 3 else m + m + 1) * elemWidth p := by
      rw [List.length_append, hpref, hy]
    rw [← hpy, List.drop_left, List.take_of_length_le hr.le]

private theorem evalNatWithProver_scRounds (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime] (ℓ : ℕ) (hℓ : ℓ < F.steps a.index) :
    let p := modulus F a.index
    let m := F.dim a.index
    let cw := coinBits p (F.steps a.index * (m + 1))
    ∀ (rem k : ℕ), k + rem = m → ∀ (pt : List ℕ) (ws : WordState) (pref : List Bool),
      pref.length = roundOffset p m cw ℓ k →
      levelPoint p m ((a.row ++ a.col).map Bool.toNat)
        ((List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref)) ℓ = pt →
      ((List.range ((m + 1) * ℓ + k)).map (coinAt p m cw pref)).drop ((m + 1) * ℓ) =
        ws.challenges →
      ws.ok = true →
      Sumcheck.partialSum (summandAt (((F.matrix a.index).map (Nat.cast : ℕ → ZMod p)) ^
          2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
        (vecOfList p k ws.challenges) = (ws.claim : ZMod p) →
      ∀ (cont : List Bool → List Bool → ℕ) (B : ℕ),
        (∀ s : List Bool,
          s.length = rem * (3 * elemWidth p + cw) →
          (pref ++ s).length = roundOffset p m cw ℓ m →
          levelPoint p m ((a.row ++ a.col).map Bool.toNat)
            ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw (pref ++ s))) ℓ = pt →
          ((List.range ((m + 1) * ℓ + m)).map (coinAt p m cw (pref ++ s))).drop ((m + 1) * ℓ) =
            (runSC p cw rem ⟨ws, s⟩).ws.challenges →
          (runSC p cw rem ⟨ws, s⟩).ws.ok = true →
          Sumcheck.partialSum (summandAt (((F.matrix a.index).map (Nat.cast : ℕ → ZMod p)) ^
              2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
            (vecOfList p m (runSC p cw rem ⟨ws, s⟩).ws.challenges) =
            ((runSC p cw rem ⟨ws, s⟩).ws.claim : ZMod p) →
          cont (pref ++ s) s = 2 ^ B) →
        evalNatWithProver (publicCoinProver F a) (scShape p cw rem)
          (2 * ((m + 1) * ℓ + k) + 1) pref (fun s => cont (pref ++ s) s) =
          2 ^ (verifierBits (scShape p cw rem) + B) := by
  intro p m cw rem
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  induction rem with
  | zero =>
    intro k hk pt ws pref hpref hpt hdrop hok hval cont B hcont
    have hkm : k = m := by omega
    subst hkm
    simp only [scShape, evalNatWithProver, evalWithProver, verifierBits_nil, zero_add]
    exact hcont [] (by simp) (by simpa only [List.append_nil] using hpref)
      (by simpa only [List.append_nil] using hpt)
      (by simpa only [List.append_nil, runSC] using hdrop) hok hval
  | succ rem ih =>
    intro k hk pt ws pref hpref hpt hdrop hok hval cont B hcont
    set q := (m + 1) * ℓ + k
    have hq_lt : q < F.steps a.index * (m + 1) := by
      have h1 : ℓ + 1 ≤ F.steps a.index := hℓ
      have h2 : (ℓ + 1) * (m + 1) ≤ F.steps a.index * (m + 1) := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul, Nat.mul_comm ℓ] at h2
      omega
    have hq_min : min q (F.steps a.index * (m + 1)) = q := Nat.min_eq_left hq_lt.le
    obtain ⟨hhlen, hhcs⟩ := prefixHistory_spec p m cw pref q
    obtain ⟨coeffs, hclen, hclt, hrep, hpoly⟩ :=
      honestReply_sumcheck_spec F a (h := prefixHistory p m cw q pref) hℓ (by omega) hhlen
    have hpv : publicCoinProver F a (2 * q + 1) pref = encodeResidues p coeffs := by
      simp only [publicCoinProver, p, m, cw, show (2 * q + 1) % 2 = 1 by omega,
        show (2 * q + 1) / 2 = q by omega, hq_lt, hq_min, decide_true, Bool.and_self, ↓reduceIte,
        hrep]
    have hylen : (encodeResidues p coeffs).length = 3 * elemWidth p := by
      rw [length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen]
    have hyeq : List.ofFn (ofList (3 * elemWidth p) (publicCoinProver F a (2 * q + 1) pref)) =
        encodeResidues p coeffs := by rw [hpv, ofFn_ofList hylen]
    set y := encodeResidues p coeffs
    simp only [scShape, evalNatWithProver, evalWithProver, hyeq, verifierBits_prover,
      verifierBits_verifier, pow_add]
    rw [show ∑ r : Fin cw → Bool, _ = ∑ _ : Fin cw → Bool,
        2 ^ verifierBits (scShape p cw rem) * 2 ^ B from Finset.sum_congr rfl fun r _ => ?_]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul, mul_assoc]
    · set rv := binaryValue (List.ofFn r) % p
      set pref1 := pref ++ y ++ List.ofFn r
      have hws_len : ws.challenges.length = k := by
        rw [← hdrop, List.length_drop, List.length_map, List.length_range]
        omega
      have hcs1 : (List.range (q + 1)).map (coinAt p m cw pref1) =
          (List.range q).map (coinAt p m cw pref) ++ [rv] := by
        simpa only [pref1, List.append_assoc, ite_eq_left (by omega : k < m)] using
          map_coinAt_append_round hp.out.pos (by omega) pref y (List.ofFn r) hpref
            (by simpa [ite_eq_left (by omega : k < m)] using hylen) List.length_ofFn
      have hdec : decodeCoeffs p 2 y = coeffs := decodeCoeffs_encodeResidues hp.out.pos 2 hclen hclt
      have hpoly' : Polynomial.ofNatCoeffList p coeffs =
          Sumcheck.roundPoly (summandAt ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^
            2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
            (vecOfList p k ws.challenges) := by
        simpa only [p, m, hhcs, hpt, hdrop] using hpoly
      have hev_eq (z : ℕ) : ((evalCoeffListMod p z coeffs : ℕ) : ZMod p) =
          (Sumcheck.roundPoly (summandAt ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^
            2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
            (vecOfList p k ws.challenges)).eval (z : ZMod p) := by
        rw [Polynomial.natCast_evalCoeffListMod]
        exact congrArg (Polynomial.eval (z : ZMod p)) hpoly'
      have hok1 : (ws.advance p coeffs rv).ok = true := by
        simp only [WordState.advance, hok, Bool.true_and, decide_eq_true_eq]
        rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, hev_eq 0, hev_eq 1, Nat.cast_zero,
          Nat.cast_one, Sumcheck.roundPoly_eval_zero_add_one _ (by omega), hval]
      have hval1 : Sumcheck.partialSum (summandAt ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^
          2 ^ (F.steps a.index - 1 - ℓ)) (vecOfList p (m + m) pt))
          (vecOfList p (k + 1) (ws.advance p coeffs rv).challenges) =
          ((ws.advance p coeffs rv).claim : ZMod p) := by
        simp only [WordState.advance, vecOfList_append_singleton hws_len, hev_eq rv,
          Sumcheck.eval_roundPoly_eq]
      have hstep_sc (s : List Bool) :
          runSC p cw (rem + 1) ⟨ws, y ++ (List.ofFn r ++ s)⟩ =
            runSC p cw rem ⟨ws.advance p coeffs rv, s⟩ := by
        rw [runSC]
        simp only [scRound, List.take_left' hylen, List.drop_left' hylen,
          List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hmax, hdec, rv]
      rw [← pow_add]
      have hcall := ih (k + 1) (by omega) pt (ws.advance p coeffs rv) pref1
        (by
          simp [pref1, roundOffset, hpref, hylen, Nat.succ_mul]
          omega)
        (by
          rw [show (m + 1) * ℓ + (k + 1) = q + 1 by omega, hcs1, levelPoint_append_eq _ _ _ _ _ _
            (by simp [q]), hpt])
        (by
          rw [show (m + 1) * ℓ + (k + 1) = q + 1 by omega, hcs1,
            List.drop_append_of_le_length (by simp [q]), hdrop, WordState.advance])
        hok1 hval1 (fun pr' s => cont pr' (y ++ (List.ofFn r ++ s))) B
        (fun s hslen hpr' hpt' hdrop' hok' hval' => by
          have hs' : (y ++ (List.ofFn r ++ s)).length = (rem + 1) * (3 * elemWidth p + cw) := by
            simp only [List.length_append, hylen, List.length_ofFn, hslen, Nat.succ_mul]
            omega
          rw [← hstep_sc s] at hdrop' hok' hval'
          have hpa : pref1 ++ s = pref ++ (y ++ (List.ofFn r ++ s)) := by
            simp [pref1, List.append_assoc]
          rw [hpa] at hpr' hpt' hdrop' ⊢
          exact hcont (y ++ (List.ofFn r ++ s)) hs' hpr' hpt' hdrop' hok' hval')
      simpa only [show 2 * ((m + 1) * ℓ + (k + 1)) + 1 = 2 * q + 1 + 1 + 1 by omega,
        evalNatWithProver, List.append_assoc, pref1] using hcall

private theorem evalNatWithProver_levels (F : Family I) (a : Instance I)
    [hp : Fact (modulus F a.index).Prime] :
    let p := modulus F a.index
    let m := F.dim a.index
    let t := F.steps a.index
    let cw := coinBits p (t * (m + 1))
    let pt0 := (a.row ++ a.col).map Bool.toNat
    ∀ (rem ℓ : ℕ), ℓ + rem = t → ∀ (pt : List ℕ) (val : ℕ) (pref : List Bool),
      pref.length = roundOffset p m cw ℓ 0 →
      pt.length = m + m →
      levelPoint p m pt0 ((List.range ((m + 1) * ℓ)).map (coinAt p m cw pref)) ℓ = pt →
      MvPolynomial.eval (vecOfList p (m + m) pt)
        (multilinearExtension (table (((F.matrix a.index).map (Nat.cast : ℕ → ZMod p)) ^
          2 ^ rem))) = (val : ZMod p) →
      evalNatWithProver (publicCoinProver F a) (protocolShape p m cw rem)
        (2 * ((m + 1) * ℓ) + 1) pref (fun s =>
          let final := runLevels p m cw rem ⟨pt, val, true, s⟩
          (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat) =
        2 ^ verifierBits (protocolShape p m cw rem) := by
  intro p m t cw pt0 rem
  have hmax : max p 1 = p := max_eq_left hp.out.one_le
  induction rem with
  | zero =>
    intro ℓ _ pt val pref _ _ _ hval
    simp only [protocolShape, evalNatWithProver, evalWithProver, runLevels, Bool.true_and,
      verifierBits_nil, pow_zero]
    have heq : F.evalBase a.index p pt % p = val % p := by
      rw [← ZMod.natCast_eq_natCast_iff', F.evalBase_spec a.index p hp.out]
      simpa only [pow_zero, pow_one] using hval
    simp only [heq, decide_true, Bool.toNat_true]
  | succ rem ih =>
    intro ℓ hℓt pt val pref hpref hptlen hpt hval
    have hℓ : ℓ < t := by omega
    let N := (F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^ 2 ^ rem
    have hsc_val : Sumcheck.partialSum (summandAt N (vecOfList p (m + m) pt)) (vecOfList p 0 []) =
        (val : ZMod p) := by
      rw [partialSum_zero_summandAt N pt]
      rwa [pow_succ, pow_mul, sq] at hval
    rw [protocolShape, levelShape, List.append_assoc, evalNatWithProver_append, verifierBits_append,
      length_scShape]
    have hsc := evalNatWithProver_scRounds F a ℓ hℓ m 0 (zero_add m) pt ⟨[], val, true⟩ pref
      hpref (by simpa only [Nat.add_zero] using hpt)
      (by simp only [Nat.add_zero, List.drop_eq_nil_iff, List.length_map, List.length_range,
        le_rfl])
      rfl (by rwa [show t - 1 - ℓ = rem by omega])
      (fun pref1 s => evalNatWithProver (publicCoinProver F a)
        ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++ protocolShape p m cw rem)
        (2 * ((m + 1) * ℓ + 0) + 1 + 2 * m) pref1 fun rest =>
        let final := runLevels p m cw (rem + 1) ⟨pt, val, true, s ++ rest⟩
        (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat)
      (verifierBits ([(.prover, (m + m + 1) * elemWidth p), (.verifier, cw)] ++
        protocolShape p m cw rem))
      (fun s hslen hpref1 hpt1 hdrop1 hok1 hval1 => by
        set q := (m + 1) * ℓ + m
        set sc' := runSC p cw m ⟨⟨[], val, true⟩, s⟩
        have hq_lt : q < t * (m + 1) := by
          have h2 : (ℓ + 1) * (m + 1) ≤ t * (m + 1) := Nat.mul_le_mul_right _ hℓ
          rw [Nat.add_mul, one_mul, Nat.mul_comm ℓ] at h2
          omega
        obtain ⟨hhlen, hhcs⟩ := prefixHistory_spec p m cw (pref ++ s) q
        obtain ⟨coeffs, hclen, hclt, hrep, hpoly⟩ :=
          honestReply_line_spec F a (h := prefixHistory p m cw q (pref ++ s)) hℓ hhlen
        have hpv : publicCoinProver F a (2 * q + 1) (pref ++ s) = encodeResidues p coeffs := by
          simp only [publicCoinProver, p, m, t, cw, show (2 * q + 1) % 2 = 1 by omega,
            show (2 * q + 1) / 2 = q by omega, hq_lt, Nat.min_eq_left hq_lt.le, decide_true,
            Bool.and_self, ↓reduceIte, hrep]
        have hylen : (encodeResidues p coeffs).length = (m + m + 1) * elemWidth p := by
          rw [length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen]
        have hyeq : List.ofFn (ofList ((m + m + 1) * elemWidth p)
            (publicCoinProver F a (2 * q + 1) (pref ++ s))) = encodeResidues p coeffs := by
          rw [hpv, ofFn_ofList hylen]
        set y := encodeResidues p coeffs
        have hdec := decodeCoeffs_encodeResidues hp.out.pos (m + m) hclen hclt
        have hrem_eq : t - 1 - ℓ = rem := by omega
        have hsclen' : sc'.ws.challenges.length = m := by
          rw [← hdrop1, List.length_drop, List.length_map, List.length_range]
          exact Nat.add_sub_cancel_left _ _
        let xEnd : LevelEnd (ZMod p) m :=
          ⟨vecOfList p (m + m) pt, ⟨vecOfList p m sc'.ws.challenges, (sc'.ws.claim : ZMod p)⟩⟩
        have hl : xEnd.left = vecOfList p (m + m) (pt.take m ++ sc'.ws.challenges) := by
          rw [vecOfList_append_eq (by simp [hptlen]), vecOfList_take_castAdd]
        have hr : xEnd.right = vecOfList p (m + m) (sc'.ws.challenges ++ (pt.drop m).take m) := by
          rw [vecOfList_append_eq hsclen', vecOfList_drop_natAdd]
        have hpoly' : Polynomial.ofNatCoeffList p coeffs =
            restrictLine xEnd.left xEnd.right (table N) := by
          change Polynomial.ofNatCoeffList p coeffs =
            restrictLine (vecOfList p (m + m)
              ((levelPoint p m pt0 (historyChallenges (prefixHistory p m cw q (pref ++ s))) ℓ).take
                m ++ (historyChallenges (prefixHistory p m cw q (pref ++ s))).drop ((m + 1) * ℓ)))
              (vecOfList p (m + m)
                ((historyChallenges (prefixHistory p m cw q (pref ++ s))).drop ((m + 1) * ℓ) ++
                  ((levelPoint p m pt0 (historyChallenges (prefixHistory p m cw q (pref ++ s)))
                    ℓ).drop m).take m))
              (table ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^ 2 ^ (t - 1 - ℓ))) at hpoly
          rw [hhcs, hpt1, hdrop1, hrem_eq, ← hl, ← hr] at hpoly
          exact hpoly
        have hev_eq (z : ℕ) : ((evalCoeffListMod p z coeffs : ℕ) : ZMod p) =
            (restrictLine xEnd.left xEnd.right (table N)).eval (z : ZMod p) := by
          rw [Polynomial.natCast_evalCoeffListMod]
          exact congrArg (Polynomial.eval (z : ZMod p)) hpoly'
        have hok_line : evalCoeffListMod p 0 coeffs * evalCoeffListMod p 1 coeffs % p =
            sc'.ws.claim % p := by
          rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hev_eq 0, hev_eq 1, Nat.cast_zero,
            Nat.cast_one, eval_restrictLine_mul]
          rw [show t - 1 - ℓ = rem by omega, Sumcheck.partialSum_self, summandAt,
            eval_summand] at hval1
          exact hval1
        rw [show 2 * ((m + 1) * ℓ + 0) + 1 + 2 * m = 2 * q + 1 by omega]
        simp only [List.cons_append, List.nil_append, evalNatWithProver, evalWithProver, hyeq,
          verifierBits_prover, verifierBits_verifier, pow_add]
        rw [show ∑ r : Fin cw → Bool, _ = ∑ _ : Fin cw → Bool,
            2 ^ verifierBits (protocolShape p m cw rem) from Finset.sum_congr rfl fun r _ => ?_]
        · simp [Finset.sum_const]
        · set rv := binaryValue (List.ofFn r) % p
          set pref2 := pref ++ s ++ y ++ List.ofFn r
          have hcs2 : (List.range ((m + 1) * (ℓ + 1))).map (coinAt p m cw pref2) =
              (List.range q).map (coinAt p m cw (pref ++ s)) ++ [rv] := by
            rw [show (m + 1) * (ℓ + 1) = q + 1 by ring]
            simpa only [pref2, List.append_assoc, lt_self_iff_false, ↓reduceIte] using
              map_coinAt_append_round hp.out.pos le_rfl (pref ++ s) y (List.ofFn r) hpref1
                (by simpa [lt_self_iff_false] using hylen) List.length_ofFn
          have hpt2 : levelPoint p m pt0
              ((List.range ((m + 1) * (ℓ + 1))).map (coinAt p m cw pref2)) (ℓ + 1) =
              lineMod p (m + m) (pt.take m ++ sc'.ws.challenges)
                (sc'.ws.challenges ++ (pt.drop m).take m) rv := by
            rw [hcs2, levelPoint, levelPoint_append_eq _ _ _ _ _ _ (by simp [q]), hpt1,
              List.drop_append_of_le_length (by simp [q]), hdrop1,
              List.take_of_length_le (by simp [hsclen']), nextPoint,
              List.take_append_of_le_length hsclen'.ge, List.take_of_length_le hsclen'.le,
              List.getD_eq_getElem?_getD, List.getElem?_append_right hsclen'.le, hsclen',
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hval2 : eval (vecOfList p (m + m) (lineMod p (m + m)
              (pt.take m ++ sc'.ws.challenges) (sc'.ws.challenges ++ (pt.drop m).take m) rv))
              (multilinearExtension (table N)) = ((evalCoeffListMod p rv coeffs : ℕ) : ZMod p) := by
            rw [vecOfList_lineMod, ← hl, ← hr, ← eval_restrictLine, ← hev_eq rv]
          have hpref2 : pref2.length = roundOffset p m cw (ℓ + 1) 0 := by
            have hstep_off : roundOffset p m cw (ℓ + 1) 0 =
                roundOffset p m cw ℓ m + ((m + m + 1) * elemWidth p + cw) := by
              simp only [roundOffset, levelBits, Nat.zero_mul, Nat.add_zero, Nat.succ_mul]
              omega
            change (pref ++ s).length = roundOffset p m cw ℓ m at hpref1
            simp only [pref2, List.length_append, hpref1, hylen, List.length_ofFn, hstep_off]
            omega
          have hcall := ih (ℓ + 1) (by omega) _ (evalCoeffListMod p rv coeffs) pref2 hpref2
            (length_lineMod ..) hpt2 hval2
          have hstep_lv (rest : List Bool) :
              runLevels p m cw (rem + 1) ⟨pt, val, true, s ++ (y ++ (List.ofFn r ++ rest))⟩ =
                runLevels p m cw rem ⟨lineMod p (m + m) (pt.take m ++ sc'.ws.challenges)
                  (sc'.ws.challenges ++ (pt.drop m).take m) rv,
                  evalCoeffListMod p rv coeffs, true, rest⟩ := by
            change decodeCoeffs p (m + m) y = coeffs at hdec
            rw [runLevels, levelRound, foldl_scRound_eq_runSC, runSC_append p cw m _ s _ hslen]
            simp only [sc', lineRound, List.take_left' hylen, List.drop_left' hylen,
              List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hmax, hdec, rv,
              hok1, hok_line, decide_true, Bool.true_and]
          simpa only [show 2 * ((m + 1) * (ℓ + 1)) + 1 = 2 * q + 1 + 1 + 1 by ring,
            evalNatWithProver, hstep_lv, pref2] using hcall)
    simpa only [Nat.add_zero, List.append_assoc] using hsc

private theorem length_publicCoinProver_le (F : Family I) (a : Instance I) {K : ℕ}
    (hK : F.steps a.index * (F.dim a.index + 1) ≤ K) (j : ℕ) (pref : List Bool) :
    (publicCoinProver F a j pref).length ≤
      moveLength (publicCoinShape (F.dim a.index) (F.steps a.index) K) j := by
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set cw := coinBits p (t * (m + 1))
  set q := j / 2
  unfold publicCoinProver
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hjodd, hqlt⟩ := hc
    change q < t * (m + 1) at hqlt
    set ℓ := q / (m + 1)
    set k := q % (m + 1)
    have hqeq : q = (m + 1) * ℓ + k := (Nat.div_add_mod q (m + 1)).symm
    have hk : k ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
    have hℓ : ℓ < t := by
      have : (m + 1) * ℓ < (m + 1) * t := by
        rw [Nat.mul_comm (m + 1) t]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hjlt : j < 2 * K + 1 := by omega
    have hml : moveLength (publicCoinShape m t K) j =
        (if k < m then 3 else m + m + 1) * elemWidth p := by
      have hqlt' : j / 2 < t * (m + 1) := hqlt
      simp only [moveLength, publicCoinShape, List.map_map, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hjlt, Option.map_some, Option.getD_some,
        Function.comp_apply, show j % 2 ≠ 0 by omega, ↓reduceIte, hqlt']
      rfl
    change (honestReply F a (prefixHistory p m cw (min q (t * (m + 1))) pref) []).length ≤ _
    rw [Nat.min_eq_left hqlt.le, hml, hqeq]
    have hhlen := (prefixHistory_spec p m cw pref q).1
    rw [hqeq] at hhlen
    by_cases hkm : k < m
    · obtain ⟨cs, hclen, hclt, hrep, -⟩ := honestReply_sumcheck_spec F a hℓ hkm hhlen
      rw [hrep, length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen,
        ite_eq_left hkm]
    · have hkeq : k = m := by omega
      rw [hkeq] at hhlen ⊢
      obtain ⟨cs, hclen, hclt, hrep, -⟩ := honestReply_line_spec F a hℓ hhlen
      rw [hrep, length_encodeResidues fun c hc => (hclt c hc).trans_le (le_max_left _ _), hclen,
        ite_eq_right (Nat.lt_irrefl m)]
  · exact Nat.zero_le _

/-- **Native public-coin repeated-squaring certificate**: for any polynomial-time matrix family `F`
with row sums at most `1`, `publicCoinVerify F` is deterministic polynomial-time,
`publicCoinProver F` runs in `2 ^ O(F.dim a.index) * poly(|enc (a, j, pref)|)` native time and space
with replies bounded by `moveLength`, achieves exact completeness `1` on true claims, and achieves
soundness at most `1 / 4` on false claims against all unbounded provers. -/
theorem exists_publicCoin_of_family (F : Family I) {encI : I ↪ List Bool}
    (hF : F.IsPolyTime encI) (hrow : ∀ ι u, ∑ v, F.matrix ι u v ≤ 1) :
    ComputableInPolyTime (fun x : Instance I × List Bool => publicCoinVerify F x.1 x.2)
      (encProd (encInstance I encI) encBits) encBool ∧
    (∃ D : ℕ, ComputableInOWithOutput
      (fun x : (Instance I × ℕ) × List Bool => publicCoinProver F x.1.1 x.1.2 x.2)
      (encProd (encProd (encInstance I encI) encNat) encBits) encBits
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)
      (fun x => 2 ^ (D * F.dim x.1.1.index) *
        ((encProd (encProd (encInstance I encI) encNat) encBits x).length + 1) ^ D)) ∧
    ∀ (a : Instance I) (K : ℕ), F.steps a.index * (F.dim a.index + 1) ≤ K →
      let g := publicCoinShape (F.dim a.index) (F.steps a.index) K
      (∀ j pref, (publicCoinProver F a j pref).length ≤ moveLength g j) ∧
      (a.Holds F → evalNatWithProver (publicCoinProver F a) g 0 []
        (fun tr => (publicCoinVerify F a tr).toNat) = 2 ^ verifierBits g) ∧
      (¬ a.Holds F → 4 * evalNat g (fun tr => (publicCoinVerify F a tr).toNat) ≤
        2 ^ verifierBits g) := by
  refine ⟨publicCoinVerify_pt F hF, exists_computableInO_publicCoinProver F hF, fun a K hK =>
    ⟨length_publicCoinProver_le F a hK, fun ha => ?_,
      publicCoinVerify_sound F a hK (hrow a.index)⟩⟩
  obtain ⟨hrl, hcl, hentry⟩ := ha
  set m := F.dim a.index
  set t := F.steps a.index
  set p := modulus F a.index
  set cw := coinBits p (t * (m + 1))
  have : Fact p.Prime := ⟨(modulus_spec F a.index).1⟩
  have hshape : publicCoinShape m t K =
      (.verifier, 0) :: (protocolShape p m cw t ++ padShape (K - t * (m + 1))) :=
    publicCoinShape_eq m t K hK
  have hvpad : ∀ r, verifierBits (padShape r) = 0 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [padShape, ih]
  have hval0 : MvPolynomial.eval (vecOfList p (m + m) ((a.row ++ a.col).map Bool.toNat))
      (multilinearExtension (table ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^ 2 ^ t))) =
      ((1 : ℕ) : ZMod p) := by
    have hmp : ((F.matrix a.index).map (Nat.cast : ℕ → ZMod p) ^ 2 ^ t)
        (ofList m a.row) (ofList m a.col) = 1 := by
      change ((Nat.castRingHom (ZMod p)).mapMatrix (F.matrix a.index) ^ 2 ^ t) _ _ = 1
      rw [← map_pow]
      change ((F.matrix a.index ^ 2 ^ t) _ _ : ZMod p) = 1
      rw [hentry, Nat.cast_one]
    rw [vecOfList_map_toNat p (by simp [hrl, hcl]), ofList_append hrl hcl,
      eval_multilinearExtension, table_append, hmp, Nat.cast_one]
  change evalNatWithProver (publicCoinProver F a) (publicCoinShape m t K) 0 [] _ =
    2 ^ verifierBits (publicCoinShape m t K)
  rw [hshape, verifierBits_verifier, zero_add, verifierBits_append, hvpad, add_zero]
  simp only [evalNatWithProver, evalWithProver, List.ofFn_zero, List.nil_append, Finset.univ_unique,
    Finset.sum_singleton]
  change evalNatWithProver (publicCoinProver F a)
    (protocolShape p m cw t ++ padShape (K - t * (m + 1))) 1 [] _ = _
  rw [evalNatWithProver_append]
  have hfn (s : List Bool) : (publicCoinVerify F a s).toNat =
      let final := runLevels p m cw t ⟨(a.row ++ a.col).map Bool.toNat, 1, true, s⟩
      (final.ok && decide (F.evalBase a.index p final.point % p = final.value % p)).toNat := by
    unfold publicCoinVerify
    have hrl' : a.row.length = F.dim a.index := hrl
    have hcl' : a.col.length = F.dim a.index := hcl
    simp only [hrl', hcl', and_self, decide_true, ↓reduceIte, foldl_levelRound_eq_runLevels]
    rfl
  have hres := evalNatWithProver_levels F a t 0 (zero_add t)
    ((a.row ++ a.col).map Bool.toNat) 1 [] (by simp [roundOffset])
    (by simp [hrl, hcl, m]) rfl hval0
  simpa only [evalNatWithProver_padShape, List.append_nil, hfn, Nat.mul_zero, zero_add] using hres

end PublicCoinSoundComplete

end Cslib.Interactive.GKR.MatrixPower
