/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.PolyRounds
public import CslibFrontier.Computability.Complexity.Classes.IP.Games.GoldwasserSipser

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Private-coin games with polynomially many rounds and `IP[k(n)] ⊆ AM[k(n) + 2]`

Private-coin interactive games (`Cslib.Complexity.IPPolyGameClass`, `Cslib.Complexity.IPPolyRounds`)
whose move patterns, move lengths, and coin counts vary polynomially with the input length
`n = (enc a).length`, computed in polynomial time from `n` in unary, built on
`Cslib.Complexity.GameShape`. For any constant pattern `π`, padding each move and coin string to
uniform polynomial bounds shows that `IPGameClass enc π = IPPolyGameClass enc (fun _ => π)` and
`IPk enc k = IPPolyRounds enc (fun _ => k)`.

The main theorem is Goldwasser–Sipser [GoldwasserSipser1986] for polynomially many rounds
(`Cslib.Complexity.IPPolyRounds_subset_AMPolyRounds`): `IP[k(n)] ⊆ AM[k(n) + 2]`, without relying
on round collapse (`AMk_eq_AM`, which is unavailable when `k(n)` grows with `n`).

**Source mapping to [GoldwasserSipser1986] (paraphrase):**
* In §3, printed p. 63, a round is a pair of messages, one from each participant. The full proof
  in §4.2, printed p. 65, uses `g(n) = Q(n) / 2` such pairs. We follow that proof's total-message
  convention: its `Q(n)` is Lean's `k(n)` individual moves, and `q(n)` oracle query/reply exchanges
  give `Q(n) = k(n) = 2 * q(n)`. The last paragraph of §3 instead bounds messages sent by the
  verifier; that convention is not used to identify `Q` here. The theorem/proof is in §4.2,
  printed pp. 64–67.
* On members, some prover achieves acceptance at least `2/3`; on nonmembers, every prover's
  acceptance is at most `1/3`. Uniformity means polynomial-time shape and coin-count maps from
  unary input length
  (`encUnary` to `encGameShape` and `encUnary`, respectively), together with polynomial-time
  message and decision maps in their displayed encodings.
* The parallel repetition count `R(n) = 72 * c(n) * W(n)` and its arithmetic are original to this
  implementation. They beat the `μ ^ c(n)` soundness factor of `Emulation.three_mul_value_le_one`
  uniformly in `n` (`Cslib.Complexity.Emulation.six_mul_pow_mul_two_pow_le_three_pow`).

Proof sketch:
1. When `k(n)` is odd, the prover never sees the trailing verifier move, so folding that move into
   the verifier's final decision preserves `IPGame.bestCount`
   (`Cslib.Complexity.IPGame.bestCount_append_verifier`) and reduces the pattern to even length.
2. Emulating the even-length game appended with a final coin-revealing verifier move and merging
   adjacent prover moves (`Cslib.Complexity.GameShape.mergeProver`), plus a dummy zero-bit verifier
   move in the odd case, gives `GamePlayer.alternating .verifier (k(n) + 2)` directly.
3. Dynamic `agrees`, `repeatMsg`, `repeatDec`, `Emulation.check`, and `revealPayoff` run in
   polynomial time via the dynamic certificates in `GameShape` and the `IP/Games` modules.

## Main definitions

* `Cslib.Complexity.IsIPPolyGameVerifier`, `Cslib.Complexity.IPPolyGameClass`,
  `Cslib.Complexity.IPPolyRounds`: private-coin game verifiers with input-length-dependent shapes.

## Main results

* `Cslib.Complexity.IPGameClass_eq_IPPolyGameClass`, `Cslib.Complexity.IPk_eq_IPPolyRounds`:
  constant-pattern dynamic private-coin games coincide with fixed-polynomial-shape games.
* `Cslib.Complexity.IPk_two_mul_add_one_eq`: dropping a trailing verifier move preserves `IP[2 q]`.
* `Cslib.Complexity.IPPolyRounds_subset_AMPolyRounds`: `IP[k(n)] ⊆ AM[k(n) + 2]`.
* `Cslib.Complexity.AMPolyGameClass_subset_IPPolyGameClass`,
  `Cslib.Complexity.AMPolyRounds_subset_IPPolyRounds`: public coins embed into private coins.

## References

* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07] (locators unverified)
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

private theorem computableInPolyTime_unaryOdd {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => decide (k x % 2 = 1)) encIn encBool := by
  fun_prop

namespace Emulation

/-- **Uniform soundness arithmetic for polynomial round counts:** for `1 ≤ c ≤ W` and
`R = 72 * c * W`, `B = R * W`, the soundness factor of `Emulation.three_mul_value_le_one` is
strictly dominated by `(3 / 2) ^ R` for all `n`. -/
theorem six_mul_pow_mul_two_pow_le_three_pow {c W : ℕ} (hc : 1 ≤ c) (hcW : c ≤ W) :
    6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) ^ c * 2 ^ (72 * c * W) ≤
      3 ^ (72 * c * W) := by
  have hW1 : 1 ≤ W := hc.trans hcW
  have hpos : 1 ≤ 72 * c * W * W := by
    have := Nat.mul_le_mul hW1 hW1; nlinarith
  have hbase : 6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) ≤ 2 ^ (40 * W) := by
    have hpowW : W ^ 8 ≤ 2 ^ (8 * W) := by
      calc W ^ 8 ≤ (2 ^ W) ^ 8 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8
        _ = 2 ^ (8 * W) := by rw [← pow_mul, mul_comm]
    calc 6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2)
        ≤ 6 * (72 * W ^ 2 * (2 * (72 * W * W * W)) ^ 2) := by
          gcongr; exact (by omega : 72 * c * W * W + 1 ≤ 2 * (72 * c * W * W)).trans (by gcongr)
      _ = 6 * (288 * 72 ^ 2) * W ^ 8 := by ring
      _ ≤ 2 ^ 24 * 2 ^ (8 * W) := Nat.mul_le_mul (by norm_num) hpowW
      _ = 2 ^ (24 + 8 * W) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (40 * W) := Nat.pow_le_pow_right two_pos (by omega)
  have hsingle : 6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) * 2 ^ (72 * W) ≤ 3 ^ (72 * W) :=
    calc _ ≤ 2 ^ (40 * W) * 2 ^ (72 * W) := Nat.mul_le_mul_right _ hbase
      _ = (2 ^ 28) ^ (4 * W) := by rw [← pow_add, ← pow_mul]; congr 1; omega
      _ ≤ (3 ^ 18) ^ (4 * W) := Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ (72 * W) := by rw [← pow_mul]; congr 1; omega
  calc 6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) ^ c * 2 ^ (72 * c * W)
      ≤ 6 ^ c * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) ^ c * (2 ^ (72 * W)) ^ c := by
        rw [← pow_mul, mul_right_comm 72 W c]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 6))
    _ = (6 * (72 * c ^ 2 * (72 * c * W * W + 1) ^ 2) * 2 ^ (72 * W)) ^ c := by simp only [← mul_pow]
    _ ≤ (3 ^ (72 * W)) ^ c := Nat.pow_le_pow_left hsingle c
    _ = 3 ^ (72 * c * W) := by rw [← pow_mul]; congr 1; ring

end Emulation

/-! ### Dynamic private-coin game classes -/

open IPGame Emulation

/-- `(msg, dec)` is a dynamic private-coin game verifier for `A` with polynomial-time shape `g`
and `ρ(n)` coins evaluated at `n = (enc a).length`. -/
@[expose] def IsIPPolyGameVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (ρ : ℕ → ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ ρ (enc a).length ≤
      3 * bestCount (fun (c : BitString (ρ (enc a).length)) j p => msg (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ (enc a).length)) t => dec (a, List.ofFn c, t))
        (g (enc a).length)) ∧
    (a ∉ A → 3 * bestCount (fun (c : BitString (ρ (enc a).length)) j p =>
        msg (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ (enc a).length)) t => dec (a, List.ofFn c, t))
        (g (enc a).length) ≤
      2 ^ ρ (enc a).length)

/-- Problems decided by polynomial-time private-coin game verifiers whose move pattern at input
length `n` is `π n`. -/
@[expose] def IPPolyGameClass (enc : α ↪ List Bool) (π : ℕ → List GamePlayer) : Set (Set α) :=
  {A | ∃ (g : ℕ → GameShape) (ρ : ℕ → ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool),
    (∀ n, (g n).map Prod.fst = π n) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime ρ encUnary encUnary ∧
      ComputableInPolyTime msg (encMsgInput enc) encBits ∧
      ComputableInPolyTime dec (encDecInput enc) encBool ∧
      IsIPPolyGameVerifier enc g ρ msg dec A}

/-- `IP[k(n)]` for input-length-dependent alternating move count `k : ℕ → ℕ`, verifier first. -/
@[expose] def IPPolyRounds (enc : α ↪ List Bool) (k : ℕ → ℕ) : Set (Set α) :=
  IPPolyGameClass enc (fun n => GamePlayer.alternating .verifier (k n))

/-! ### Constant-pattern dynamic games equal `IPGameClass` -/

private theorem ofFn_ofList_listRow {k P : ℕ} (hk : k ≤ P) (u : List Bool) :
    List.ofFn (BitString.ofList P (BitString.listRow k 0 u)) =
      List.ofFn (BitString.ofList k u) ++ List.replicate (P - k) false := by
  rw [BitString.ofFn_ofList_eq_take, BitString.listRow_zero, List.take_append,
    List.length_ofFn, List.take_of_length_le (by simpa using hk), List.take_replicate,
    Nat.min_eq_left (Nat.sub_le P k)]

private theorem take_eq_append_replicate_iff {k P : ℕ} (hk : k ≤ P) {w v : List Bool}
    (hv : v.length = k) :
    w.take P = v ++ List.replicate (P - k) false ↔
      (w.take P).drop k = List.replicate (P - k) false ∧ w.take k = v := by
  constructor
  · intro h
    refine ⟨by rw [h, List.drop_left' hv], ?_⟩
    have := congrArg (List.take k) h
    rwa [List.take_take, Nat.min_eq_left hk, List.take_left' hv] at this
  · rintro ⟨hd, ht⟩
    rw [← List.take_append_drop k (w.take P), List.take_take, Nat.min_eq_left hk, ht, hd]

private theorem agrees_padMsg (P : ℕ) (msg : ℕ → List Bool → List Bool) (g : GameShape)
    (hg : ∀ x ∈ g, x.2 ≤ P) :
    ∀ (pre suf : GameShape), g = pre ++ suf →
      ∀ (p w : List Bool), p.length = pre.length * P → w.length = suf.length * P →
        agrees (fun j q => BitString.listRow (moveLength g j) 0 (msg j (stripPad P (g.take j) q)))
          (suf.map fun x => (x.1, P)) pre.length p w =
        (isPadded P suf w && agrees msg suf pre.length (stripPad P pre p) (stripPad P suf w)) := by
  intro pre suf
  induction suf generalizing pre with
  | nil => intros; rfl
  | cons x suf ih =>
    obtain ⟨m, k⟩ := x
    intro hsplit p w hp hw
    have hk : k ≤ P := hg (m, k) (hsplit ▸ List.mem_append_right pre List.mem_cons_self)
    have hpre_le : ∀ y ∈ pre, y.2 ≤ P := fun y hy => hg y (hsplit ▸ List.mem_append_left _ hy)
    have hPw : P ≤ w.length := by simp only [List.length_cons, Nat.succ_mul] at hw; omega
    have hkw : k ≤ w.length := hk.trans hPw
    have htakeP : (w.take P).length = P := List.length_take_of_le hPw
    have hdropP : (w.drop P).length = suf.length * P := by
      simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hw ⊢; omega
    have hsplit' : g = (pre ++ [(m, k)]) ++ suf := by
      simpa only [List.append_assoc, List.singleton_append] using hsplit
    have hp' : (p ++ w.take P).length = (pre ++ [(m, k)]).length * P := by
      simp only [List.length_append, List.length_singleton, hp, htakeP]; ring
    have hstrip_p : stripPad P (pre ++ [(m, k)]) (p ++ w.take P) =
        stripPad P pre p ++ w.take k := by
      rw [stripPad_append P pre [(m, k)] hpre_le p (w.take P) hp, stripPad, stripPad,
        List.append_nil, List.take_take, Nat.min_eq_left hk]
    have hstrip_take : (stripPad P ((m, k) :: suf) w).take k = w.take k := by
      rw [stripPad, List.take_left' (List.length_take_of_le hkw)]
    have hstrip_drop : (stripPad P ((m, k) :: suf) w).drop k = stripPad P suf (w.drop P) := by
      rw [stripPad, List.drop_left' (List.length_take_of_le hkw)]
    have hlen_pre : (pre ++ [(m, k)]).length = pre.length + 1 := by simp
    have ih' := ih (pre ++ [(m, k)]) hsplit' (p ++ w.take P) (w.drop P) hp' hdropP
    rw [hlen_pre, hstrip_p] at ih'
    cases m
    · have hgtake : g.take pre.length = pre := by rw [hsplit, List.take_left]
      have hml : moveLength g pre.length = k := by rw [hsplit, moveLength_append_cons]
      simp only [List.map_cons, agrees, isPadded, hgtake, hml, ih', hstrip_take, hstrip_drop,
        ofFn_ofList_listRow hk]
      have hdec : decide (w.take P = List.ofFn (BitString.ofList k
            (msg pre.length (stripPad P pre p))) ++ List.replicate (P - k) false) =
          (decide ((w.take P).drop k = List.replicate (P - k) false) &&
            decide (w.take k =
              List.ofFn (BitString.ofList k (msg pre.length (stripPad P pre p))))) := by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        exact take_eq_append_replicate_iff hk List.length_ofFn
      rw [hdec, Bool.and_assoc, Bool.and_assoc, Bool.and_left_comm (decide (w.take k = _))]
    · simp only [List.map_cons, agrees, isPadded, ih', hstrip_take, hstrip_drop]

private theorem bestCount_padMsg {P ρ R : ℕ} (hρ : ρ ≤ R) (g : GameShape)
    (hg : ∀ x ∈ g, x.2 ≤ P)
    (msg : List Bool → ℕ → List Bool → List Bool) (dec : List Bool → List Bool → Bool) :
    bestCount (ρ := R)
        (fun c j q => BitString.listRow (moveLength g j) 0
          (msg ((List.ofFn c).take ρ) j (stripPad P (g.take j) q)))
        (fun c w => dec ((List.ofFn c).take ρ) (stripPad P g w))
        (g.map fun x => (x.1, P)) =
      2 ^ (R - ρ) *
        bestCount (ρ := ρ) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g := by
  have htr : transcriptLength (g.map fun x => (x.1, P)) = g.length * P := by
    simp [transcriptLength, List.map_map, Function.comp_def]
  unfold bestCount
  rw [← evalNat_mul, ← evalNat_stripPad_isPadded P g hg]
  refine evalNat_congr_of_length _ fun w hw => ?_
  rw [htr] at hw
  simp only [acceptedCoins]
  have hag (c : BitString R) :
      agrees (fun j q => BitString.listRow (moveLength g j) 0
          (msg ((List.ofFn c).take ρ) j (stripPad P (g.take j) q)))
        (g.map fun x => (x.1, P)) 0 [] w =
      (isPadded P g w && agrees (msg ((List.ofFn c).take ρ)) g 0 [] (stripPad P g w)) :=
    agrees_padMsg P (msg ((List.ofFn c).take ρ)) g hg [] g rfl [] w (by simp) hw
  simp_rw [hag]
  cases hpad : isPadded P g w
  · simp
  · simpa only [Bool.true_and, ↓reduceIte] using BitString.card_filter_take hρ
      (fun u => (agrees (msg u) g 0 [] (stripPad P g w) && dec u (stripPad P g w)) = true)

/-- **Constant-pattern dynamic private-coin games coincide with `IPGameClass`**: polynomial-time
fixed-pattern shapes and coin counts embed into uniform polynomial-length shapes and coin strings
by right-padding each move and ignoring trailing coin bits. -/
theorem IPGameClass_eq_IPPolyGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    IPGameClass enc π = IPPolyGameClass enc (fun _ => π) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    refine ⟨evalShape G, fun n => ρ.eval n, msg, dec, fun _ => ?_,
      computableInPolyTime_evalShape G, ComputableInPolyTime.unary_eval ρ, hmsg, hdec, fun a => ?_⟩
    · simp [evalShape, ← hG]
    · simpa [IsIPGameVerifier, countAt] using hA a
  · rintro A ⟨g, ρ, msg, dec, hg, hgp, hρp, hmsg, hdec, hA⟩
    obtain ⟨c, d, hglen⟩ := hgp.polyBounded_length.exists_le
    obtain ⟨c', d', hρlen⟩ := hρp.polyBounded_length.exists_le
    let P : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
    let R : Polynomial ℕ := Polynomial.C c' * (Polynomial.X + 1) ^ d'
    have hP_ge (n : ℕ) (x : GamePlayer × ℕ) (hx : x ∈ g n) : x.2 ≤ P.eval n := by
      have h1 : x.2 ≤ (encGameShape (g n)).length :=
        (le_transcriptLength_of_mem hx).trans (transcriptLength_le_length_encGameShape (g n))
      simpa [P] using h1.trans (hglen n)
    have hρ_le (n : ℕ) : ρ n ≤ R.eval n := by
      simpa [R, encUnary_apply] using hρlen n
    have haM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool => x.1)
        (encMsgInput enc) enc := .fst _ _
    have hnM := (ComputableInPolyTime.encoding_length enc).comp haM
    have hcM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool => x.2.1)
        (encMsgInput enc) encBits := (ComputableInPolyTime.snd _ _).fst'
    have hjM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool => x.2.2.1)
        (encMsgInput enc) encUnary := (ComputableInPolyTime.snd _ _).snd'.fst'
    have hpM : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool => x.2.2.2)
        (encMsgInput enc) encBits := (ComputableInPolyTime.snd _ _).snd'.snd'
    have hgM := hgp.comp hnM
    have hmsg' : ComputableInPolyTime
        (fun x : α × List Bool × ℕ × List Bool =>
          BitString.listRow (moveLength (g (enc x.1).length) x.2.2.1) 0
            (msg (x.1, x.2.1.take (ρ (enc x.1).length), x.2.2.1,
              stripPad (P.eval (enc x.1).length) ((g (enc x.1).length).take x.2.2.1) x.2.2.2)))
        (encMsgInput enc) encBits :=
      (computableInPolyTime_moveLength hgM hjM).bitsRowWithInput (.const 0)
        (hmsg.comp (haM.prod ((hcM.bitsTakeWithInput (hρp.comp hnM)).prod
          (hjM.prod (computableInPolyTime_stripPad ((ComputableInPolyTime.unary_eval P).comp hnM)
            (ComputableInPolyTime.listTakeWithInput hgM hjM) hpM)))))
    have haD : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.1)
        (encDecInput enc) enc := .fst _ _
    have hnD := (ComputableInPolyTime.encoding_length enc).comp haD
    have hcD : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.2.1)
        (encDecInput enc) encBits := (ComputableInPolyTime.snd _ _).fst'
    have hwD : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.2.2)
        (encDecInput enc) encBits := (ComputableInPolyTime.snd _ _).snd'
    have hdec' : ComputableInPolyTime
        (fun x : α × List Bool × List Bool =>
          dec (x.1, x.2.1.take (ρ (enc x.1).length),
            stripPad (P.eval (enc x.1).length) (g (enc x.1).length) x.2.2))
        (encDecInput enc) encBool :=
      hdec.comp (haD.prod ((hcD.bitsTakeWithInput (hρp.comp hnD)).prod
        (computableInPolyTime_stripPad ((ComputableInPolyTime.unary_eval P).comp hnD)
          (hgp.comp hnD) hwD)))
    refine ⟨π.map (·, P), R, _, _, by simp [Function.comp_def], hmsg', hdec', fun a => ?_⟩
    set n := (enc a).length
    have hev : evalShape (π.map (·, P)) n = (g n).map fun x => (x.1, P.eval n) := by
      have hπ : (g n).map Prod.fst = π := hg n
      rw [← hπ]
      simp [evalShape, Function.comp_def]
    have hbc := bestCount_padMsg (hρ_le n) (g n) (hP_ge n)
      (fun c j p => msg (a, c, j, p)) (fun c t => dec (a, c, t))
    have hpow : 2 ^ R.eval n = 2 ^ (R.eval n - ρ n) * 2 ^ ρ n := by
      rw [← pow_add, Nat.sub_add_cancel (hρ_le n)]
    dsimp only [countAt]
    rw [hev, hbc, hpow]
    obtain ⟨h1, h2⟩ := hA a
    exact ⟨fun ha => by
        have := Nat.mul_le_mul_left (2 ^ (R.eval n - ρ n)) (h1 ha)
        linarith,
      fun ha => by
        have := Nat.mul_le_mul_left (2 ^ (R.eval n - ρ n)) (h2 ha)
        linarith⟩

/-- Every constant-round `IP[k]` coincides with `IPPolyRounds enc (fun _ => k)`. -/
theorem IPk_eq_IPPolyRounds {enc : α ↪ List Bool} (k : ℕ) :
    IPk enc k = IPPolyRounds enc (fun _ => k) :=
  IPGameClass_eq_IPPolyGameClass _

/-- Public-coin dynamic games embed into private-coin dynamic games with the same move patterns. -/
theorem AMPolyGameClass_subset_IPPolyGameClass {enc : α ↪ List Bool} (π : ℕ → List GamePlayer) :
    AMPolyGameClass enc π ⊆ IPPolyGameClass enc π := by
  rintro A ⟨g, V, hg, hgp, hV, hA⟩
  refine ⟨g, fun n => transcriptLength (g n),
    fun x => x.2.1.drop x.2.2.2.length, fun x => V (x.1, x.2.2), hg,
    hgp, computableInPolyTime_transcriptLength hgp, by fun_prop, hV.comp (by fun_prop), fun a => ?_⟩
  set n := (enc a).length
  dsimp only
  rw [bestCount_reveal (g n) (fun t => V (a, t)) rfl,
    transcriptLength_eq_verifierBits_add_proverBits, pow_add]
  exact ⟨fun ha => by have := Nat.mul_le_mul_right (2 ^ proverBits (g n)) ((hA a).1 ha); linarith,
    fun ha => by have := Nat.mul_le_mul_right (2 ^ proverBits (g n)) ((hA a).2 ha); linarith⟩

/-- `AM[k(n)] ⊆ IP[k(n)]`. -/
theorem AMPolyRounds_subset_IPPolyRounds {enc : α ↪ List Bool} (k : ℕ → ℕ) :
    AMPolyRounds enc k ⊆ IPPolyRounds enc k :=
  AMPolyGameClass_subset_IPPolyGameClass _

/-! ### Dropping a trailing verifier move and `IP[k(n)] ⊆ AM[k(n) + 2]` -/

private theorem list_take_append_getLastD {β : Type} (l : List β) (d : β) (hl : l ≠ []) :
    l.take (l.length - 1) ++ [l.getLastD d] = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa [List.take_succ_cons, List.getLastD_cons] using ih (by simp)

private theorem list_getLastD_map_fst (l : GameShape) (d : GamePlayer × ℕ) (hl : l ≠ []) :
    (l.getLastD d).1 = (l.map Prod.fst).getLastD d.1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih (by simp)

private theorem computableInPolyTime_appendMsgDec {enc : α ↪ List Bool}
    {L j : α × List Bool × List Bool → ℕ}
    {msg : α × List Bool × ℕ × List Bool → List Bool}
    {dec : α × List Bool × List Bool → Bool}
    (hL : ComputableInPolyTime L (encDecInput enc) encUnary)
    (hj : ComputableInPolyTime j (encDecInput enc) encUnary)
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits)
    (hdec : ComputableInPolyTime dec (encDecInput enc) encBool) :
    ComputableInPolyTime (fun x => dec (x.1, x.2.1, x.2.2 ++ BitString.listRow (L x) 0
      (msg (x.1, x.2.1, j x, x.2.2)))) (encDecInput enc) encBool :=
  have ha : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.1)
      (encDecInput enc) enc := .fst _ _
  have hc : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.2.1)
      (encDecInput enc) encBits := (ComputableInPolyTime.snd _ _).fst'
  have ht : ComputableInPolyTime (fun x : α × List Bool × List Bool => x.2.2)
      (encDecInput enc) encBits := (ComputableInPolyTime.snd _ _).snd'
  hdec.comp (ha.prod (hc.prod (ht.bitsAppend
    (hL.bitsRowWithInput (.const 0) (hmsg.comp (ha.prod (hc.prod (hj.prod ht))))))))

/-- For constant `q`, dropping the trailing verifier move gives `IP[2 * q + 1] = IP[2 * q]`. -/
theorem IPk_two_mul_add_one_eq {enc : α ↪ List Bool} (q : ℕ) :
    IPk enc (2 * q + 1) = IPk enc (2 * q) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    have hpat : G.map Prod.fst = GamePlayer.alternating .verifier (2 * q) ++ [.verifier] := by
      rw [hG, GamePlayer.alternating_two_mul_add_one]
    obtain ⟨G', Gtail, rfl, hG', htail⟩ := List.map_eq_append_iff.1 hpat
    obtain ⟨⟨v, L⟩, Gnil, rfl, hv, hnil⟩ := List.map_eq_cons_iff.1 htail
    subst hv; obtain rfl : Gnil = [] := List.map_eq_nil_iff.1 hnil
    refine ⟨G', ρ, msg,
      fun x => dec (x.1, x.2.1, x.2.2 ++ BitString.listRow (L.eval (enc x.1).length) 0
        (msg (x.1, x.2.1, G'.length, x.2.2))), hG', hmsg,
      computableInPolyTime_appendMsgDec
        ((ComputableInPolyTime.unary_eval L).comp
          ((ComputableInPolyTime.encoding_length enc).comp (.fst _ _)))
        (.const G'.length) hmsg hdec,
      fun a => ?_⟩
    have hlenG : (evalShape G' (enc a).length).length = G'.length := by simp [evalShape]
    have hha := hA a
    dsimp only [countAt] at hha ⊢
    rw [evalShape_append, evalShape_cons, evalShape_nil, bestCount_append_verifier, hlenG] at hha
    simpa only [BitString.listRow_zero] using hha
  · rintro A ⟨G, ρ, msg, dec, hG, hmsg, hdec, hA⟩
    refine ⟨G ++ [(.verifier, 0)], ρ, msg, dec, ?_, hmsg, hdec, fun a => ?_⟩
    · rw [List.map_append, hG, GamePlayer.alternating_two_mul_add_one]; rfl
    · simpa [countAt, evalShape_append, evalShape_cons, evalShape_nil,
        bestCount_append_verifier] using hA a

private theorem map_fst_mergeProver_emulation (B Z ρ : ℕ) :
    ∀ (m : ℕ) (g : GameShape),
      g.map Prod.fst = GamePlayer.alternating .verifier (2 * m) →
      (mergeProver (shape B Z (g ++ [(.verifier, ρ)]))).map Prod.fst =
        GamePlayer.alternating .verifier (2 * m + 2) := by
  intro m
  induction m with
  | zero =>
    intro g hg
    obtain rfl : g = [] := List.map_eq_nil_iff.1 hg
    rfl
  | succ m ih =>
    intro g hg
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, GamePlayer.alternating_add_two] at hg
    dsimp only [GamePlayer.other] at hg
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    obtain ⟨⟨_, nV⟩, g₁, rfl, rfl, hg₁⟩ := List.map_eq_cons_iff.1 hg
    obtain ⟨⟨_, nP⟩, g', rfl, rfl, hg'⟩ := List.map_eq_cons_iff.1 hg₁
    have ih' := ih g' hg'
    rcases h : mergeProver (shape B Z (g' ++ [(.verifier, ρ)])) with _ | ⟨⟨_ | _, nA⟩, tail⟩
    · simp [h, GamePlayer.alternating] at ih'
    · simp only [List.cons_append, shape, mergeProver, h, List.map_cons]
      change _ = .verifier :: .prover :: GamePlayer.alternating .verifier (2 * m + 2)
      rw [← ih', h]
      rfl
    · simp [h, GamePlayer.alternating] at ih'

private def truncShape (g₀ : ℕ → GameShape) (n : ℕ) : GameShape :=
  if (g₀ n).length % 2 = 1 then (g₀ n).take ((g₀ n).length - 1) else g₀ n

private theorem computableInPolyTime_truncShape {g₀ : ℕ → GameShape}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape) :
    ComputableInPolyTime (truncShape g₀) encUnary encGameShape :=
  have hlen : ComputableInPolyTime (fun n => (g₀ n).length) encUnary encUnary :=
    (ComputableInPolyTime.length_list (encPair encGamePlayer encUnary)).comp hgp₀
  ((computableInPolyTime_unaryOdd hlen).ite
    (ComputableInPolyTime.listTakeWithInput hgp₀ (hlen.unary_sub' (.const 1))) hgp₀).of_enc_eq
    fun n => by simp only [truncShape, decide_eq_true_eq]

private def truncDec (enc : α ↪ List Bool) (g₀ : ℕ → GameShape)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool) (x : α × List Bool × List Bool) : Bool :=
  let n := (enc x.1).length
  if (g₀ n).length % 2 = 1 then
    dec₀ (x.1, x.2.1, x.2.2 ++ BitString.listRow ((g₀ n).getLastD (.verifier, 0)).2 0
      (msg₀ (x.1, x.2.1, (g₀ n).length - 1, x.2.2)))
  else dec₀ x

private theorem computableInPolyTime_truncDec {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {msg₀ : α × List Bool × ℕ × List Bool → List Bool} {dec₀ : α × List Bool × List Bool → Bool}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hmsg₀ : ComputableInPolyTime msg₀ (encMsgInput enc) encBits)
    (hdec₀ : ComputableInPolyTime dec₀ (encDecInput enc) encBool) :
    ComputableInPolyTime (truncDec enc g₀ msg₀ dec₀) (encDecInput enc) encBool := by
  have hg₀n := hgp₀.comp ((ComputableInPolyTime.encoding_length enc).comp
    (.fst enc (encPair encBits encBits)))
  have hlen := (ComputableInPolyTime.length_list (encPair encGamePlayer encUnary)).comp hg₀n
  have hsub := hlen.unary_sub' (.const 1)
  have hlast : ComputableInPolyTime (fun x : α × List Bool × List Bool =>
      ((g₀ (enc x.1).length).getLastD (.verifier, 0)).2) (encDecInput enc) encUnary :=
    (ComputableInPolyTime.listGetDWithInput hg₀n hsub (.verifier, 0)).snd'.of_enc_eq fun x =>
        congrArg encUnary <| by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]; rfl
  exact ((computableInPolyTime_unaryOdd hlen).ite
    (computableInPolyTime_appendMsgDec hlast hsub hmsg₀ hdec₀) hdec₀).of_enc_eq fun x => by
    simp only [truncDec, decide_eq_true_eq, Function.comp_apply]

private def gsC (g₁ : ℕ → GameShape) (n : ℕ) : ℕ := verifierMoves (g₁ n) + 1

private def gsW (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  transcriptLength (g₁ n) + (g₁ n).length + ρ₀ n + 1

private def gsR (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  72 * gsC g₁ n * gsW g₁ ρ₀ n

private def gsB (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  gsR g₁ ρ₀ n * gsW g₁ ρ₀ n

private def gsZ (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * (gsB g₁ ρ₀ n + 6 * gsC g₁ n * (gsB g₁ ρ₀ n + 1))

private def gsK (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : ℕ :=
  Emulation.threshold (gsC g₁ n) (gsB g₁ ρ₀ n)

private def gsRep (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : GameShape :=
  repeatShape (gsR g₁ ρ₀ n) (g₁ n) ++ [(.verifier, gsR g₁ ρ₀ n * ρ₀ n)]

private def gsAM (g₀ : ℕ → GameShape) (ρ₀ : ℕ → ℕ) (n : ℕ) : GameShape :=
  let g₁ := truncShape g₀
  let base := mergeProver (shape (gsB g₁ ρ₀ n) (gsZ g₁ ρ₀ n) (gsRep g₁ ρ₀ n))
  if (g₀ n).length % 2 = 1 then base ++ [(.verifier, 0)] else base

private def gsMsgRep (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool) (R : ℕ → ℕ)
    (a : α) (c' : List Bool) (j : ℕ) (p : List Bool) : List Bool :=
  repeatMsg (R (enc a).length) (g₁ (enc a).length)
    (fun i j' p' => msg₀ (a, BitString.listRow (ρ₀ (enc a).length) i c', j', p')) j p

private def gsDecRep (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (dec₁ : α × List Bool × List Bool → Bool) (R : ℕ → ℕ)
    (a : α) (c' : List Bool) (t : List Bool) : Bool :=
  repeatDec (R (enc a).length) (g₁ (enc a).length)
    (fun i t' => dec₁ (a, BitString.listRow (ρ₀ (enc a).length) i c', t')) t

private def gsReveal (enc : α ↪ List Bool) (g₁ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₁ : α × List Bool × List Bool → Bool) (R : ℕ → ℕ) (a : α) (w : List Bool) : Bool :=
  revealPayoff (gsMsgRep enc g₁ ρ₀ msg₀ R a) (gsDecRep enc g₁ ρ₀ dec₁ R a)
    (repeatShape (R (enc a).length) (g₁ (enc a).length))
    (transcriptLength (repeatShape (R (enc a).length) (g₁ (enc a).length))) w

private def gsVAM (enc : α ↪ List Bool) (g₀ : ℕ → GameShape) (ρ₀ : ℕ → ℕ)
    (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  check
    (gsB (truncShape g₀) ρ₀ (enc x.1).length)
    (gsZ (truncShape g₀) ρ₀ (enc x.1).length)
    (gsK (truncShape g₀) ρ₀ (enc x.1).length)
    (gsReveal enc (truncShape g₀) ρ₀ msg₀ (truncDec enc g₀ msg₀ dec₀)
      (gsR (truncShape g₀) ρ₀) x.1)
    (gsRep (truncShape g₀) ρ₀ (enc x.1).length)
    (gsR (truncShape g₀) ρ₀ (enc x.1).length * ρ₀ (enc x.1).length -
      gsR (truncShape g₀) ρ₀ (enc x.1).length)
    [] x.2

private theorem computableInPolyTime_gsC {g₁ : ℕ → GameShape}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape) :
    ComputableInPolyTime (gsC g₁) encUnary encUnary := by
  have := computableInPolyTime_verifierMoves hg₁; unfold gsC; fun_prop

private theorem computableInPolyTime_gsW {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsW g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_transcriptLength hg₁; unfold gsW; fun_prop

private theorem computableInPolyTime_gsR {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsR g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_gsC hg₁; have := computableInPolyTime_gsW hg₁ hρ
  unfold gsR; fun_prop

private theorem computableInPolyTime_gsB {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsB g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_gsR hg₁ hρ; have := computableInPolyTime_gsW hg₁ hρ
  unfold gsB; fun_prop

private theorem computableInPolyTime_gsZ {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsZ g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_gsC hg₁; have := computableInPolyTime_gsB hg₁ hρ
  unfold gsZ; fun_prop

private theorem computableInPolyTime_gsK {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsK g₁ ρ₀) encUnary encUnary := by
  have := computableInPolyTime_gsC hg₁; have := computableInPolyTime_gsB hg₁ hρ
  unfold gsK Emulation.threshold; fun_prop

private theorem computableInPolyTime_gsRep {g₁ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsRep g₁ ρ₀) encUnary encGameShape := by
  have := computableInPolyTime_gsR hg₁ hρ
  have := computableInPolyTime_repeatShape this hg₁
  unfold gsRep; fun_prop

private theorem computableInPolyTime_gsAM {g₀ : ℕ → GameShape} {ρ₀ : ℕ → ℕ}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary) :
    ComputableInPolyTime (gsAM g₀ ρ₀) encUnary encGameShape := by
  have hg₁ := computableInPolyTime_truncShape hgp₀
  have hbase := computableInPolyTime_mergeProver
    (computableInPolyTime_shape (computableInPolyTime_gsB hg₁ hρ)
      (computableInPolyTime_gsZ hg₁ hρ) (computableInPolyTime_gsRep hg₁ hρ))
  exact ((computableInPolyTime_unaryOdd (by fun_prop :
      ComputableInPolyTime (fun n => (g₀ n).length) encUnary encUnary)).ite
    (ComputableInPolyTime.listAppend' hbase (ComputableInPolyTime.const [(.verifier, 0)]))
    hbase).of_enc_eq fun n => by simp [gsAM]

private theorem computableInPolyTime_gsReveal {enc : α ↪ List Bool}
    {g₁ : ℕ → GameShape} {ρ₀ R : ℕ → ℕ}
    {msg₀ : α × List Bool × ℕ × List Bool → List Bool}
    {dec₁ : α × List Bool × List Bool → Bool} {q : α × List Bool → List Bool}
    (hg₁ : ComputableInPolyTime g₁ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hmsg₀ : ComputableInPolyTime msg₀ (encMsgInput enc) encBits)
    (hdec₁ : ComputableInPolyTime dec₁ (encDecInput enc) encBool)
    (hq : ComputableInPolyTime q (encPair enc encBits) encBits) :
    ComputableInPolyTime (fun x : α × List Bool => gsReveal enc g₁ ρ₀ msg₀ dec₁ R x.1 (q x))
      (encPair enc encBits) encBool := by
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encPair enc encBits) encUnary := (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  have haM : ComputableInPolyTime (fun y : α × List Bool × ℕ × List Bool => y.1)
      (encMsgInput enc) enc := .fst _ _
  have hnM := (ComputableInPolyTime.encoding_length enc).comp haM
  have hmsgRep : ComputableInPolyTime
      (fun y : α × List Bool × ℕ × List Bool => gsMsgRep enc g₁ ρ₀ msg₀ R y.1 y.2.1 y.2.2.1 y.2.2.2)
      (encMsgInput enc) encBits :=
    (computableInPolyTime_repeatMsg haM ((ComputableInPolyTime.snd _ _).fst')
      (hg₁.comp hnM) (hR.comp hnM) (hρ.comp hnM)
      ((ComputableInPolyTime.snd _ _).snd'.fst') ((ComputableInPolyTime.snd _ _).snd'.snd')
      hmsg₀).of_enc_eq fun _ => rfl
  have haD : ComputableInPolyTime (fun y : α × List Bool × List Bool => y.1)
      (encDecInput enc) enc := .fst _ _
  have hnD := (ComputableInPolyTime.encoding_length enc).comp haD
  have hdecRep : ComputableInPolyTime
      (fun y : α × List Bool × List Bool => gsDecRep enc g₁ ρ₀ dec₁ R y.1 y.2.1 y.2.2)
      (encDecInput enc) encBool :=
    (computableInPolyTime_repeatDec haD ((ComputableInPolyTime.snd _ _).fst')
      (hg₁.comp hnD) (hR.comp hnD) (hρ.comp hnD)
      ((ComputableInPolyTime.snd _ _).snd') hdec₁).of_enc_eq fun _ => rfl
  have hgrepx := computableInPolyTime_repeatShape (hR.comp hn) (hg₁.comp hn)
  exact computableInPolyTime_revealPayoff (.fst _ _) hgrepx
    (computableInPolyTime_transcriptLength hgrepx) hmsgRep hdecRep hq

private theorem computableInPolyTime_gsVAM {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {ρ₀ : ℕ → ℕ} {msg₀ : α × List Bool × ℕ × List Bool → List Bool}
    {dec₀ : α × List Bool × List Bool → Bool}
    (hgp₀ : ComputableInPolyTime g₀ encUnary encGameShape)
    (hρ : ComputableInPolyTime ρ₀ encUnary encUnary)
    (hmsg₀ : ComputableInPolyTime msg₀ (encMsgInput enc) encBits)
    (hdec₀ : ComputableInPolyTime dec₀ (encDecInput enc) encBool) :
    ComputableInPolyTime (gsVAM enc g₀ ρ₀ msg₀ dec₀) (encPair enc encBits) encBool := by
  have hg₁ := computableInPolyTime_truncShape hgp₀
  have hdec₁ := computableInPolyTime_truncDec hgp₀ hmsg₀ hdec₀
  have hR := computableInPolyTime_gsR hg₁ hρ
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encPair enc encBits) encUnary := (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  exact computableInPolyTime_check ((computableInPolyTime_gsB hg₁ hρ).comp hn)
    ((computableInPolyTime_gsZ hg₁ hρ).comp hn) ((computableInPolyTime_gsK hg₁ hρ).comp hn)
    ((computableInPolyTime_gsRep hg₁ hρ).comp hn)
    (fun {q} hq => computableInPolyTime_gsReveal hg₁ hρ hR hmsg₀ hdec₁ hq)
    (((hR.comp hn).unary_mul' (hρ.comp hn)).unary_sub' (hR.comp hn))
    (.const []) (.snd _ _)

private theorem truncShape_map_fst {g₀ : ℕ → GameShape} {k : ℕ → ℕ}
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (n : ℕ) :
    (truncShape g₀ n).map Prod.fst = GamePlayer.alternating .verifier (2 * (k n / 2)) := by
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  by_cases hodd : k n % 2 = 1
  · have hodd' : (g₀ n).length % 2 = 1 := by omega
    have halt : GamePlayer.alternating .verifier (k n) =
        GamePlayer.alternating .verifier (2 * (k n / 2)) ++ [.verifier] := by
      conv_lhs => rw [show k n = 2 * (k n / 2) + 1 by omega]
      exact GamePlayer.alternating_two_mul_add_one .verifier (k n / 2)
    simp only [truncShape, hodd', ite_true, List.map_take, hg₀ n, halt]
    rw [show (g₀ n).length - 1 = 2 * (k n / 2) by omega,
      List.take_left' (by simp [GamePlayer.length_alternating])]
  · have hodd' : ¬(g₀ n).length % 2 = 1 := by omega
    rw [truncShape, ite_eq_right hodd', hg₀ n]
    congr 1; omega

private theorem bestCount_truncDec {enc : α ↪ List Bool} {g₀ : ℕ → GameShape}
    {k ρ₀ : ℕ → ℕ} (msg₀ : α × List Bool × ℕ × List Bool → List Bool)
    (dec₀ : α × List Bool × List Bool → Bool)
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (a : α) :
    bestCount (fun (c : BitString (ρ₀ (enc a).length)) j p => msg₀ (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ₀ (enc a).length)) t =>
          truncDec enc g₀ msg₀ dec₀ (a, List.ofFn c, t)) (truncShape g₀ (enc a).length) =
      bestCount (fun (c : BitString (ρ₀ (enc a).length)) j p => msg₀ (a, List.ofFn c, j, p))
        (fun (c : BitString (ρ₀ (enc a).length)) t => dec₀ (a, List.ofFn c, t))
        (g₀ (enc a).length) := by
  set n := (enc a).length
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  by_cases hodd : (g₀ n).length % 2 = 1
  · have hne : g₀ n ≠ [] := by intro h; simp [h] at hodd
    have hlastMove : ((g₀ n).getLastD (.verifier, 0)).1 = .verifier := by
      rw [list_getLastD_map_fst _ _ hne, hg₀ n]
      conv_lhs => rw [show k n = 2 * (k n / 2) + 1 by omega]
      rw [GamePlayer.alternating_two_mul_add_one]
      simp
    have hpair : (g₀ n).getLastD (.verifier, 0) =
        (.verifier, ((g₀ n).getLastD (.verifier, 0)).2) := Prod.ext hlastMove rfl
    have hsplit : g₀ n = truncShape g₀ n ++ [(.verifier, ((g₀ n).getLastD (.verifier, 0)).2)] := by
      dsimp only [truncShape]; rw [ite_eq_left hodd, ← hpair]
      exact (list_take_append_getLastD (g₀ n) (.verifier, 0) hne).symm
    conv_rhs => rw [hsplit, bestCount_append_verifier]
    refine congrArg (fun f => bestCount _ f _) (funext₂ fun c t => ?_)
    dsimp only [truncDec]
    have hlt : (truncShape g₀ n).length = (g₀ n).length - 1 := by
      simp only [truncShape, hodd, ite_true, List.length_take]; omega
    rw [ite_eq_left hodd, BitString.listRow_zero, hlt]
  · simp only [truncShape, truncDec, n, hodd, ↓reduceIte]

private theorem gsAM_map_fst {g₀ : ℕ → GameShape} {k : ℕ → ℕ} (ρ₀ : ℕ → ℕ)
    (hg₀ : ∀ n, (g₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n)) (n : ℕ) :
    (gsAM g₀ ρ₀ n).map Prod.fst = GamePlayer.alternating .verifier (k n + 2) := by
  have hlen : (g₀ n).length = k n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg₀ n)
  have hbase : (mergeProver (shape (gsB (truncShape g₀) ρ₀ n) (gsZ (truncShape g₀) ρ₀ n)
      (gsRep (truncShape g₀) ρ₀ n))).map Prod.fst =
        GamePlayer.alternating .verifier (2 * (k n / 2) + 2) :=
    map_fst_mergeProver_emulation (gsB (truncShape g₀) ρ₀ n) (gsZ (truncShape g₀) ρ₀ n)
      (gsR (truncShape g₀) ρ₀ n * ρ₀ n) (k n / 2)
      (repeatShape (gsR (truncShape g₀) ρ₀ n) (truncShape g₀ n))
      (by simp [repeatShape, List.map_map, Function.comp_def, truncShape_map_fst hg₀ n])
  by_cases hodd : (g₀ n).length % 2 = 1
  · simp only [gsAM, hodd, ↓reduceIte, List.map_append, List.map_singleton, hbase]
    rw [show k n + 2 = 2 * (k n / 2 + 1) + 1 by omega, GamePlayer.alternating_two_mul_add_one,
      show 2 * (k n / 2 + 1) = 2 * (k n / 2) + 2 by omega]
  · simp only [gsAM, hodd, ↓reduceIte, hbase]
    congr 1
    omega

/-- **Goldwasser–Sipser for polynomially many rounds (`IP[k(n)] ⊆ AM[k(n) + 2]`)** without
round collapse: odd-length patterns drop their trailing verifier move into `dec`, while parallel
repetition of `R(n) = 72 * c(n) * W(n)` copies beats `μ ^ c(n)` uniformly for all `n`. -/
theorem IPPolyRounds_subset_AMPolyRounds {enc : α ↪ List Bool} (k : ℕ → ℕ) :
    IPPolyRounds enc k ⊆ AMPolyRounds enc (fun n => k n + 2) := by
  rintro A ⟨g₀, ρ₀, msg₀, dec₀, hg₀, hgp₀, hρp₀, hmsg₀, hdec₀, hA⟩
  refine ⟨gsAM g₀ ρ₀, gsVAM enc g₀ ρ₀ msg₀ dec₀, gsAM_map_fst ρ₀ hg₀,
    computableInPolyTime_gsAM hgp₀ hρp₀, computableInPolyTime_gsVAM hgp₀ hρp₀ hmsg₀ hdec₀, ?_⟩
  rw [isAMPolyGameVerifier_iff_value]
  intro a
  set g₁ := truncShape g₀; set dec₁ := truncDec enc g₀ msg₀ dec₀; set n := (enc a).length
  set R := gsR g₁ ρ₀ n; set B := gsB g₁ ρ₀ n; set Z := gsZ g₁ ρ₀ n
  set rep := gsRep g₁ ρ₀ n; set rev := gsReveal enc g₁ ρ₀ msg₀ dec₁ (gsR g₁ ρ₀) a
  have hvalAM : ∀ f : List Bool → ℚ, evalRat true (gsAM g₀ ρ₀ n) f =
      evalRat true (shape B Z rep) f := fun f => by
    dsimp only [gsAM]
    split_ifs
    · rw [show mergeProver (shape B Z rep) ++ [(.verifier, 0)] =
          mergeProver (shape B Z rep) ++ (.verifier, 0) :: [] from rfl,
        evalRat_insert_zero, List.append_nil, evalRat_mergeProver]
    · exact evalRat_mergeProver true _ _
  have hc_eq : verifierMoves rep = gsC g₁ n := by
    simp [rep, gsRep, gsC, verifierMoves, repeatShape, List.map_append, List.map_map,
      Function.comp_def]
  have hcpos : 0 < verifierMoves rep := by rw [hc_eq]; dsimp [gsC]; omega
  have hW_ge : gsC g₁ n ≤ gsW g₁ ρ₀ n := by
    have hvm : verifierMoves (g₁ n) ≤ (g₁ n).length := by
      simpa [verifierMoves, List.length_map] using
        List.count_le_length (a := GamePlayer.verifier) (l := (g₁ n).map Prod.fst)
    dsimp [gsC, gsW]; omega
  have hg_bits : verifierBits rep ≤ B := by
    dsimp only [rep, gsRep, B, gsB]
    rw [verifierBits_append, verifierBits_repeatShape, verifierBits_verifier,
      show verifierBits [] = 0 from rfl, Nat.add_zero, ← Nat.mul_add]
    have := verifierBits_le_transcriptLength (g₁ n)
    exact Nat.mul_le_mul_left _ (by dsimp [gsW]; omega)
  have hκ_le : R * ρ₀ n - R ≤ B :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by dsimp [gsB, gsW]; omega))
  set N₀ := bestCount (fun (c' : BitString (ρ₀ n)) j p => msg₀ (a, List.ofFn c', j, p))
    (fun (c' : BitString (ρ₀ n)) t => dec₁ (a, List.ofFn c', t)) (g₁ n)
  have hN_eq : countFrom rep rev [] = N₀ ^ R := by
    change countFrom (repeatShape R (g₁ n) ++ [(.verifier, R * ρ₀ n)])
      (revealPayoff (gsMsgRep enc g₁ ρ₀ msg₀ (gsR g₁ ρ₀) a)
        (gsDecRep enc g₁ ρ₀ dec₁ (gsR g₁ ρ₀) a)
        (repeatShape R (g₁ n)) (transcriptLength (repeatShape R (g₁ n)))) [] = _
    rw [countFrom_revealPayoff _ _ _ rfl _]
    exact bestCount_repeat R (ρ₀ n)
      (fun c' j p => msg₀ (a, c', j, p)) (fun c' t => dec₁ (a, c', t)) (g₁ n)
  have ⟨h1, h2⟩ := hA a
  rw [← bestCount_truncDec msg₀ dec₀ hg₀ a] at h1 h2
  dsimp only [gsVAM]
  simp only [hvalAM]
  rw [show gsK g₁ ρ₀ n = Emulation.threshold (verifierMoves rep) B by simp [gsK, hc_eq, B]]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · refine two_le_three_mul_value B Z rev rep hcpos (by simp [Z, gsZ, hc_eq, B])
      hg_bits (R * ρ₀ n - R) hκ_le ?_
    rw [hN_eq]
    refine two_pow_sub_le ?_
    calc 2 ^ R * 2 ^ (R * ρ₀ n) = (2 * 2 ^ ρ₀ n) ^ R := by rw [mul_pow, pow_mul']
      _ ≤ (3 * N₀) ^ R := Nat.pow_le_pow_left (h1 ha) _
      _ = 3 ^ R * N₀ ^ R := mul_pow _ _ _
  · refine three_mul_value_le_one B Z rev rep hcpos (R * ρ₀ n - R) hκ_le ?_
    rw [hN_eq]
    refine le_two_pow_sub ?_
    have hgap : 6 * (72 * verifierMoves rep ^ 2 * (B + 1) ^ 2) ^ verifierMoves rep * 2 ^ R ≤
        3 ^ R := hc_eq ▸ six_mul_pow_mul_two_pow_le_three_pow (by dsimp [gsC]; omega) hW_ge
    calc 6 * (72 * verifierMoves rep ^ 2 * (B + 1) ^ 2) ^ verifierMoves rep * N₀ ^ R * 2 ^ R
        = 6 * (72 * verifierMoves rep ^ 2 * (B + 1) ^ 2) ^ verifierMoves rep * 2 ^ R * N₀ ^ R := by
          ring
      _ ≤ 3 ^ R * N₀ ^ R := Nat.mul_le_mul_right _ hgap
      _ = (3 * N₀) ^ R := (mul_pow _ _ _).symm
      _ ≤ (2 ^ ρ₀ n) ^ R := Nat.pow_le_pow_left (h2 ha) _
      _ = 2 ^ (R * ρ₀ n) := by rw [← pow_mul, mul_comm]

end Cslib.Complexity
