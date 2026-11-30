/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Private-coin interactive games with a fixed pattern of moves

The interactive proofs with a constant number of rounds of
[Goldwasser and Sipser][GoldwasserSipser1986], in the form of `IP[k]` in
[Arora and Barak, Definition 8.6][AroraBarak09], built on the unified extensive-form bit-block
game model in `CslibFrontier.Computability.Complexity.Classes.GameShape`. A move is
`GamePlayer.verifier` (the verifier sends a message computed from its private coins) or
`GamePlayer.prover` (the prover sends a message). A polynomial shape
`List (GamePlayer × Polynomial ℕ)` evaluates to a `GameShape` at the length `n` of the encoded
instance (`Cslib.Complexity.GameShape.evalShape`).

The verifier is deterministic given its coins: a pair of polynomial-time functions, the message
`msg (a, c, j, p)` at its move number `j` after the transcript `p` with coins `c`, and the
decision `dec (a, c, t)` on the whole transcript `t`. The coins are `ρ(n)` bits and the prover
never sees them. A message is read as a string of the length of its move
(`Cslib.BitString.ofList`), so every verifier respects the shape.

The value of a game is counted via `Cslib.Complexity.GameShape.evalNat`: at a complete transcript
the payoff `Cslib.Complexity.IPGame.acceptedCoins` counts the coins that agree with every verifier
message of the transcript (`Cslib.Complexity.IPGame.agrees`) and accept it. For any deterministic
prover `P`, the number of accepted coins equals `Cslib.Complexity.GameShape.evalNatWithProver` on
`acceptedCoins` (`Cslib.Complexity.IPGame.card_filter_run_eq_evalNatWithProver`), so the generic
strategy-attainment theorems of `GameShape` yield `card_filter_run_le_bestCount`,
`exists_card_filter_run_eq_bestCount`, and `isIPGameVerifier_iff_provers` immediately.

A problem `A` is in `IPGameClass enc π` when some polynomial shape with move pattern `π`, some
polynomial `ρ` and some polynomial-time verifier accept at least two thirds of the coin strings on
members against an optimal prover, and at most one third on non-members. `IPk enc k` is the
alternating pattern of `k` moves, the verifier first. A public-coin verifier is a private-coin
verifier that sends its coins as its messages, so `AMGameClass enc π ⊆ IPGameClass enc π` and
`AM[k] ⊆ IP[k]`.

## Main definitions

* `Cslib.Complexity.IPGame.agrees`, `Cslib.Complexity.IPGame.run`,
  `Cslib.Complexity.IPGame.acceptedCoins`, `Cslib.Complexity.IPGame.bestCount`,
  `Cslib.Complexity.IPGame.countAt`.
* `Cslib.Complexity.IsIPGameVerifier`, `Cslib.Complexity.IPGameClass`, `Cslib.Complexity.IPk`:
  `IP[k]`.

## Main results

* `Cslib.Complexity.IPGame.card_filter_run_le_bestCount`,
  `Cslib.Complexity.IPGame.exists_card_filter_run_eq_bestCount`: the count is the maximum over
  deterministic provers.
* `Cslib.Complexity.IPGame.bestCount_append_verifier`: folding a trailing verifier move into the
  decision preserves `bestCount`.
* `Cslib.Complexity.IPGame.computableInPolyTime_agrees`: `agrees` on dynamic polynomial-time shapes
  is polynomial-time.
* `Cslib.Complexity.isIPGameVerifier_iff_provers`: the class in terms of provers.
* `Cslib.Complexity.AMGameClass_subset_IPGameClass`, `Cslib.Complexity.AMk_subset_IPk`: public
  coins are private coins.

Parallel repetition is in `CslibFrontier.Computability.Complexity.Classes.IP.Games.Repetition`.

## References

* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

namespace IPGame

/-! ### Verifiers with private coins -/

variable {C : Type}

/-- Whether the transcript `t` of the moves `g` agrees with the messages of the verifier `msg`,
where `j` moves with transcript `p` came before. Before the verifier's move number `j` it sends
`msg j p`, read as a string of the length of the move. -/
def agrees (msg : ℕ → List Bool → List Bool) : GameShape → ℕ → List Bool → List Bool → Bool
  | [], _, _, _ => true
  | (.verifier, n) :: g, j, p, t =>
    decide (t.take n = List.ofFn (BitString.ofList n (msg j p))) &&
      agrees msg g (j + 1) (p ++ t.take n) (t.drop n)
  | (.prover, n) :: g, j, p, t => agrees msg g (j + 1) (p ++ t.take n) (t.drop n)

/-- The run of a deterministic prover `P` against the verifier `msg`, from move `j` after the
transcript `p`. The prover sees the move number and the transcript so far. -/
def run (msg : ℕ → List Bool → List Bool) (P : ℕ → List Bool → List Bool) :
    GameShape → ℕ → List Bool → List Bool
  | [], _, _ => []
  | (.verifier, n) :: g, j, p =>
    List.ofFn (BitString.ofList n (msg j p)) ++
      run msg P g (j + 1) (p ++ List.ofFn (BitString.ofList n (msg j p)))
  | (.prover, n) :: g, j, p =>
    List.ofFn (BitString.ofList n (P j p)) ++
      run msg P g (j + 1) (p ++ List.ofFn (BitString.ofList n (P j p)))

/-- `agrees` on a transcript that starts with the message of a verifier move. -/
theorem agrees_verifier_ofFn (msg : ℕ → List Bool → List Bool) (n : ℕ)
    (g : GameShape) (j : ℕ) (p : List Bool) (m : Fin n → Bool) (t : List Bool) :
    agrees msg ((.verifier, n) :: g) j p (List.ofFn m ++ t) =
      (decide (m = BitString.ofList n (msg j p)) &&
        agrees msg g (j + 1) (p ++ List.ofFn m) t) := by
  simp only [agrees, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    List.ofFn_inj]

/-- `agrees` on a transcript that starts with the message of a prover move. -/
theorem agrees_prover_ofFn (msg : ℕ → List Bool → List Bool) (n : ℕ)
    (g : GameShape) (j : ℕ) (p : List Bool) (y : Fin n → Bool) (t : List Bool) :
    agrees msg ((.prover, n) :: g) j p (List.ofFn y ++ t) =
      agrees msg g (j + 1) (p ++ List.ofFn y) t := by
  simp only [agrees, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]

/-- `agrees` splits cleanly across concatenated shapes when the prefix transcript matches the
prefix shape length. -/
theorem agrees_append (msg : ℕ → List Bool → List Bool) (g h : GameShape)
    (j : ℕ) (p t u : List Bool) (ht : t.length = transcriptLength g) :
    agrees msg (g ++ h) j p (t ++ u) =
      (agrees msg g j p t && agrees msg h (j + g.length) (p ++ t) u) := by
  induction g generalizing j p t with
  | nil =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa [transcriptLength] using ht)
    simp [agrees]
  | cons x g ih =>
    obtain ⟨v, n⟩ := x
    simp only [transcriptLength, List.map_cons, List.sum_cons] at ht
    have htake : (t ++ u).take n = t.take n := List.take_append_of_le_length (by omega)
    have hdrop : (t ++ u).drop n = t.drop n ++ u := List.drop_append_of_le_length (by omega)
    have hsub : (t.drop n).length = transcriptLength g := by
      simp [List.length_drop, transcriptLength, ht]
    have htd : t.take n ++ t.drop n = t := List.take_append_drop n t
    have ih' := ih (j + 1) (p ++ t.take n) (t.drop n) hsub
    rw [show j + 1 + g.length = j + (g.length + 1) by omega,
      List.append_assoc, htd] at ih'
    cases v <;> simp only [List.cons_append, agrees, htake, hdrop, ih', List.length_cons,
      Bool.and_assoc]

/-- Splitting a count of coins by the first message of the verifier. -/
private theorem card_filter_verifier (msg : C → ℕ → List Bool → List Bool) (n : ℕ) (j : ℕ)
    (p : List Bool) (S : Finset C) (F : C → List Bool → Bool) :
    #(S.filter fun c => F c (List.ofFn (BitString.ofList n (msg c j p))) = true) =
      ∑ m : Fin n → Bool, #((S.filter fun c => BitString.ofList n (msg c j p) = m).filter
        fun c => F c (List.ofFn m) = true) := by
  rw [card_eq_sum_card_fiberwise (f := fun c => BitString.ofList n (msg c j p))
    (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun m _ => congrArg Finset.card ?_
  simp only [filter_filter]
  exact filter_congr fun c _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h2 ▸ h1⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ h2, h1⟩⟩

/-- The count of the coins agreeing with a transcript that starts with a verifier message `m`. -/
private theorem card_filter_agrees_verifier (msg : C → ℕ → List Bool → List Bool) (n : ℕ)
    (g : GameShape) (j : ℕ) (p : List Bool) (S : Finset C) (D : C → List Bool → Bool)
    (m : Fin n → Bool) (t : List Bool) :
    #(S.filter fun c => (agrees (msg c) ((.verifier, n) :: g) j p (List.ofFn m ++ t) &&
        D c (List.ofFn m ++ t)) = true) =
      #((S.filter fun c => BitString.ofList n (msg c j p) = m).filter fun c =>
        (agrees (msg c) g (j + 1) (p ++ List.ofFn m) t && D c (List.ofFn m ++ t)) = true) := by
  rw [filter_filter]
  refine congrArg Finset.card (filter_congr fun c _ => ?_)
  rw [agrees_verifier_ofFn, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq, eq_comm]

/-- The count of the coins agreeing with a transcript that starts with a prover message `y`. -/
private theorem card_filter_agrees_prover (msg : C → ℕ → List Bool → List Bool) (n : ℕ)
    (g : GameShape) (j : ℕ) (p : List Bool) (S : Finset C) (D : C → List Bool → Bool)
    (y : Fin n → Bool) (t : List Bool) :
    #(S.filter fun c => (agrees (msg c) ((.prover, n) :: g) j p (List.ofFn y ++ t) &&
        D c (List.ofFn y ++ t)) = true) =
      #(S.filter fun c =>
        (agrees (msg c) g (j + 1) (p ++ List.ofFn y) t && D c (List.ofFn y ++ t)) = true) := by
  congr 1
  exact filter_congr fun c _ => by rw [agrees_prover_ofFn]

/-- Running a deterministic prover `P` on private-coin verifier `msg` accepts exactly
`GameShape.evalNatWithProver P` on the agreeing-coin count payoff. -/
theorem card_filter_run_eq_evalNatWithProver (msg : C → ℕ → List Bool → List Bool)
    (P : ℕ → List Bool → List Bool) (g : GameShape) (j : ℕ) (p : List Bool) (S : Finset C)
    (D : C → List Bool → Bool) :
    #(S.filter fun c => D c (run (msg c) P g j p) = true) =
      evalNatWithProver P g j p fun t =>
        #(S.filter fun c => (agrees (msg c) g j p t && D c t) = true) := by
  induction g generalizing j p S D with
  | nil => rfl
  | cons x g ih =>
    obtain ⟨_ | _, n⟩ := x
    · refine (card_filter_verifier msg n j p S
        (fun c u => D c (u ++ run (msg c) P g (j + 1) (p ++ u)))).trans ?_
      simp only [evalNatWithProver, evalWithProver]
      refine sum_congr rfl fun m _ => ?_
      rw [ih (j + 1) (p ++ List.ofFn m) _ (fun c t => D c (List.ofFn m ++ t))]
      exact congrArg (evalNatWithProver P g (j + 1) (p ++ List.ofFn m))
        (funext fun t => (card_filter_agrees_verifier msg n g j p S D m t).symm)
    · set y := BitString.ofList n (P j p)
      change #(S.filter fun c =>
          D c (List.ofFn y ++ run (msg c) P g (j + 1) (p ++ List.ofFn y)) = true) =
        evalNatWithProver P g (j + 1) (p ++ List.ofFn y) fun t =>
          #(S.filter fun c =>
            (agrees (msg c) ((.prover, n) :: g) j p (List.ofFn y ++ t) &&
              D c (List.ofFn y ++ t)) = true)
      rw [ih (j + 1) (p ++ List.ofFn y) S (fun c t => D c (List.ofFn y ++ t))]
      exact congrArg (evalNatWithProver P g (j + 1) (p ++ List.ofFn y))
        (funext fun t => (card_filter_agrees_prover msg n g j p S D y t).symm)

/-- **The count bounds every prover**, from move `j` after the transcript `p`, for the coins in
`S`. -/
theorem card_filter_run_le (msg : C → ℕ → List Bool → List Bool) (P : ℕ → List Bool → List Bool)
    (g : GameShape) (j : ℕ) (p : List Bool) (S : Finset C) (D : C → List Bool → Bool) :
    #(S.filter fun c => D c (run (msg c) P g j p) = true) ≤
      evalNat g fun t => #(S.filter fun c => (agrees (msg c) g j p t && D c t) = true) := by
  rw [card_filter_run_eq_evalNatWithProver]
  exact evalNatWithProver_le P g j p _

/-- **Some prover attains the count**, from move `j` after the transcript `p`, for the coins in
`S`. -/
theorem exists_card_filter_run_eq (msg : C → ℕ → List Bool → List Bool)
    (g : GameShape) (j : ℕ) (p : List Bool) (S : Finset C) (D : C → List Bool → Bool) :
    ∃ P : ℕ → List Bool → List Bool, #(S.filter fun c => D c (run (msg c) P g j p) = true) =
      evalNat g fun t => #(S.filter fun c => (agrees (msg c) g j p t && D c t) = true) := by
  obtain ⟨P, hP⟩ := exists_evalNatWithProver_eq g j p fun t =>
    #(S.filter fun c => (agrees (msg c) g j p t && D c t) = true)
  exact ⟨P, (card_filter_run_eq_evalNatWithProver msg P g j p S D).trans hP⟩

/-! ### Accepted coins -/

/-- The coins that agree with the transcript `t` of the moves `g` and accept it. -/
def acceptedCoins {ρ : ℕ} (msg : BitString ρ → ℕ → List Bool → List Bool)
    (dec : BitString ρ → List Bool → Bool) (g : GameShape) (t : List Bool) : ℕ :=
  #(univ.filter fun c => (agrees (msg c) g 0 [] t && dec c t) = true)

/-- The number of coins accepted against an optimal prover. -/
def bestCount {ρ : ℕ} (msg : BitString ρ → ℕ → List Bool → List Bool)
    (dec : BitString ρ → List Bool → Bool) (g : GameShape) : ℕ :=
  evalNat g (acceptedCoins msg dec g)

/-- **The count bounds every prover**: against every deterministic prover `P`, at most
`bestCount msg dec g` coins accept. -/
theorem card_filter_run_le_bestCount {ρ : ℕ} (msg : BitString ρ → ℕ → List Bool → List Bool)
    (dec : BitString ρ → List Bool → Bool) (g : GameShape)
    (P : ℕ → List Bool → List Bool) :
    #(univ.filter fun c => dec c (run (msg c) P g 0 []) = true) ≤ bestCount msg dec g :=
  card_filter_run_le msg P g 0 [] univ dec

/-- **Some prover attains the count**: some deterministic prover makes exactly
`bestCount msg dec g` coins accept. -/
theorem exists_card_filter_run_eq_bestCount {ρ : ℕ}
    (msg : BitString ρ → ℕ → List Bool → List Bool) (dec : BitString ρ → List Bool → Bool)
    (g : GameShape) :
    ∃ P : ℕ → List Bool → List Bool,
      #(univ.filter fun c => dec c (run (msg c) P g 0 []) = true) = bestCount msg dec g :=
  exists_card_filter_run_eq msg g 0 [] univ dec

/-- The count of a verifier that reads its coins as a list does not depend on how the number of
coins is written. -/
theorem bestCount_ofFn_congr {K K' : ℕ} (hK : K = K') (msg : List Bool → ℕ → List Bool → List Bool)
    (dec : List Bool → List Bool → Bool) (g : GameShape) :
    bestCount (ρ := K) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g =
      bestCount (ρ := K') (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g := by
  subst hK
  rfl

/-- Dropping a trailing verifier move by folding its message directly into the verifier's final
decision preserves `bestCount`. -/
theorem bestCount_append_verifier {ρ : ℕ} (msg : BitString ρ → ℕ → List Bool → List Bool)
    (dec : BitString ρ → List Bool → Bool) (g : GameShape) (L : ℕ) :
    bestCount msg dec (g ++ [(.verifier, L)]) =
      bestCount msg
        (fun c t => dec c (t ++ List.ofFn (BitString.ofList L (msg c g.length t)))) g := by
  unfold bestCount
  rw [evalNat_append]
  refine evalNat_congr_of_length g fun t ht => ?_
  rw [evalNat_verifier]
  simp only [evalNat_nil, acceptedCoins]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : BitString ρ =>
      BitString.ofList L (msg c g.length t)) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext c
  have hag := agrees_append (msg c) g [(.verifier, L)] 0 [] t (List.ofFn m) ht
  have hm_len : (List.ofFn m).length ≤ L := by simp
  simp only [List.nil_append, zero_add, agrees, List.take_of_length_le hm_len,
    Bool.and_true, List.ofFn_inj, eq_comm (a := m)] at hag
  simp only [List.append_nil, mem_filter, mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq, hag]
  exact ⟨fun ⟨⟨hg, hm⟩, hd⟩ => ⟨⟨hg, hm ▸ hd⟩, hm⟩,
    fun ⟨⟨hg, hd⟩, hm⟩ => ⟨⟨hg, hm⟩, hm.symm ▸ hd⟩⟩

end IPGame

open IPGame

/-- The count of a private-coin game verifier on the instance `a`: the number of coin strings of
`ρ(n)` bits that an optimal prover makes accept, where `n` is the length of the encoded instance.
The verifier sends `msg (a, c, j, p)` at its move `j` after the transcript `p`, with coins `c`,
and finally accepts the transcript `t` when `dec (a, c, t)`. -/
def IPGame.countAt (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ)) (ρ : Polynomial ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool)
    (a : α) : ℕ :=
  bestCount (fun c j p => msg (a, List.ofFn c, j, p)) (fun c t => dec (a, List.ofFn c, t))
    (evalShape G (enc a).length) (ρ := ρ.eval (enc a).length)

/-- `(msg, dec)` is a private-coin game verifier for `A` with the polynomial shape `G` and
`ρ(n)` coins: on a member an optimal prover is accepted on at least two thirds of the coin
strings, and on a non-member on at most one third of them, whatever the prover does. -/
def IsIPGameVerifier (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (ρ : Polynomial ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ ρ.eval (enc a).length ≤ 3 * IPGame.countAt enc G ρ msg dec a) ∧
    (a ∉ A → 3 * IPGame.countAt enc G ρ msg dec a ≤ 2 ^ ρ.eval (enc a).length)

/-- The input of a verifier's message function: the instance, the coins, the move number in unary
and the transcript so far, nested to the right. The instance is encoded with `enc`, the coins and
the transcript as raw bits. -/
abbrev IPGame.encMsgInput (enc : α ↪ List Bool) : α × List Bool × ℕ × List Bool ↪ List Bool :=
  encPair enc (encPair encBits (encPair encUnary encBits))

/-- The input of a verifier's decision: the instance, the coins and the whole transcript, nested to
the right. The instance is encoded with `enc`, the coins and the transcript as raw bits. -/
abbrev IPGame.encDecInput (enc : α ↪ List Bool) : α × List Bool × List Bool ↪ List Bool :=
  encPair enc (encPair encBits encBits)

/-- The problems with polynomial-time private-coin game verifiers whose moves follow the pattern
`π`, with polynomially many coins and polynomially long messages, with respect to the encoding
`enc` of instances [Goldwasser and Sipser][GoldwasserSipser1986]. -/
def IPGameClass (enc : α ↪ List Bool) (π : List GamePlayer) : Set (Set α) :=
  {A | ∃ (G : List (GamePlayer × Polynomial ℕ)) (ρ : Polynomial ℕ)
    (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool),
    G.map Prod.fst = π ∧
      ComputableInPolyTime msg (IPGame.encMsgInput enc) encBits ∧
      ComputableInPolyTime dec (IPGame.encDecInput enc) encBool ∧
      IsIPGameVerifier enc G ρ msg dec A}

/-- `IP[k]`: `k` alternating moves, the verifier first. -/
def IPk (enc : α ↪ List Bool) (k : ℕ) : Set (Set α) :=
  IPGameClass enc (GamePlayer.alternating .verifier k)

/-- **Private-coin game verifiers in terms of provers**: on a member some deterministic prover is
accepted on at least two thirds of the coin strings, and on a non-member every deterministic
prover is accepted on at most one third of them. -/
theorem isIPGameVerifier_iff_provers {enc : α ↪ List Bool}
    {G : List (GamePlayer × Polynomial ℕ)} {ρ : Polynomial ℕ}
    {msg : α × List Bool × ℕ × List Bool → List Bool}
    {dec : α × List Bool × List Bool → Bool} {A : Set α} :
    IsIPGameVerifier enc G ρ msg dec A ↔ ∀ a,
      (a ∈ A → ∃ P : ℕ → List Bool → List Bool, 2 * 2 ^ ρ.eval (enc a).length ≤
        3 * #(univ.filter fun c : BitString (ρ.eval (enc a).length) => dec (a, List.ofFn c,
          run (fun j p => msg (a, List.ofFn c, j, p)) P (evalShape G (enc a).length) 0 []) =
            true)) ∧
      (a ∉ A → ∀ P : ℕ → List Bool → List Bool,
        3 * #(univ.filter fun c : BitString (ρ.eval (enc a).length) => dec (a, List.ofFn c,
          run (fun j p => msg (a, List.ofFn c, j, p)) P (evalShape G (enc a).length) 0 []) =
            true) ≤ 2 ^ ρ.eval (enc a).length) := by
  dsimp only [IsIPGameVerifier, countAt]
  refine forall_congr' fun a => ?_
  obtain ⟨P₀, hP₀⟩ := exists_card_filter_run_eq_bestCount (ρ := ρ.eval (enc a).length)
    (fun c j p => msg (a, List.ofFn c, j, p)) (fun c t => dec (a, List.ofFn c, t))
    (evalShape G (enc a).length)
  have hle (P : ℕ → List Bool → List Bool) := card_filter_run_le_bestCount
    (ρ := ρ.eval (enc a).length)
    (fun c j p => msg (a, List.ofFn c, j, p)) (fun c t => dec (a, List.ofFn c, t))
    (evalShape G (enc a).length) P
  refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · exact ⟨fun h => ⟨P₀, hP₀ ▸ h⟩, fun ⟨P, hP⟩ => hP.trans (Nat.mul_le_mul_left 3 (hle P))⟩
  · exact ⟨fun h P => (Nat.mul_le_mul_left 3 (hle P)).trans h, fun h => hP₀ ▸ h P₀⟩

/-! ### Dynamic polynomial-time `agrees` -/

namespace IPGame

private structure AgreesState where
  j : ℕ
  p : List Bool
  t : List Bool
  ok : Bool
  deriving Repr, DecidableEq

private enc_structure encAgreesState : AgreesState where
  j : encUnary, p : encBits, t : encBits, ok : encBool

private def agreesStep (msg : α × List Bool × ℕ × List Bool → List Bool)
    (par : α × List Bool) (st : AgreesState) (x : GamePlayer × ℕ) : AgreesState :=
  let {j, p, t, ok} := st
  let ok' := ok && match x.1 with
    | .verifier => decide (t.take x.2 = BitString.listRow x.2 0 (msg (par.1, par.2, j, p)))
    | .prover => true
  { j := j + 1, p := p ++ t.take x.2, t := t.drop x.2, ok := ok' }

private theorem foldl_agreesStep (msg : α × List Bool × ℕ × List Bool → List Bool)
    (a : α) (c : List Bool) (g : GameShape) (j : ℕ) (p t : List Bool) (ok : Bool) :
    (g.foldl (agreesStep msg (a, c)) { j := j, p := p, t := t, ok := ok }).ok =
      (ok && agrees (fun j' p' => msg (a, c, j', p')) g j p t) := by
  fun_induction agrees (fun j' p' => msg (a, c, j', p')) g j p t generalizing ok <;>
    simp only [List.foldl_nil, List.foldl_cons, agreesStep, BitString.listRow_zero, Bool.and_assoc,
      Bool.and_true, *]

/-- `agrees` on a dynamic polynomial-time shape `g` is polynomial-time. -/
theorem computableInPolyTime_agrees {γ : Type} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {a : γ → α} {c : γ → List Bool} {g : γ → GameShape} {j₀ : γ → ℕ}
    {p₀ t₀ : γ → List Bool}
    {msg : α × List Bool × ℕ × List Bool → List Bool}
    (ha : ComputableInPolyTime a encIn enc)
    (hc : ComputableInPolyTime c encIn encBits)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hj₀ : ComputableInPolyTime j₀ encIn encUnary)
    (hp₀ : ComputableInPolyTime p₀ encIn encBits)
    (ht₀ : ComputableInPolyTime t₀ encIn encBits)
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits) :
    ComputableInPolyTime
      (fun x => agrees (fun j p => msg (a x, c x, j, p)) (g x) (j₀ x) (p₀ x) (t₀ x))
      encIn encBool := by
  let encAg : (((α × List Bool) × AgreesState) × (GamePlayer × ℕ)) ↪ List Bool :=
    encPair (encPair (encPair enc encBits) encAgreesState) (encPair encGamePlayer encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((α × List Bool) × AgreesState) × (GamePlayer × ℕ) => agreesStep msg q.1.1 q.1.2 q.2)
      encAg encAgreesState := by
    have hst : ComputableInPolyTime (fun q : ((α × List Bool) × AgreesState) × (GamePlayer × ℕ) =>
        q.1.2) encAg encAgreesState := (ComputableInPolyTime.fst _ _).snd'
    have hj' := encAgreesState_j_polyTime hst
    have hp' := encAgreesState_p_polyTime hst
    have ht' := encAgreesState_t_polyTime hst
    have hn' : ComputableInPolyTime (fun q : ((α × List Bool) × AgreesState) × (GamePlayer × ℕ) =>
        q.2.2) encAg encUnary := (ComputableInPolyTime.snd _ _).snd'
    have htake := ht'.bitsTakeWithInput hn'
    have hmsg' := hmsg.comp ((ComputableInPolyTime.fst _ _).fst'.fst'.prod
      ((ComputableInPolyTime.fst _ _).fst'.snd'.prod (hj'.prod hp')))
    have hcheck := GamePlayer.computableInPolyTime_cases
      (m := fun q : ((α × List Bool) × AgreesState) × (GamePlayer × ℕ) => q.2.1)
      (f := fun q m => match m with
        | .verifier => decide (q.1.2.t.take q.2.2 =
            BitString.listRow q.2.2 0 (msg (q.1.1.1, q.1.1.2, q.1.2.j, q.1.2.p)))
        | .prover => true)
      (ComputableInPolyTime.snd _ _).fst'
      (htake.decide_eq' (hn'.bitsRowWithInput (.const 0) hmsg')) (.const true)
    exact (encAgreesState_mk_polyTime (hj'.unary_add' (.const 1)) (hp'.bitsAppend htake)
      (ht'.bitsDropWithInput hn') ((encAgreesState_ok_polyTime hst).bool_and' hcheck)).of_enc_eq
      fun _ => rfl
  have hbound : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * ((encUnary (j₀ x)).length + (encGameShape (g x)).length) +
        4 * ((encBits (p₀ x)).length + (encBits (t₀ x)).length) + 6) :=
    (((PolyBounded.const 2).mul (hj₀.polyBounded_length.add hg.polyBounded_length)).add
      ((PolyBounded.const 4).mul (hp₀.polyBounded_length.add ht₀.polyBounded_length))).add
        (.const 6)
  have hspec := ComputableInPolyTime.foldlWith_spec
    (encP := encPair enc encBits) (encB := encAgreesState)
    (encA := encPair encGamePlayer encUnary) (encL := encGameShape)
    (par := fun x => (a x, c x)) (list := g)
    (init := fun x => { j := j₀ x, p := p₀ x, t := t₀ x, ok := true }) (step := agreesStep msg)
    (ha.prod hc) hg (by fun_prop) hstep
    (fun x pre st => st.j = j₀ x + pre.length ∧
      st.p.length + st.t.length ≤ (p₀ x).length + (t₀ x).length)
    (fun _ => ⟨rfl, le_rfl⟩)
    (fun _ _ ⟨j, p, t, ok⟩ _ _ ⟨hj', hlen'⟩ => by
      simp only [agreesStep, List.length_append, List.length_singleton, List.length_take,
        List.length_drop] at hj' hlen' ⊢
      exact ⟨by omega, by omega⟩)
    hbound
    (fun x pre st hpre ⟨hj', hlen'⟩ => by
      have hpfx : pre.length ≤ (encGameShape (g x)).length :=
        hpre.length_le.trans
          (SizedListEncoding.length_le (encA := encPair encGamePlayer encUnary)
            (encL := encGameShape) _)
      simp only [encAgreesState_apply, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply, encBool_apply, List.length_singleton]
      omega)
  exact ((show ComputableInPolyTime (fun st : AgreesState => st.ok) encAgreesState encBool by
    fun_prop).comp hspec.1).of_enc_eq fun x => by
    simp only [Function.comp_apply, foldl_agreesStep, Bool.true_and]

/-! ### Public coins are private coins -/

/-- Whether the coins `w` agree with the verifier's messages in the transcript `t` of `g`: at each
verifier move the next bits of `w` are the verifier's message, and at each prover move the next
bits of `w` are skipped. -/
def matchVerifier : GameShape → List Bool → List Bool → Bool
  | [], _, _ => true
  | (.verifier, n) :: g, w, t =>
    decide (t.take n = List.ofFn (BitString.ofList n w)) && matchVerifier g (w.drop n) (t.drop n)
  | (.prover, n) :: g, w, t => matchVerifier g (w.drop n) (t.drop n)

/-- The verifier that sends its coins as its messages agrees with a transcript exactly when its
coins agree with the verifier messages. -/
theorem agrees_reveal (g : GameShape) (j : ℕ) (p w t : List Bool)
    (ht : t.length = transcriptLength g) :
    agrees (fun _ q => w.drop q.length) g j p t = matchVerifier g (w.drop p.length) t := by
  induction g generalizing j p t with
  | nil => rfl
  | cons x g ih =>
    simp only [transcriptLength, List.map_cons, List.sum_cons] at ht
    have hlen : (t.take x.2).length = x.2 := List.length_take_of_le (by omega)
    obtain ⟨_ | _, n⟩ := x <;>
      simp only [agrees, matchVerifier, List.length_append, hlen, List.drop_drop,
        ih (j + 1) (p ++ t.take n) (t.drop n) (by simp [transcriptLength]; omega)]

/-- Exactly `2 ^ proverBits g` coin strings agree with the verifier's messages in a transcript:
verifier bits are determined, prover bits are free. -/
theorem card_filter_matchVerifier (g : GameShape) (t : List Bool)
    (ht : t.length = transcriptLength g) :
    #(univ.filter fun w : BitString (transcriptLength g) =>
      matchVerifier g (List.ofFn w) t = true) = 2 ^ proverBits g := by
  induction g generalizing t with
  | nil => rfl
  | cons x g ih =>
    change t.length = x.2 + transcriptLength g at ht
    obtain ⟨_ | _, n⟩ := x
    · have hlen : (t.take n).length = n := List.length_take_of_le (by omega)
      change #(univ.filter fun w : Fin (n + transcriptLength g) → Bool =>
        matchVerifier ((.verifier, n) :: g) (List.ofFn w) t = true) = 2 ^ proverBits g
      have hw (w : Fin (n + transcriptLength g) → Bool) :
          matchVerifier ((.verifier, n) :: g) (List.ofFn w) t =
            (decide (t.take n = List.ofFn (BitString.ofList n ((List.ofFn w).take n))) &&
              matchVerifier g ((List.ofFn w).drop n) (t.drop n)) := by
        simp only [matchVerifier, BitString.ofList_take]
      simp only [hw]
      rw [BitString.card_filter_ofFn_add n (transcriptLength g) fun u v =>
        (decide (t.take n = List.ofFn (BitString.ofList n u)) &&
          matchVerifier g v (t.drop n)) = true]
      simp only [BitString.ofList_ofFn]
      rw [Finset.sum_eq_single (BitString.ofList n (t.take n))]
      · simp only [BitString.ofFn_ofList hlen, decide_true, Bool.true_and]
        exact ih (t.drop n) (by rw [List.length_drop]; omega)
      · intro u _ hu
        rw [card_eq_zero, filter_eq_empty_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        exact fun _ _ h => absurd (by rw [h, BitString.ofList_ofFn]) hu
      · exact fun h => absurd (mem_univ _) h
    · change #(univ.filter fun w : Fin (n + transcriptLength g) → Bool =>
        matchVerifier g ((List.ofFn w).drop n) (t.drop n) = true) = 2 ^ (n + proverBits g)
      rw [BitString.card_filter_ofFn_add n (transcriptLength g) fun _ v =>
        matchVerifier g v (t.drop n) = true]
      simp only [ih (t.drop n) (by rw [List.length_drop]; omega), sum_const, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, pow_add]

/-- The coins accepting a transcript of the verifier that sends its coins as verifier messages
and then runs the public-coin verifier `V`. -/
theorem acceptedCoins_reveal (g : GameShape) (V : List Bool → Bool) {K : ℕ}
    (hK : K = transcriptLength g) (t : List Bool) (ht : t.length = transcriptLength g) :
    acceptedCoins (ρ := K) (fun c _ q => (List.ofFn c).drop q.length) (fun _ t => V t) g t =
      2 ^ proverBits g * (V t).toNat := by
  subst hK
  simp only [acceptedCoins, agrees_reveal g 0 [] _ t ht, List.length_nil, List.drop_zero]
  cases V t <;> simp [card_filter_matchVerifier g t ht]

/-- The count of the verifier that sends its coins as verifier messages is `2 ^ proverBits g`
times the public-coin count. -/
theorem bestCount_reveal (g : GameShape) (V : List Bool → Bool) {K : ℕ}
    (hK : K = transcriptLength g) :
    bestCount (ρ := K) (fun c _ q => (List.ofFn c).drop q.length) (fun _ t => V t) g =
      2 ^ proverBits g * evalNat g fun t => (V t).toNat := by
  unfold bestCount
  rw [evalNat_congr_of_length g fun t ht => acceptedCoins_reveal g V hK t ht]
  exact evalNat_mul g _ _

end IPGame

/-- **Public coins are private coins**: a public-coin game verifier gives a private-coin game
verifier with the same pattern of moves, which sends its coins as verifier messages. -/
theorem AMGameClass_subset_IPGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    AMGameClass enc π ⊆ IPGameClass enc π := by
  rintro A ⟨G, V, hG, hV, hA⟩
  refine ⟨G, transcriptLengthPoly G,
    fun x => x.2.1.drop x.2.2.2.length, fun x => V (x.1, x.2.2), hG, ?_, ?_, fun a => ?_⟩
  · fun_prop
  · fun_prop
  · set n := (enc a).length
    have hK := (transcriptLength_evalShape G n).symm
    rw [IPGame.countAt, bestCount_reveal _ (fun t => V (a, t)) hK, hK,
      transcriptLength_eq_verifierBits_add_proverBits, pow_add]
    obtain ⟨h1, h2⟩ := hA a
    set M := 2 ^ proverBits (evalShape G n)
    exact ⟨fun ha => by linarith [Nat.mul_le_mul_right M (h1 ha)],
      fun ha => by linarith [Nat.mul_le_mul_right M (h2 ha)]⟩

/-- **`AM[k] ⊆ IP[k]`**. -/
theorem AMk_subset_IPk {enc : α ↪ List Bool} (k : ℕ) : AMk enc k ⊆ IPk enc k :=
  AMGameClass_subset_IPGameClass _

end Cslib.Complexity
