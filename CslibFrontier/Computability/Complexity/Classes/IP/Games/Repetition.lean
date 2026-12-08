/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP.Games

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Parallel repetition of private-coin games

The `t`-fold parallel repetition `Cslib.Complexity.GameShape.repeatShape t g` of a private-coin
game shape `g` plays `t` copies of `g` at once: every move sends the `t` copies' messages
concatenated, and copy `i` of a transcript is read with `Cslib.Complexity.GameShape.copyTranscript`.
The repeated verifier (`Cslib.Complexity.IPGame.repeatMsg`, `Cslib.Complexity.IPGame.repeatDec`)
gives copy `i` row `i` of its coins, sends at every move the messages of all copies on their own
parts of the transcript, and accepts when all copies accept.

The prover may coordinate the copies, but this does not help it: against an optimal prover the
repeated verifier accepts exactly `bestCount ^ t` of its `t * ρ` coin strings
(`Cslib.Complexity.IPGame.bestCount_repeat`), obtained directly from
`Cslib.Complexity.GameShape.evalNat_repeatShape_prod`. So with `T(n)` copies a verifier of
`IPGameClass enc π` with yes/no thresholds `2 / 3` and `1 / 3` becomes a polynomial-time verifier
of the same pattern with thresholds `(2 / 3) ^ T(n)` and `(1 / 3) ^ T(n)`, a gap of `2 ^ T(n)`
(`Cslib.Complexity.IPGameClass.exists_repeat`). This is the gap amplification that precedes the
emulation of private coins by public coins [Goldwasser and Sipser][GoldwasserSipser1986],
[Arora and Barak, Section 8.2][AroraBarak09].

## Main definitions

* `Cslib.Complexity.IPGame.repeatMsg`, `Cslib.Complexity.IPGame.repeatDec`: the repeated verifier.
* `Cslib.Complexity.IPGame.repeatVerifierMsg`, `Cslib.Complexity.IPGame.repeatVerifierDec`:
  `T(n)` copies of a polynomial-time verifier.

## Main results

* `Cslib.Complexity.IPGame.agrees_repeatMsg`: the repeated verifier agrees with a transcript
  exactly when every copy agrees with its part.
* `Cslib.Complexity.IPGame.bestCount_repeat`, `Cslib.Complexity.IPGame.countAt_repeat`: **parallel
  repetition of private-coin games is multiplicative**.
* `Cslib.Complexity.IPGame.computableInPolyTime_repeatMsg`,
  `Cslib.Complexity.IPGame.computableInPolyTime_repeatDec`,
  `Cslib.Complexity.IPGame.computableInPolyTime_repeatVerifierMsg`,
  `Cslib.Complexity.IPGame.computableInPolyTime_repeatVerifierDec`: the repetition runs in
  polynomial time for dynamic and polynomial shapes.
* `Cslib.Complexity.IPGameClass.exists_repeat`: gap amplification.

## References

* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

namespace IPGame

/-! ### The repeated verifier -/

/-- The messages of `t` parallel copies of a verifier of shape `g` at move `j` after the transcript
`p`: copy `i` sends `msg i j` on its own part of `p`, read as a string of the length of move `j`,
and the messages of the copies are concatenated. -/
def repeatMsg (t : ℕ) (g : GameShape) (msg : ℕ → ℕ → List Bool → List Bool) (j : ℕ)
    (p : List Bool) : List Bool :=
  (List.range t).flatMap fun i => List.ofFn (BitString.ofList (moveLength g j)
    (msg i j (copyTranscript t i (g.take j) p)))

/-- The decision of `t` parallel copies: every copy accepts its own part of the transcript. -/
def repeatDec (t : ℕ) (g : GameShape) (dec : ℕ → List Bool → Bool) (w : List Bool) : Bool :=
  (List.range t).all fun i => dec i (copyTranscript t i g w)

theorem repeatDec_eq_true_iff (t : ℕ) (g : GameShape) (dec : ℕ → List Bool → Bool)
    (w : List Bool) :
    repeatDec t g dec w = true ↔ ∀ i : Fin t, dec i (copyTranscript t i g w) = true := by
  simp only [repeatDec, List.all_eq_true, List.mem_range]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- A bit string is the concatenation of `t` strings of `n` bits exactly when its blocks are
those strings. -/
theorem eq_ofList_flatMap_iff {t n : ℕ} (r : BitString (t * n)) (F : ℕ → BitString n) :
    r = BitString.ofList (t * n) ((List.range t).flatMap fun i => List.ofFn (F i)) ↔
      ∀ i : Fin t, BitString.block r i = F i := by
  have h : ((List.range t).flatMap fun i => List.ofFn (F i)) =
      List.ofFn (BitString.blocksEquiv.symm fun i : Fin t => F i) := by
    rw [BitString.ofFn_blocksEquiv_symm, List.flatMap_def, List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [h, BitString.ofList_ofFn, Equiv.eq_symm_apply, funext_iff]
  rfl

theorem repeatMsg_append_cons (t : ℕ) (pre g : GameShape) (v : GamePlayer) (n : ℕ)
    (msg : ℕ → ℕ → List Bool → List Bool) (p : List Bool) :
    repeatMsg t (pre ++ (v, n) :: g) msg pre.length p = (List.range t).flatMap fun i =>
      List.ofFn (BitString.ofList n (msg i pre.length (copyTranscript t i pre p))) := by
  unfold repeatMsg
  rw [moveLength_append_cons]
  simp only [List.take_left']

/-- **The repeated verifier agrees with a transcript exactly when every copy agrees with its
part.** Here `pre` are the moves already made, with transcript `p`. -/
theorem agrees_repeatMsg (t : ℕ) (msg : ℕ → ℕ → List Bool → List Bool)
    (g pre : GameShape) (p w : List Bool)
    (hp : p.length = transcriptLength (repeatShape t pre))
    (hw : w.length = transcriptLength (repeatShape t g)) :
    agrees (repeatMsg t (pre ++ g) msg) (repeatShape t g) pre.length p w = true ↔
      ∀ i : Fin t, agrees (msg i) g pre.length (copyTranscript t i pre p)
        (copyTranscript t i g w) = true := by
  induction g generalizing pre p w with
  | nil => simp [agrees, repeatShape]
  | cons x g ih =>
    obtain ⟨v, n⟩ := x
    have hw' : w.length = t * n + transcriptLength (repeatShape t g) := hw
    obtain ⟨r, w', rfl, hw''⟩ := exists_eq_ofFn_append hw'
    have hp' : (p ++ List.ofFn r).length = transcriptLength (repeatShape t (pre ++ [(v, n)])) := by
      simp [hp, transcriptLength, repeatShape]
    have ih' := ih (pre ++ [(v, n)]) (p ++ List.ofFn r) w' hp' hw''
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
      at ih'
    cases v
    · rw [repeatShape_cons, agrees_verifier_ofFn, repeatMsg_append_cons, Bool.and_eq_true,
        decide_eq_true_eq, eq_ofList_flatMap_iff, ih']
      simp only [copyTranscript_append_ofFn t hp, copyTranscript_ofFn_append,
        agrees_verifier_ofFn, Bool.and_eq_true, decide_eq_true_eq, ← forall_and]
    · rw [repeatShape_cons, agrees_prover_ofFn, ih']
      simp only [copyTranscript_append_ofFn t hp, copyTranscript_ofFn_append, agrees_prover_ofFn]

/-- **Coins of the repeated verifier.** Copy `i` reads block `i` of the coins. On a transcript of
the repetition, the coins accepted by the repeated verifier are counted by the product over the
copies of the coins accepted on each copy's part. -/
theorem acceptedCoins_repeat (t ρ : ℕ) (msg : List Bool → ℕ → List Bool → List Bool)
    (dec : List Bool → List Bool → Bool) (g : GameShape) (w : List Bool)
    (hw : w.length = transcriptLength (repeatShape t g)) :
    acceptedCoins (ρ := t * ρ)
        (fun c => repeatMsg t g fun i => msg (BitString.listRow ρ i (List.ofFn c)))
        (fun c => repeatDec t g fun i => dec (BitString.listRow ρ i (List.ofFn c)))
        (repeatShape t g) w =
      ∏ i : Fin t, acceptedCoins (ρ := ρ) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c))
        g (copyTranscript t i g w) := by
  unfold acceptedCoins
  have key (c : BitString (t * ρ)) :
      ((agrees (repeatMsg t g fun i => msg (BitString.listRow ρ i (List.ofFn c)))
          (repeatShape t g) 0 [] w &&
        repeatDec t g (fun i => dec (BitString.listRow ρ i (List.ofFn c))) w) = true) ↔
      ∀ i : Fin t, (agrees (msg (List.ofFn (BitString.block c i))) g 0 []
          (copyTranscript t i g w) &&
        dec (List.ofFn (BitString.block c i)) (copyTranscript t i g w)) = true := by
    have h := agrees_repeatMsg t (fun i => msg (BitString.listRow ρ i (List.ofFn c))) g [] []
      w rfl hw
    simp only [List.nil_append, List.length_nil] at h
    simp only [Bool.and_eq_true, h, repeatDec_eq_true_iff, BitString.listRow_eq_ofFn,
      BitString.ofList_ofFn, ← forall_and]
    rfl
  simp only [key]
  rw [← Fintype.card_piFinset]
  refine card_equiv BitString.blocksEquiv fun c => ?_
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, BitString.blocksEquiv_apply]

/-- **Parallel repetition of private-coin games is multiplicative.** Against an optimal prover,
the `t`-fold parallel repetition of a verifier with `ρ` coins, which accepts when all copies
accept, accepts `bestCount ^ t` of its `t * ρ` coin strings. -/
theorem bestCount_repeat (t ρ : ℕ) (msg : List Bool → ℕ → List Bool → List Bool)
    (dec : List Bool → List Bool → Bool) (g : GameShape) :
    bestCount (ρ := t * ρ)
        (fun c => repeatMsg t g fun i => msg (BitString.listRow ρ i (List.ofFn c)))
        (fun c => repeatDec t g fun i => dec (BitString.listRow ρ i (List.ofFn c)))
        (repeatShape t g) =
      bestCount (ρ := ρ) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g ^ t := by
  unfold bestCount
  rw [evalNat_congr_of_length _ fun w hw => acceptedCoins_repeat t ρ msg dec g w hw,
    evalNat_repeatShape_prod, prod_const, card_univ, Fintype.card_fin]

/-! ### Polynomial time -/

/-- `repeatMsg` on dynamic `T`, `ρ`, and shape `g` is polynomial-time. -/
theorem computableInPolyTime_repeatMsg {γ : Type} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {a : γ → α} {c : γ → List Bool} {g : γ → GameShape} {T ρ j : γ → ℕ}
    {p : γ → List Bool} {msg : α × List Bool × ℕ × List Bool → List Bool}
    (ha : ComputableInPolyTime a encIn enc)
    (hc : ComputableInPolyTime c encIn encBits)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hρ : ComputableInPolyTime ρ encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hp : ComputableInPolyTime p encIn encBits)
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits) :
    ComputableInPolyTime
      (fun x => repeatMsg (T x) (g x)
        (fun i => fun j' p' => msg (a x, BitString.listRow (ρ x) i (c x), j', p'))
        (j x) (p x))
      encIn encBits := by
  have hx1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) (encProd encIn encUnary) encIn := .fst _ _
  have htake := ComputableInPolyTime.listTakeWithInput (hg.comp hx1) (hj.comp hx1)
  have hcopy := computableInPolyTime_copyTranscript (hT.comp hx1) (.snd _ _) htake (hp.comp hx1)
  have hlen := computableInPolyTime_moveLength (hg.comp hx1) (hj.comp hx1)
  have hrow := ComputableInPolyTime.bitsRowWithInput (hρ.comp hx1) (.snd _ _) (hc.comp hx1)
  have hm := hmsg.comp ((ha.comp hx1).prod (hrow.prod ((hj.comp hx1).prod hcopy)))
  exact (ComputableInPolyTime.flatMapToBitsWithInput
    (f := fun x i => BitString.listRow (moveLength (g x) (j x)) 0
      (msg (a x, BitString.listRow (ρ x) i (c x), j x,
        copyTranscript (T x) i ((g x).take (j x)) (p x))))
    (ComputableInPolyTime.range.comp hT) (by fun_prop)).of_enc_eq fun x => congrArg _ (by
      simp only [repeatMsg, BitString.listRow_zero]; rfl)

/-- `repeatDec` on dynamic `T`, `ρ`, and shape `g` is polynomial-time. -/
theorem computableInPolyTime_repeatDec {γ : Type} {enc : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {a : γ → α} {c : γ → List Bool} {g : γ → GameShape} {T ρ : γ → ℕ}
    {w : γ → List Bool} {dec : α × List Bool × List Bool → Bool}
    (ha : ComputableInPolyTime a encIn enc)
    (hc : ComputableInPolyTime c encIn encBits)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hT : ComputableInPolyTime T encIn encUnary)
    (hρ : ComputableInPolyTime ρ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits)
    (hdec : ComputableInPolyTime dec (encDecInput enc) encBool) :
    ComputableInPolyTime
      (fun x => repeatDec (T x) (g x)
        (fun i t => dec (a x, BitString.listRow (ρ x) i (c x), t)) (w x))
      encIn encBool := by
  have hx1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) (encProd encIn encUnary) encIn := .fst _ _
  have hcopy := computableInPolyTime_copyTranscript (hT.comp hx1) (.snd _ _) (hg.comp hx1)
    (hw.comp hx1)
  have hrow := ComputableInPolyTime.bitsRowWithInput (hρ.comp hx1) (.snd _ _) (hc.comp hx1)
  exact ComputableInPolyTime.allWithInput
    (test := fun x i => dec (a x, BitString.listRow (ρ x) i (c x),
      copyTranscript (T x) i (g x) (w x)))
    (ComputableInPolyTime.range.comp hT) (hdec.comp ((ha.comp hx1).prod (hrow.prod hcopy)))

end IPGame

open IPGame

/-- Random coin string `x.2.1` of a repeated verifier message input `(inst, coins, round, tr)`. -/
private abbrev IPGame.msgCoins {α : Type} (x : α × List Bool × ℕ × List Bool) : List Bool := x.2.1

/-- Round index `x.2.2.1` of a repeated verifier message input `(inst, coins, round, tr)`. -/
private abbrev IPGame.msgRound {α : Type} (x : α × List Bool × ℕ × List Bool) : ℕ := x.2.2.1

/-- Transcript prefix `x.2.2.2` of a repeated verifier message input `(inst, coins, round, tr)`. -/
private abbrev IPGame.msgTranscript {α : Type} (x : α × List Bool × ℕ × List Bool) : List Bool :=
  x.2.2.2

/-- Random coin string `x.2.1` of a repeated verifier decision input `(inst, coins, tr)`. -/
private abbrev IPGame.decCoins {α : Type} (x : α × List Bool × List Bool) : List Bool := x.2.1

/-- Full transcript `x.2.2` of a repeated verifier decision input `(inst, coins, tr)`. -/
private abbrev IPGame.decTranscript {α : Type} (x : α × List Bool × List Bool) : List Bool := x.2.2

/-- The messages of `T(n)` parallel copies of a private-coin game verifier `msg` with shape `G`
and `ρ(n)` coins: copy `i` uses row `i` of the coins. -/
def IPGame.repeatVerifierMsg (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (T ρ : Polynomial ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (x : α × List Bool × ℕ × List Bool) : List Bool :=
  repeatMsg (T.eval (enc x.1).length) (evalShape G (enc x.1).length)
    (fun i j p => msg (x.1, BitString.listRow (ρ.eval (enc x.1).length) i (msgCoins x), j, p))
    (msgRound x) (msgTranscript x)

/-- The decision of `T(n)` parallel copies of a private-coin game verifier `dec` with shape `G`
and `ρ(n)` coins: all copies accept. -/
def IPGame.repeatVerifierDec (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (T ρ : Polynomial ℕ) (dec : α × List Bool × List Bool → Bool)
    (x : α × List Bool × List Bool) : Bool :=
  repeatDec (T.eval (enc x.1).length) (evalShape G (enc x.1).length)
    (fun i t => dec (x.1, BitString.listRow (ρ.eval (enc x.1).length) i (decCoins x), t))
    (decTranscript x)

theorem IPGame.computableInPolyTime_repeatVerifierMsg {enc : α ↪ List Bool}
    (G : List (GamePlayer × Polynomial ℕ)) (T ρ : Polynomial ℕ)
    {msg : α × List Bool × ℕ × List Bool → List Bool}
    (hmsg : ComputableInPolyTime msg (encMsgInput enc) encBits) :
    ComputableInPolyTime (repeatVerifierMsg enc G T ρ msg) (encMsgInput enc) encBits := by
  have hn : ComputableInPolyTime (fun x : α × List Bool × ℕ × List Bool => (enc x.1).length)
      (encMsgInput enc) encUnary := (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  exact computableInPolyTime_repeatMsg (.fst _ _) ((ComputableInPolyTime.snd _ _).fst')
    ((computableInPolyTime_evalShape G).comp hn) ((ComputableInPolyTime.unary_eval T).comp hn)
    ((ComputableInPolyTime.unary_eval ρ).comp hn)
    ((ComputableInPolyTime.snd _ _).snd'.fst') ((ComputableInPolyTime.snd _ _).snd'.snd') hmsg

theorem IPGame.computableInPolyTime_repeatVerifierDec {enc : α ↪ List Bool}
    (G : List (GamePlayer × Polynomial ℕ)) (T ρ : Polynomial ℕ)
    {dec : α × List Bool × List Bool → Bool}
    (hdec : ComputableInPolyTime dec (encDecInput enc) encBool) :
    ComputableInPolyTime (repeatVerifierDec enc G T ρ dec) (encDecInput enc) encBool := by
  have hn : ComputableInPolyTime (fun x : α × List Bool × List Bool => (enc x.1).length)
      (encDecInput enc) encUnary := (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  exact computableInPolyTime_repeatDec (.fst _ _) ((ComputableInPolyTime.snd _ _).fst')
    ((computableInPolyTime_evalShape G).comp hn) ((ComputableInPolyTime.unary_eval T).comp hn)
    ((ComputableInPolyTime.unary_eval ρ).comp hn) ((ComputableInPolyTime.snd _ _).snd') hdec

private theorem bestCount_ofFn_congr {K K' : ℕ} (hK : K = K')
    (msg : List Bool → ℕ → List Bool → List Bool)
    (dec : List Bool → List Bool → Bool) (g : GameShape) :
    bestCount (ρ := K) (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g =
      bestCount (ρ := K') (fun c => msg (List.ofFn c)) (fun c => dec (List.ofFn c)) g := by
  subst hK
  rfl

/-- **Parallel repetition of a private-coin game verifier.** Against an optimal prover, `T(n)`
parallel copies that accept when all copies accept are accepted on `countAt ^ T(n)` of their coin
strings. -/
theorem IPGame.countAt_repeat (enc : α ↪ List Bool) (G : List (GamePlayer × Polynomial ℕ))
    (T ρ : Polynomial ℕ) (msg : α × List Bool × ℕ × List Bool → List Bool)
    (dec : α × List Bool × List Bool → Bool) (a : α) :
    countAt enc (repeatShapePoly T G) (T * ρ) (repeatVerifierMsg enc G T ρ msg)
        (repeatVerifierDec enc G T ρ dec) a =
      countAt enc G ρ msg dec a ^ T.eval (enc a).length := by
  unfold countAt
  rw [evalShape_repeatShapePoly]
  refine (bestCount_ofFn_congr (Polynomial.eval_mul ..)
    (fun l j p => repeatVerifierMsg enc G T ρ msg (a, l, j, p))
    (fun l t => repeatVerifierDec enc G T ρ dec (a, l, t)) _).trans ?_
  exact bestCount_repeat (T.eval (enc a).length) (ρ.eval (enc a).length)
    (fun c j p => msg (a, c, j, p)) (fun c t => dec (a, c, t)) (evalShape G (enc a).length)

/-- **Gap amplification for private-coin games.** A problem with a private-coin game verifier of
pattern `π` has, for every polynomial `T`, a polynomial-time verifier of the same pattern whose
yes/no gap is `2 ^ T(n)`: on a member an optimal prover is accepted on at least a `(2 / 3) ^ T(n)`
fraction of the coin strings, and on a non-member every prover on at most a `(1 / 3) ^ T(n)`
fraction. The verifier runs `T(n)` parallel copies and accepts when all copies accept. -/
theorem IPGameClass.exists_repeat {enc : α ↪ List Bool} {π : List GamePlayer} {A : Set α}
    (hA : A ∈ IPGameClass enc π) (T : Polynomial ℕ) :
    ∃ (G : List (GamePlayer × Polynomial ℕ)) (ρ : Polynomial ℕ)
      (msg : α × List Bool × ℕ × List Bool → List Bool) (dec : α × List Bool × List Bool → Bool),
      G.map Prod.fst = π ∧
        ComputableInPolyTime msg (encMsgInput enc) encBits ∧
        ComputableInPolyTime dec (encDecInput enc) encBool ∧
        ∀ a, (a ∈ A → 2 ^ T.eval (enc a).length * 2 ^ ρ.eval (enc a).length ≤
            3 ^ T.eval (enc a).length * countAt enc G ρ msg dec a) ∧
          (a ∉ A → 3 ^ T.eval (enc a).length * countAt enc G ρ msg dec a ≤
            2 ^ ρ.eval (enc a).length) := by
  obtain ⟨G, ρ, msg, dec, hG, hmsg, hdec, hV⟩ := hA
  refine ⟨repeatShapePoly T G, T * ρ, repeatVerifierMsg enc G T ρ msg,
    repeatVerifierDec enc G T ρ dec, by simp [repeatShapePoly, ← hG],
    computableInPolyTime_repeatVerifierMsg G T ρ hmsg,
    computableInPolyTime_repeatVerifierDec G T ρ hdec, fun a => ?_⟩
  rw [countAt_repeat, Polynomial.eval_mul, pow_mul']
  obtain ⟨h1, h2⟩ := hV a
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · calc 2 ^ T.eval (enc a).length * (2 ^ ρ.eval (enc a).length) ^ T.eval (enc a).length
        = (2 * 2 ^ ρ.eval (enc a).length) ^ T.eval (enc a).length := by rw [mul_pow]
      _ ≤ (3 * countAt enc G ρ msg dec a) ^ T.eval (enc a).length := Nat.pow_le_pow_left (h1 ha) _
      _ = _ := by rw [mul_pow]
  · calc 3 ^ T.eval (enc a).length * countAt enc G ρ msg dec a ^ T.eval (enc a).length
        = (3 * countAt enc G ρ msg dec a) ^ T.eval (enc a).length := by rw [mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left (h2 ha) _

end Cslib.Complexity
