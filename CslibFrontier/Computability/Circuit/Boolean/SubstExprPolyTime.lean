/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WireExprPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.StackRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time evaluation of substitution expressions

A `SubstExpr` is encoded by its preorder token list (`substToFlat`), as `WireExpr` is in
`CslibFrontier.Computability.Circuit.Boolean.WireExprPolyTime`. A leaf token stores its wire
expressions under `eWireExpr` and its numbers and advice words in binary. A `cond` or `bind` token
stores the token count of its left subtree in unary, so a machine can jump to either child.

`SubstExpr.eval` is computed by a stack machine over this token list. A command evaluates the
subtree at a token position on an input, or feeds the value on top of the value stack, if it is an
index, to the subtree at a token position. A leaf token is evaluated in one step, through
`WireExpr.eval` for its wire expressions. On the tokens of an expression the machine halts within
three steps per token. Every step raises the position bound by the encoded length of the tokens
plus one, and the bit-size bound by a quadratic in that length (`wireEval_size_le`), so the
evaluation is polynomial-time.

## Main definitions

* `Cslib.Circuits.Boolean.SubstTok`, `Cslib.Circuits.Boolean.substToFlat`: the preorder tokens.
* `Cslib.Circuits.Boolean.eSubstExpr`: the encoding of `SubstExpr` by its token list.

## Main results

* `Cslib.Circuits.Boolean.substToFlat_injective`: distinct expressions have distinct token lists.
* `Cslib.Circuits.Boolean.substExpr_eval_polyTime`: `SubstExpr.eval` is polynomial-time under
  `eSubstExpr` and a binary input.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### The token encoding -/

/-- Preorder token of a `SubstExpr`. A node with two children stores the token count of its
left child. -/
inductive SubstTok where
  | inp (f : WireExpr)
  | const (b : Bool)
  | bit (f : WireExpr) (c : ℕ) (g : WireExpr)
  | adv (base : ℕ) (slice : List ℕ) (f : WireExpr) (c : ℕ) (g : WireExpr)
  | bitLsb (f g : WireExpr)
  | advLsb (base : ℕ) (slice : List ℕ) (f g : WireExpr)
  | cond (R c loSize : ℕ)
  | bind (sSize : ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `SubstTok`: wire expressions by `eWireExpr`, numbers and advice words in binary,
subtree sizes in unary. -/
enc_inductive eSubstTok : SubstTok where
  | inp : eWireExpr
  | const : encBool
  | bit : eWireExpr, encNat, eWireExpr
  | adv : encNat, (encList encNat), eWireExpr, encNat, eWireExpr
  | bitLsb : eWireExpr, eWireExpr
  | advLsb : encNat, (encList encNat), eWireExpr, eWireExpr
  | cond : encNat, encNat, encUnary
  | bind : encUnary

attribute [nolint defsWithUnderscore] eSubstTok_toSum eSubstTok_elim

/-- The preorder token list of a `SubstExpr`. -/
@[expose] def substToFlat : SubstExpr → List SubstTok
  | .inp f => [.inp f]
  | .const b => [.const b]
  | .bit f c g => [.bit f c g]
  | .adv base sl f c g => [.adv base sl f c g]
  | .bitLsb f g => [.bitLsb f g]
  | .advLsb base sl f g => [.advLsb base sl f g]
  | .cond R c lo hi => .cond R c (substToFlat lo).length :: (substToFlat lo ++ substToFlat hi)
  | .bind s t => .bind (substToFlat s).length :: (substToFlat s ++ substToFlat t)

/-- Distinct substitution expressions have distinct token lists. -/
theorem substToFlat_injective : Function.Injective substToFlat := by
  intro s
  induction s with
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    intro t ht; cases t <;> simp_all [substToFlat]
  | cond _ _ _ _ ih1 ih2 | bind _ _ ih1 ih2 =>
    intro t ht
    cases t <;> simp only [substToFlat, List.cons.injEq, reduceCtorEq, false_and] at ht
    first
    | (simp only [SubstTok.cond.injEq] at ht
       obtain ⟨⟨rfl, rfl, hlen⟩, happ⟩ := ht
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])
    | (simp only [SubstTok.bind.injEq] at ht
       obtain ⟨hlen, happ⟩ := ht
       obtain ⟨h1, h2⟩ := List.append_inj happ hlen; rw [ih1 h1, ih2 h2])

/-- Encoding of `SubstExpr` by its preorder token list. -/
@[expose] def eSubstExpr : SubstExpr ↪ List Bool :=
  ⟨fun s => encList eSubstTok (substToFlat s),
    (encList eSubstTok).injective.comp substToFlat_injective⟩

/-- The token list of a computed `SubstExpr` is computed by the same machine. -/
theorem substToFlat_polyTime {γ : Type} {encIn : γ ↪ List Bool} {s : γ → SubstExpr}
    (hs : ComputableInPolyTime s encIn eSubstExpr) :
    ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok) :=
  hs.of_enc_eq fun _ => rfl

private theorem of_substToFlat_polyTime {γ : Type} {encIn : γ ↪ List Bool} {s : γ → SubstExpr}
    (hs : ComputableInPolyTime (fun x => substToFlat (s x)) encIn (encList eSubstTok)) :
    ComputableInPolyTime s encIn eSubstExpr :=
  hs.of_enc_eq fun _ => rfl

section Constructors

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `SubstExpr.inp` of a computed wire expression is polynomial-time. -/
theorem substExpr_inp_polyTime {f : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.inp (f x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_inp_polyTime hf) (const []))

/-- `SubstExpr.const` of a computed Boolean is polynomial-time. -/
theorem substExpr_const_polyTime {b : γ → Bool}
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => SubstExpr.const (b x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_const_polyTime hb) (const []))

/-- `SubstExpr.bit` of computed parts is polynomial-time. -/
theorem substExpr_bit_polyTime {f g : γ → WireExpr} {c : γ → ℕ}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hc : ComputableInPolyTime c encIn encNat)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bit (f x) (c x) (g x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_bit_polyTime hf hc hg) (const []))

/-- `SubstExpr.adv` of computed parts is polynomial-time. -/
theorem substExpr_adv_polyTime {base c : γ → ℕ} {sl : γ → List ℕ} {f g : γ → WireExpr}
    (hbase : ComputableInPolyTime base encIn encNat)
    (hsl : ComputableInPolyTime sl encIn (encList encNat))
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hc : ComputableInPolyTime c encIn encNat)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.adv (base x) (sl x) (f x) (c x) (g x))
      encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_adv_polyTime hbase hsl hf hc hg) (const []))

/-- `SubstExpr.bitLsb` of computed parts is polynomial-time. -/
theorem substExpr_bitLsb_polyTime {f g : γ → WireExpr}
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bitLsb (f x) (g x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_bitLsb_polyTime hf hg) (const []))

/-- `SubstExpr.advLsb` of computed parts is polynomial-time. -/
theorem substExpr_advLsb_polyTime {base : γ → ℕ} {sl : γ → List ℕ} {f g : γ → WireExpr}
    (hbase : ComputableInPolyTime base encIn encNat)
    (hsl : ComputableInPolyTime sl encIn (encList encNat))
    (hf : ComputableInPolyTime f encIn eWireExpr)
    (hg : ComputableInPolyTime g encIn eWireExpr) :
    ComputableInPolyTime (fun x => SubstExpr.advLsb (base x) (sl x) (f x) (g x))
      encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_advLsb_polyTime hbase hsl hf hg) (const []))

/-- `SubstExpr.cond` of computed parts is polynomial-time. -/
theorem substExpr_cond_polyTime {R c : γ → ℕ} {lo hi : γ → SubstExpr}
    (hR : ComputableInPolyTime R encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat)
    (hlo : ComputableInPolyTime lo encIn eSubstExpr)
    (hhi : ComputableInPolyTime hi encIn eSubstExpr) :
    ComputableInPolyTime (fun x => SubstExpr.cond (R x) (c x) (lo x) (hi x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_cond_polyTime hR hc
    (length_list' (substToFlat_polyTime hlo)))
    (listAppend' (substToFlat_polyTime hlo) (substToFlat_polyTime hhi)))

/-- `SubstExpr.bind` of computed parts is polynomial-time. -/
theorem substExpr_bind_polyTime {s t : γ → SubstExpr}
    (hs : ComputableInPolyTime s encIn eSubstExpr)
    (ht : ComputableInPolyTime t encIn eSubstExpr) :
    ComputableInPolyTime (fun x => SubstExpr.bind (s x) (t x)) encIn eSubstExpr :=
  of_substToFlat_polyTime (cons' (eSubstTok_bind_polyTime (length_list' (substToFlat_polyTime hs)))
    (listAppend' (substToFlat_polyTime hs) (substToFlat_polyTime ht)))

end Constructors

/-- The part of a token that bounds a step of the evaluator: the encoded length of the wire
expression an `inp` token evaluates, or the token count a `cond` or `bind` token skips. -/
private def substTokBound : SubstTok → ℕ
  | .inp f => (eWireExpr f).length
  | .cond _ _ loSz => loSz
  | .bind sSz => sSz
  | _ => 0

private theorem substTokBound_mem_le {toks : List SubstTok} {t : SubstTok} (ht : t ∈ toks) :
    substTokBound t ≤ (encList eSubstTok toks).length := by
  refine le_trans ?_ (length_le_encList_of_mem eSubstTok ht)
  cases t <;> enc_len [substTokBound, eSubstTok_apply, eSubstTok_toSum]

/-! ### The stack machine -/

/-- Command of the evaluator: evaluate the subtree at token `pos` on input `j`, or feed the top
value, if it is an index, to the subtree at token `pos`. -/
inductive SEvalCmd where
  | eval (pos j : ℕ)
  | bindRight (pos : ℕ)
  deriving DecidableEq, Inhabited

/-- Encoding of `SEvalCmd`: token positions in unary, inputs in binary. -/
enc_inductive eSEvalCmd : SEvalCmd where
  | eval : encUnary, encNat
  | bindRight : encUnary

attribute [nolint defsWithUnderscore] eSEvalCmd_toSum eSEvalCmd_elim

/-- The step of `eval pos j` once the token at `pos` is read. -/
private def sEvalTok (pos j : ℕ) (cs : List SEvalCmd) (vs : List (ℕ ⊕ Bool)) :
    SubstTok → List SEvalCmd × List (ℕ ⊕ Bool)
  | .inp f => (cs, .inl (f.eval j) :: vs)
  | .const b => (cs, .inr b :: vs)
  | .bit f c g => (cs, .inr ((f.eval j).testBit (c - g.eval j)) :: vs)
  | .adv base sl f c g => (cs, .inr ((sl.getD (f.eval j - base) 0).testBit (c - g.eval j)) :: vs)
  | .bitLsb f g => (cs, .inr ((f.eval j).testBit (g.eval j)) :: vs)
  | .advLsb base sl f g => (cs, .inr ((sl.getD (f.eval j - base) 0).testBit (g.eval j)) :: vs)
  | .cond R c loSz =>
    if j % R < c then (.eval (pos + 1) j :: cs, vs) else (.eval (pos + 1 + loSz) (j - c) :: cs, vs)
  | .bind sSz => (.eval (pos + 1) j :: .bindRight (pos + 1 + sSz) :: cs, vs)

/-- One step of the evaluator on the token list `toks`. A missing token evaluates to `false`, and
`bindRight` on a constant or an empty value stack only pops itself. -/
private def sEvalStep (toks : List SubstTok) :
    List SEvalCmd × List (ℕ ⊕ Bool) → List SEvalCmd × List (ℕ ⊕ Bool)
  | ([], vs) => ([], vs)
  | (.eval pos j :: cs, vs) => toks[pos]?.elim (cs, .inr false :: vs) (sEvalTok pos j cs vs)
  | (.bindRight pos :: cs, .inl p :: vs) => (.eval pos p :: cs, vs)
  | (.bindRight _ :: cs, vs) => (cs, vs)

/-- The evaluator: `3 * toks.length` steps from `eval pos j`, then the top value (`.inr false` if
the value stack is empty). -/
private def sEvalRun (toks : List SubstTok) (pos j : ℕ) : ℕ ⊕ Bool :=
  (((sEvalStep toks)^[3 * toks.length] ([.eval pos j], [])).2).headD (.inr false)

/-- Positions are at most `P` and inputs have bit size at most `B`. -/
private def sEvalCmdOk (P B : ℕ) : SEvalCmd → Prop
  | .eval pos j => pos ≤ P ∧ j.size ≤ B
  | .bindRight pos => pos ≤ P

/-- Index values have bit size at most `B`. -/
private def sEvalValOk (B : ℕ) : ℕ ⊕ Bool → Prop
  | .inl p => p.size ≤ B
  | .inr _ => True

private theorem sEvalStep_ok (toks : List SubstTok) {C V P B : ℕ}
    {st : List SEvalCmd × List (ℕ ⊕ Bool)}
    (h : StackBounds C V (sEvalCmdOk P B) (sEvalValOk B) st) :
    let L := (encList eSubstTok toks).length + 1
    let M := 3 * L * (L + 4)
    StackBounds (C + 1) (V + 1) (sEvalCmdOk (P + L) (B + M)) (sEvalValOk (B + M))
      (sEvalStep toks st) := by
  set L := (encList eSubstTok toks).length + 1
  set M := 3 * L * (L + 4)
  refine h.step (Nat.le_add_right ..) (fun c hc => ?_) (fun v hv => ?_) (fun _ => rfl) ?_
  · cases c <;> simp only [sEvalCmdOk] at hc ⊢ <;> omega
  · cases v <;> simp only [sEvalValOk] at hv ⊢; omega
  intro cmd rest vs hcmd hC hV hrest hvs hvs' pop push
  cases cmd with simp only [sEvalCmdOk] at hcmd
  | eval pos j =>
    simp only [sEvalStep]
    cases htok : toks[pos]? with
    | none => exact push _ trivial
    | some tok =>
      have htb := substTokBound_mem_le (List.mem_of_getElem? htok)
      cases tok with (simp only [substTokBound] at htb; simp only [Option.elim, sEvalTok])
      | inp f =>
        have := wireEval_size_le f j
        have hfL : (eWireExpr f).length ≤ L := by omega
        have : 3 * (eWireExpr f).length * ((eWireExpr f).length + 4) ≤ M :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hfL) (Nat.add_le_add_right hfL 4)
        exact push _ (by simp only [sEvalValOk]; omega)
      | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ => exact push _ trivial
      | cond R c loSz =>
        have := Nat.size_le_size (Nat.sub_le j c)
        split_ifs <;> exact StackBounds.pushCmds (cmds := [_]) hC (by simp) hV
          (by simp only [List.forall_mem_singleton, sEvalCmdOk]; omega) hrest hvs'
      | bind sSz =>
        exact StackBounds.pushCmds (cmds := [_, _]) hC (by simp) hV
          (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
            and_true, sEvalCmdOk]; omega) hrest hvs'
  | bindRight pos =>
    rcases vs with _ | ⟨p | _, vs⟩
    · exact pop
    · simp only [List.length_cons] at hV
      simp only [List.forall_mem_cons, sEvalValOk] at hvs hvs'
      exact StackBounds.pushCmds (cmds := [_]) hC (by simp) (by omega)
        (by simp only [List.forall_mem_singleton, sEvalCmdOk]; omega) hrest hvs'.2
    · exact pop

attribute [local fun_prop] binary_mod' binary_testBit_binary wireExpr_eval_polyTime

private theorem sEvalStep_polyTime :
    ComputableInPolyTime
      (fun q : List SubstTok × List SEvalCmd × List (ℕ ⊕ Bool) => sEvalStep q.1 q.2)
      (encProd (encList eSubstTok) (encStackPair eSEvalCmd (encSum encNat encBool)))
      (encStackPair eSEvalCmd (encSum encNat encBool)) := by
  let encS := encProd (encList eSubstTok) (encStackPair eSEvalCmd (encSum encNat encBool))
  let encOut := encStackPair eSEvalCmd (encSum encNat encBool)
  refine (optionElimWithInput (encA := encS) (encB := eSEvalCmd) (encC := encOut)
    (value := fun q : List SubstTok × List SEvalCmd × List (ℕ ⊕ Bool) => q.2.1.head?)
    (fallback := fun q => ([], q.2.2)) (body := fun q c => sEvalStep q.1 (c :: q.2.1.tail, q.2.2))
    (by polytime) (by polytime) ?_).of_enc_eq fun ⟨_, cs, _⟩ => by cases cs <;> rfl
  refine (eSEvalCmd_elim_polyTime (encP := encS)
    (g0 := fun p => sEvalStep p.1.1 (.eval p.2.1 p.2.2 :: p.1.2.1.tail, p.1.2.2))
    (g1 := fun p => sEvalStep p.1.1 (.bindRight p.2 :: p.1.2.1.tail, p.1.2.2)) ?_ ?_).of_enc_eq
    fun ⟨_, c⟩ => by cases c <;> rfl
  · -- `eval pos j`: read the token at `pos`, then dispatch on it
    let encP := encProd encS (encProd encUnary encNat)
    refine (optionElimWithInput (encA := encP) (encB := eSubstTok) (encC := encOut)
      (listGetElem?_binary_with (by polytime) (unary_to_binary.comp (by polytime))) (by polytime)
      ((eSubstTok_elim_polyTime (encP := encP) (encE := encOut)
        (g0 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2 (.inp q.2))
        (g1 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2 (.const q.2))
        (g2 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2
          (.bit q.2.1 q.2.2.1 q.2.2.2))
        (g3 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2
          (.adv q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2))
        (g4 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2 (.bitLsb q.2.1 q.2.2))
        (g5 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2
          (.advLsb q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
        (g6 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2
          (.cond q.2.1 q.2.2.1 q.2.2.2))
        (g7 := fun q => sEvalTok q.1.2.1 q.1.2.2 q.1.1.2.1.tail q.1.1.2.2 (.bind q.2))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).of_enc_eq fun ⟨_, t⟩ => by cases t <;> rfl)).of_enc_eq
      fun _ => rfl
    all_goals simp only [sEvalTok]; polytime
  · -- `bindRight pos`: evaluate at `pos` on the top value if it is an index
    exact (optionElimWithInput (encA := encProd encS encUnary) (encB := encSum encNat encBool)
      (encC := encOut) (value := fun p => p.1.2.2.head?)
      (fallback := fun p => (p.1.2.1.tail, []))
      (body := fun p v => v.elim (fun n => (.eval p.2 n :: p.1.2.1.tail, p.1.2.2.tail))
        fun _ => (p.1.2.1.tail, p.1.2.2))
      (by polytime) (by polytime) (by polytime)).of_enc_eq fun ⟨⟨_, _, vs⟩, _⟩ => by
      rcases vs with _ | ⟨_ | _, _⟩ <;> rfl

private theorem sEvalRun_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {toks : γ → List SubstTok} {pos j : γ → ℕ}
    (ht : ComputableInPolyTime toks encIn (encList eSubstTok))
    (hp : ComputableInPolyTime pos encIn encUnary)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => sEvalRun (toks x) (pos x) (j x)) encIn (encSum encNat encBool) :=
  (stackRun_polyTime eSubstTok eSEvalCmd (encSum encNat encBool) (.inr false) SEvalCmd.eval
    sEvalStep sEvalCmdOk sEvalValOk 1 1 4 (fun L => 3 * L * (L + 4)) (by growth_poly)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
    (fun {P B c} hc => by
      cases c <;>
        enc_len [sEvalCmdOk, eSEvalCmd_apply, eSEvalCmd_toSum, length_encNat_eq_size] at hc ⊢)
    (fun {B v} hv => by cases v <;> enc_len [sEvalValOk, length_encNat_eq_size] at hv ⊢)
    sEvalStep_ok (by polytime) sEvalStep_polyTime).comp ((ht.prod hp).prod hj)

/-! ### Correctness -/

open Cslib.ForMathlib.List in
private theorem sEvalStep_run (toks : List SubstTok) (pos : ℕ) (s : SubstExpr)
    (hsub : ∀ k < (substToFlat s).length, toks[pos + k]? = (substToFlat s)[k]?)
    (j : ℕ) (cs : List SEvalCmd) (vs : List (ℕ ⊕ Bool)) :
    ∃ steps ≤ 3 * (substToFlat s).length,
      (sEvalStep toks)^[steps] (.eval pos j :: cs, vs) = (cs, s.eval j :: vs) := by
  induction s generalizing pos j cs vs with have h0 := getElem?_of_forall_getElem?_add_cons hsub
  | inp _ | const _ | bit _ _ _ | adv _ _ _ _ _ | bitLsb _ _ | advLsb _ _ _ _ =>
    exact ⟨1, by simp [substToFlat], by simp [sEvalStep, sEvalTok, h0, SubstExpr.eval]⟩
  | cond R c lo hi ihLo ihHi =>
    by_cases hc : j % R < c
    · obtain ⟨s1, hs1, hr1⟩ := ihLo (pos + 1) (forall_getElem?_add_of_cons_append_left hsub) j cs vs
      exact ⟨s1 + 1, by simp [substToFlat]; omega,
        by simp [sEvalStep, sEvalTok, h0, hc, hr1, SubstExpr.eval]⟩
    · obtain ⟨s2, hs2, hr2⟩ := ihHi (pos + 1 + (substToFlat lo).length)
        (forall_getElem?_add_of_cons_append_right hsub) (j - c) cs vs
      exact ⟨s2 + 1, by simp [substToFlat]; omega,
        by simp [sEvalStep, sEvalTok, h0, hc, hr2, SubstExpr.eval]⟩
  | bind s t ihS ihT =>
    obtain ⟨s1, hs1, hr1⟩ := ihS (pos + 1) (forall_getElem?_add_of_cons_append_left hsub) j
      (.bindRight (pos + 1 + (substToFlat s).length) :: cs) vs
    cases hsv : s.eval j with
    | inl p =>
      obtain ⟨s2, hs2, hr2⟩ := ihT (pos + 1 + (substToFlat s).length)
        (forall_getElem?_add_of_cons_append_right hsub) p cs vs
      refine ⟨s2 + (1 + (s1 + 1)), by simp [substToFlat]; omega, ?_⟩
      simp [Function.iterate_add_apply, sEvalStep, sEvalTok, h0, hr1, hsv, hr2, SubstExpr.eval]
    | inr b =>
      refine ⟨1 + (s1 + 1), by simp [substToFlat]; omega, ?_⟩
      simp [Function.iterate_add_apply, sEvalStep, sEvalTok, h0, hr1, hsv, SubstExpr.eval]

private theorem sEvalRun_eq (s : SubstExpr) (j : ℕ) : sEvalRun (substToFlat s) 0 j = s.eval j :=
  headD_iterate_of_run (sEvalStep _) (sEvalStep_run _ 0 s (fun _ _ => by simp) j [] []) le_rfl rfl

/-- `SubstExpr.eval` is polynomial-time under `eSubstExpr` and a binary input. -/
theorem substExpr_eval_polyTime {γ : Type} {encIn : γ ↪ List Bool} {s : γ → SubstExpr}
    {j : γ → ℕ} (hs : ComputableInPolyTime s encIn eSubstExpr)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => (s x).eval (j x)) encIn (encSum encNat encBool) :=
  (sEvalRun_polyTime (substToFlat_polyTime hs) (const 0) hj).of_enc_eq fun x =>
    congrArg (encSum encNat encBool) (sEvalRun_eq (s x) (j x)).symm

end Cslib.Circuits.Boolean
