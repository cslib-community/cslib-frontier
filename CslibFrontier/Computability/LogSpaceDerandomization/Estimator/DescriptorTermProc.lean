/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorScale
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.RawProc

/-!
# The digit of a descriptor contribution

A descriptor that ends at the query position and matches the signal contributes a signed
product of its coefficient and the value of its port. The other descriptors contribute zero
and need no operand digits. The product uses the normalized multiplication procedure.

The endpoint comparison can also be requested by the procedure, after the local inclusion
test and before reading any digits.

## Main definitions

* `comparedDescriptorTermProc`: request endpoint equality after the local inclusion test
  and compute the signed product on a match.

## Main results

* `run_descriptorTermProc`: the procedure returns the signed product digit and restores the
  shared state if the operand requests do.
* `run_comparedDescriptorTermProc`: the endpoint equality reply controls whether to read
  the operands, and the procedure restores the shared state if the requests do.
* `comparedDescriptorTermProc_saves`: the comparison frame is empty and the
  operand frames are linear in the requested place.
* `descriptorTermDigit_value`: the output stream represents the contribution in the group's
  clamp unit.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- The arithmetic parameters and inclusion flag of a descriptor. -/
structure DescriptorTermQuery where
  /-- Whether the descriptor passes the caller's inclusion tests. For
  `comparedDescriptorTermProc`, the tests at this point are local to the descriptor and signal. -/
  enabled : Bool
  /-- Whether the resulting product is negated. -/
  negative : Bool
  /-- The requested digit place. -/
  place : ℕ

/-- The inclusion and sign bits, followed by the unary digit place. -/
enc_structure encDescriptorTermQuery : DescriptorTermQuery where
  enabled : encBool, negative : encBool, place : encUnary

private def lineNegative {S : Type} : Option (LineIx S) → Bool
  | some .neg => true
  | _ => false

/-- Whether the descriptor sign and the sign of its line give a negative contribution. -/
def Desc.negativeTerm {m : ℕ} (D : Desc m) (a d : ℕ) : Bool :=
  D.sign == lineNegative (D.line a d)

/-- Reconstruct the local inclusion flag and sign from the descriptor kind and sign bit.
The digit place is unary in the multiplication input. -/
theorem budget_descriptorTermQuery {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {m : ℕ}
    {D : α → Desc m} {a d t : α → ℕ} {ν : α → Fin 2}
    (hD : ComputableInSpace D enc encDesc S)
    (hν : ComputableInSpace ν enc (encFinite (Fin 2)) S)
    (ht : ComputableInSpace t enc encNat S) (htb : t ≼ S) :
    ComputableInSpace
      (fun x => (⟨decide (ν x = (D x).kind.signal), (D x).negativeTerm (a x) (d x), t x⟩ :
        DescriptorTermQuery)) enc encDescriptorTermQuery S := by
  have hk := encDesc_kind_budget hD
  have he := budget_finite (encC := encBool)
    (fun p : DescKind (Fin (m + 1)) × Fin 2 => decide (p.2 = p.1.signal)) (budget_prod hk hν)
  have hn := budget_finite (encC := encBool)
    (fun p : DescKind (Fin (m + 1)) × Bool => p.2 == decide (p.1 = .neg))
    (budget_prod hk (encDesc_sign_budget hD))
  have hu := budget_comp (of_inO ComputableInO.natToUnary) ht htb
  refine (encDescriptorTermQuery_mk_budget he hn hu).of_enc_eq ?_
  intro x
  cases hk' : (D x).kind <;> simp [Desc.negativeTerm, Desc.line, hk', DescKind.line, lineNegative]

/-- The product of the coefficient at operand zero and the port value at operand one. -/
def descriptorProductExpr : NumExpr Bool := .mul (.leaf false) (.leaf true)

private def operand (coefficient value : ℕ → Dig) (b : Bool) : ℕ → Dig :=
  if b then value else coefficient

/-- The digit of a signed product, or zero when the descriptor contributes nothing. -/
noncomputable def descriptorTermDigit (q : DescriptorTermQuery) (coefficient value : ℕ → Dig) :
    Dig := if q.enabled then
  let digit := NumCtx.dig (operand coefficient value) ⟨.main descriptorProductExpr, q.place, 0⟩
  if q.negative then negDig digit else digit
else zeroDig

/-- The guarded signed-product procedure. A request at operand zero reads the coefficient,
and operand one reads the value of the descriptor's port. -/
@[expose] noncomputable def descriptorTermProc :
    Proc encDescriptorTermQuery encNumReq encDig encDig :=
  let input := budget_id (enc := encDescriptorTermQuery) (BigOLe.refl _)
  let pair := fst encDescriptorTermQuery encDig
  let k := ((NumNode.main descriptorProductExpr).proc.comap
    (fun q : DescriptorTermQuery => (q.place, 0))
    (budget_prod (encDescriptorTermQuery_place_budget input) (budget_const 0))).map
    (fun (q, r) => if q.negative then negDig r else r)
    (budget_ite (encDescriptorTermQuery_negative_budget pair)
      (budget_finite negDig (snd encDescriptorTermQuery encDig))
      (snd encDescriptorTermQuery encDig))
  k.guard zeroDig (encDescriptorTermQuery_enabled_budget input)

private theorem answer_descriptorProduct (coefficient value : ℕ → Dig) (p : ℕ)
    (b : Bool) (t : ℕ) :
    NumCtx.answer (operand coefficient value) ⟨.main descriptorProductExpr, p, 0⟩ (some (b, t)) =
      operand coefficient value b t := by
  cases b <;> (rw [NumCtx.answer_some _ _ rfl]; exact NumCtx.dig_leaf ..)

/-- Only contributing descriptors need operand answers. The empty request of multiplication
has the zero answer. -/
theorem run_descriptorTermProc {S : Type} (q : DescriptorTermQuery) (coefficient value : ℕ → Dig)
    (oracle : Option (Bool × ℕ) → S → Dig × S) (s : S)
    (hcoeff : q.enabled → ∀ t, oracle (some (false, t)) s = (coefficient t, s))
    (hvalue : q.enabled → ∀ t, oracle (some (true, t)) s = (value t, s))
    (hnoop : q.enabled → oracle none s = (zeroDig, s)) :
    (descriptorTermProc.script q).run oracle s = (descriptorTermDigit q coefficient value, s) := by
  unfold descriptorTermProc
  rw [Proc.run_guard]
  by_cases he : q.enabled
  · have hprod := NumCtx.run_proc (operand coefficient value)
      (c := ⟨.main descriptorProductExpr, q.place, 0⟩) (oracle := oracle) (s := s) rfl (by
        rintro (_ | ⟨b, t⟩)
        · rw [NumCtx.answer_none]
          exact hnoop he
        · rw [answer_descriptorProduct]
          cases b
          · exact hcoeff he t
          · exact hvalue he t)
    simp only [he, ↓reduceIte, descriptorTermDigit, Proc.script_map, Script.run_bind,
      Proc.script_comap, hprod, Script.run_ret]
  · simp [he, descriptorTermDigit]

/-- The arithmetic guard saves exactly the multiplication frames of a contributing term. -/
theorem descriptorTermProc_saves {q : DescriptorTermQuery} {z : descriptorTermProc.Z}
    {r : Option (Bool × ℕ)} (h : descriptorTermProc.Saves q z r) :
    q.enabled ∧ (NumNode.main descriptorProductExpr).proc.Saves (q.place, 0) z r := by
  unfold descriptorTermProc Proc.guard at h
  by_cases he : q.enabled
  · exact ⟨he, by simpa only [he, ↓reduceIte, Proc.map, Proc.comap] using h⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h

private theorem descriptorTermProc_some_bounds {q : DescriptorTermQuery}
    {z : descriptorTermProc.Z} {b : Bool} {t : ℕ}
    (h : descriptorTermProc.Saves q z (some (b, t))) :
    (descriptorTermProc.enc z).length + 64 * t ≤
      (NumNode.main descriptorProductExpr).slack + 64 * q.place ∧ t ≤ q.place + 20 := by
  obtain ⟨_, hs⟩ := descriptorTermProc_saves h
  obtain ⟨child, hchild, hlen, hplace⟩ := NumNode.length_saves_some_le hs
  have clock : child.clock = t := by
    cases b <;> cases hchild <;> rfl
  rw [clock] at hlen
  exact ⟨hlen, (le_max_left _ _).trans hplace⟩

/-- A comparison tag with no payload, or a right tag followed by a multiplication request. -/
abbrev encComparedTermRequest : Unit ⊕ Option (Bool × ℕ) ↪ List Bool := encSum encUnit encNumReq

/-- A tag followed by the endpoint equality bit or by a signed digit. -/
noncomputable abbrev encComparedTermAnswer : Bool ⊕ Dig ↪ List Bool := encSum encBool encDig

private noncomputable def comparedTermOperands :
    Proc encDescriptorTermQuery encComparedTermRequest encComparedTermAnswer encDig :=
  (descriptorTermProc.mapAsk (fun (_, req) => Sum.inr req)
      (budget_sumInr (snd encDescriptorTermQuery encNumReq))).mapAns
    (Sum.elim (fun _ => zeroDig) id) (sumElim (budget_const zeroDig) (budget_id (.refl _)))

private noncomputable def compareThenTerm :
    Proc encDescriptorTermQuery encComparedTermRequest encComparedTermAnswer encDig :=
  comparedTermOperands.askGuard (.inl ()) zeroDig (Sum.elim id (fun _ => false))
    (sumElim (budget_id (.refl _)) (budget_const false))

/-- Use the local inclusion flag before asking for endpoint equality. A matching endpoint starts
the signed product directly. A disabled query or a nonmatching endpoint returns zero. -/
noncomputable def comparedDescriptorTermProc :
    Proc encDescriptorTermQuery encComparedTermRequest encComparedTermAnswer encDig :=
  compareThenTerm.guard zeroDig (encDescriptorTermQuery_enabled_budget (budget_id (.refl _)))

/-- A locally enabled term first asks for endpoint equality. -/
theorem comparedDescriptorTermProc_initial (q : DescriptorTermQuery) (h : q.enabled) :
    comparedDescriptorTermProc.view (q, comparedDescriptorTermProc.start q, none) =
      .inl (comparedDescriptorTermProc.start q, .inl ()) := by
  simpa only [comparedDescriptorTermProc, Proc.guard, h, ↓reduceIte, compareThenTerm] using
    comparedTermOperands.askGuard_initial (.inl ()) zeroDig (Sum.elim id (fun _ => false))
      (sumElim (budget_id (.refl _)) (budget_const false)) q

/-- The state is restored when the comparison and product replies restore it. The comparison
is needed only when the query is locally enabled. A match needs operand replies up to
`q.place + 20`, together with the multiplication procedure's empty request. -/
theorem run_comparedDescriptorTermProc {S : Type} (q : DescriptorTermQuery) (sameEndpoint : Bool)
    (coefficient value : ℕ → Dig)
    (oracle : (Unit ⊕ Option (Bool × ℕ)) → S → (Bool ⊕ Dig) × S) (s : S)
    (hcompare : q.enabled → oracle (.inl ()) s = (.inl sameEndpoint, s))
    (hcoeff : q.enabled → sameEndpoint → ∀ t ≤ q.place + 20,
      oracle (.inr (some (false, t))) s = (.inr (coefficient t), s))
    (hvalue : q.enabled → sameEndpoint → ∀ t ≤ q.place + 20,
      oracle (.inr (some (true, t))) s = (.inr (value t), s))
    (hnoop : q.enabled → sameEndpoint → oracle (.inr none) s = (.inr zeroDig, s)) :
    (comparedDescriptorTermProc.script q).run oracle s =
      (descriptorTermDigit { q with enabled := q.enabled && sameEndpoint } coefficient value,
        s) := by
  rw [comparedDescriptorTermProc, Proc.run_guard]
  by_cases he : q.enabled
  · rw [ite_eq_left he]
    rw [compareThenTerm, Proc.askGuard_script, Script.run_ask, hcompare he]
    cases sameEndpoint with
    | false =>
      simp only [Sum.elim_inl, id_eq, Bool.false_eq_true, ↓reduceIte,
        Script.run_ret, Bool.and_false, descriptorTermDigit]
    | true =>
      simp only [Sum.elim_inl, id_eq, ↓reduceIte, Bool.and_true]
      let read (r : Unit ⊕ Option (Bool × ℕ)) (t : S) :=
        let reply := oracle r t
        (reply.1.elim (fun _ => zeroDig) id, reply.2)
      change (comparedTermOperands.script q).run oracle s = _
      rw [comparedTermOperands, Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
      change ((descriptorTermProc.script q).mapAsk Sum.inr).run read s = _
      rw [Proc.run_mapAsk Sum.inr _ (oracle := fun r => read (.inr r)) (fun _ _ => rfl)]
      let reply (r : Option (Bool × ℕ)) (s' : S) :=
        (r.elim zeroDig (fun (b, t) => operand coefficient value b t), s')
      have hrun := descriptorTermProc.runsTo_raw q reply s
      rw [run_descriptorTermProc q coefficient value reply s
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)] at hrun
      refine (descriptorTermProc.runsTo_raw q (fun r => read (.inr r)) s).unique
        (hrun.congr (Inv := (· = s)) ?_ rfl).1
      rintro z (_ | ⟨b, t⟩) _ hs rfl
      · exact ⟨by simp [reply, read, hnoop he rfl], rfl⟩
      · have ht := (descriptorTermProc_some_bounds hs).2
        refine ⟨?_, rfl⟩
        cases b
        · simp [reply, read, operand, hcoeff he rfl t ht]
        · simp [reply, read, operand, hvalue he rfl t ht]
  · simp [he, descriptorTermDigit]

/-- Comparison saves an empty frame. Each multiplication request saves one tag and a frame
whose length is bounded by a fixed constant plus `64 * q.place`. A live operand
keeps its digit place in the budget by charging `64 * t` of this bound to its child. -/
theorem comparedDescriptorTermProc_saves {q : DescriptorTermQuery}
    {z : comparedDescriptorTermProc.Z} {r : Unit ⊕ Option (Bool × ℕ)}
    (h : comparedDescriptorTermProc.Saves q z r) :
    q.enabled ∧
      ((r = .inl () ∧ (comparedDescriptorTermProc.enc z).length = 0) ∨
        ∃ req, r = .inr req ∧
          (comparedDescriptorTermProc.enc z).length ≤ (NumNode.main descriptorProductExpr).slack +
            64 * q.place + 1 ∧
          ∀ b t, req = some (b, t) → t ≤ q.place + 20 ∧
            (comparedDescriptorTermProc.enc z).length + 64 * t ≤
              (NumNode.main descriptorProductExpr).slack + 64 * q.place + 1) := by
  change (if q.enabled then compareThenTerm.Saves q z r else False) at h
  by_cases he : q.enabled
  · refine ⟨he, ?_⟩
    rw [ite_eq_left he] at h
    rcases Proc.askGuard_saves comparedTermOperands (.inl ()) zeroDig (Sum.elim id (fun _ => false))
        (sumElim (budget_id (.refl _)) (budget_const false)) h with h | ⟨frame, hs, hlen⟩
    · exact .inl h
    · obtain ⟨req, hs, rfl⟩ :
          ∃ req, descriptorTermProc.Saves q frame req ∧ r = .inr req := hs
      change (comparedDescriptorTermProc.enc z).length = (descriptorTermProc.enc frame).length + 1
        at hlen
      rw [hlen]
      cases req with
      | none =>
        exact .inr ⟨none, rfl,
          Nat.add_le_add_right (NumNode.length_saves_none_le (descriptorTermProc_saves hs).2) 1,
          by simp⟩
      | some req =>
        obtain ⟨b, t⟩ := req
        obtain ⟨hpay, hplace⟩ := descriptorTermProc_some_bounds hs
        refine .inr ⟨some (b, t), rfl,
          Nat.add_le_add_right ((Nat.le_add_right ..).trans hpay) 1, ?_⟩
        rintro _ _ eq
        cases eq
        exact ⟨hplace, by omega⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h

private theorem streamVal_descriptorProduct (coefficient value : ℕ → Dig)
    {a v : ℝ} (ha : (streamVal fun t => (coefficient t).val) = a)
    (hv : (streamVal fun t => (value t).val) = v) (ha1 : |a| ≤ 1) (hv1 : |v| ≤ 1) :
    (streamVal fun t => (NumCtx.dig (operand coefficient value)
      ⟨.main descriptorProductExpr, t, 0⟩).val) = a * v := by
  have hvalid : descriptorProductExpr.Valid (fun b => streamVal fun t =>
      (operand coefficient value b t).val) := by
    change |streamVal (fun t => (coefficient t).val)| ≤ 1 ∧
      |streamVal (fun t => (value t).val)| ≤ 1
    rw [ha, hv]
    exact ⟨ha1, hv1⟩
  rw [NumExpr.streamVal_dig _ hvalid]
  exact congrArg₂ (· * ·) ha hv

private theorem negativeTerm_abs_coef {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (τ : RowTask P HP) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (sign : Bool) (k : ℕ) (line : Option (LineIx (Fin (HP.m + 1)))) :
    (if sign == lineNegative line then (-1 : ℝ) else 1) * |termCoef ζ τ k line| =
      (if sign then 1 else -1) * termCoef ζ τ k line := by
  cases line with
  | none => cases sign <;> simp [lineNegative, termCoef, abs_of_nonneg hζ]
  | some ix =>
    cases ix <;> cases sign <;>
      simp [lineNegative, termCoef, lineSign, abs_of_nonneg (lineScale_nonneg _ _)]

open Classical in
/-- The procedure's digit stream represents the descriptor's signed contribution. To use
port values in unit `2 ^ c`, choose clamp constant `c + 4 + margin`. -/
theorem descriptorTermDigit_value {P N : ℕ} [Fact P.Prime] [NeZero N]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (ports : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP) (D : Desc HP.m)
    (ζBits c margin : ℕ) {M j : ℕ} (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2)
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hcap : lineCap HP ≤ 2 ^ c) (value : ℕ → Dig) :
    let d := dyadicSlack (groups M) j
    let b := c + 4 + margin
    let v := ports.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d)
      (D.move τ p.walk M d σ) x (D.ports N)
    let enabled := decide (D.pos ports p τ M d σ x = some y ∧ ν = D.kind.signal)
    let coefficient t := descriptorScaleDigit ζBits margin (D.scaleQuery P τ.frame.a p.walk M d t)
    (enabled → (E (D.budget τ.frame.a M d)).Shaped) →
    (enabled → (2 : ℝ) ^ c * streamVal (fun t => (value t).val) = v) →
    clampRange b M j * streamVal (fun t =>
      (descriptorTermDigit ⟨enabled, D.negativeTerm τ.frame.a d, t⟩ coefficient value).val) =
        if D.pos ports p τ M d σ x = some y then D.val ports p τ M d σ x ν else 0 := by
  intro d b v enabled coefficient hE hv
  by_cases he : D.pos ports p τ M d σ x = some y ∧ ν = D.kind.signal
  · have he' : enabled := decide_eq_true he
    obtain ⟨hpos, hsignal⟩ := he
    have hD : D.Admissible p τ M d := by
      unfold Desc.pos at hpos
      split at hpos
      · exact ‹D.Admissible p τ M d ∧ _›.1
      · cases hpos
    let k := D.exponent τ.frame.a d
    let L := D.line τ.frame.a d
    let r := 4 + margin + 3 * d
    let w := 8 * D.steps p.walk τ.frame.a M d
    obtain ⟨hc, hcn⟩ := descriptorScaleDigit_value τ p ζBits margin D hD hζ
    have hvn : |(streamVal fun t => (value t).val)| ≤ 1 := by
      have hmem : v ∈ Set.Icc 0 (lineCap HP) :=
        ports.termVal_mem τ (hE he') L (D.move τ p.walk M d σ) x (D.ports N)
      have hbound : |v| ≤ (2 : ℝ) ^ c := by rw [abs_of_nonneg hmem.1]; exact hmem.2.trans hcap
      rw [← hv he', abs_mul, abs_of_nonneg (by positivity)] at hbound
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ c)).mp
        (by simpa only [mul_one] using hbound)
    have hprod := streamVal_descriptorProduct coefficient value rfl rfl hcn hvn
    have hζ0 : 0 ≤ p.ζ := by rw [hζ]; positivity
    have hsgn : (if D.negativeTerm τ.frame.a d then (-1 : ℝ) else 1) * |termCoef p.ζ τ k L| =
        (if D.sign then 1 else -1) * termCoef p.ζ τ k L :=
      negativeTerm_abs_coef τ hζ0 D.sign k L
    have hs : (streamVal fun t =>
        (descriptorTermDigit ⟨enabled, D.negativeTerm τ.frame.a d, t⟩ coefficient value).val) =
        (if D.negativeTerm τ.frame.a d then (-1 : ℝ) else 1) *
          ((streamVal fun t => (coefficient t).val) * streamVal (fun t => (value t).val)) := by
      cases hneg : D.negativeTerm τ.frame.a d
      · simpa only [descriptorTermDigit, he', hneg, Bool.false_eq_true, ↓reduceIte, one_mul] using
          hprod
      · simpa only [descriptorTermDigit, he', hneg, ↓reduceIte, neg_one_mul, streamVal_negDig] using
          congrArg Neg.neg hprod
    rw [hs, ite_eq_left hpos, Desc.val, ite_eq_left hsignal]
    change (_ * (_ * ((streamVal fun t => (coefficient t).val) * _))) = _
    have hcoeff : (streamVal fun t => (coefficient t).val) =
        |termCoef p.ζ τ k L| / (2 : ℝ) ^ (r + w) := hc
    rw [hcoeff]
    rw [show (streamVal fun t => (value t).val) = v / (2 : ℝ) ^ c from
      (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact hv he')]
    have hunit : clampRange b M j = (2 : ℝ) ^ c * 2 ^ r := by
      change (2 : ℝ) ^ (c + 4 + margin + 3 * d) = 2 ^ c * 2 ^ r
      rw [← pow_add]
      congr 1
      dsimp only [r]
      omega
    rw [hunit, pow_add (2 : ℝ) r w]
    have hscale : (2 : ℝ) ^ c * 2 ^ r *
        ((if D.negativeTerm τ.frame.a d then (-1 : ℝ) else 1) *
          (|termCoef p.ζ τ k L| / (2 ^ r * 2 ^ w) * (v / 2 ^ c))) =
        ((if D.negativeTerm τ.frame.a d then (-1 : ℝ) else 1) * |termCoef p.ζ τ k L|) *
          v / 2 ^ w := by
      field_simp
    rw [hscale, hsgn]
    change _ = (2 ^ w)⁻¹ * ((if D.sign then 1 else -1) * (termCoef p.ζ τ k L * v))
    ring
  · have hd : enabled = false := decide_eq_false he
    simp only [descriptorTermDigit, hd, Bool.false_eq_true, ↓reduceIte, streamVal, zeroDig,
      Int.cast_zero, zero_div, tsum_zero, mul_zero]
    split
    · rename_i hpos
      rw [Desc.val, ite_eq_right (fun h => he ⟨hpos, h⟩)]
    · rfl

end Matrix.HierarchyParams.H4RankEnvironment
