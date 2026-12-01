/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Script
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures

A procedure of a recursion with calls: its frames, the answer on a frame and a returned value, in
linear space, and the script that it follows. Procedures are composed in sequence and by loops.
At the boundary of two parts they make an empty request, so that the answer of a composed procedure
is that of one of its parts.

## Main definitions

* `Turing.MultiTapeTM.Proc`: procedures.
* `Turing.MultiTapeTM.Proc.ask`, `Turing.MultiTapeTM.Proc.seq`, `Turing.MultiTapeTM.Proc.loop`: a
  request, sequence and loops.
* `Turing.MultiTapeTM.Proc.map`, `Turing.MultiTapeTM.Proc.comap`,
  `Turing.MultiTapeTM.Proc.mapAsk`: change of the result, the parameters and the requests.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

/-- A procedure with parameters `Par`, requests `Q`, answers `β` and results `R`. -/
structure Proc {Par Q β R : Type} (encP : Par ↪ List Bool) (encQ : Q ↪ List Bool)
    (encB : β ↪ List Bool) (encR : R ↪ List Bool) where
  /-- The frames. -/
  Z : Type
  /-- The encoding of the frames. -/
  enc : Z ↪ List Bool
  /-- The first frame. -/
  start : Par → Z
  /-- The answer on a frame and a returned value. -/
  view : Par × (Z × Option β) → (Z × Q) ⊕ R
  /-- The script. -/
  script : Par → Script Q β R
  /-- The frames that are saved at a request. -/
  Saves : Par → Z → Q → Prop
  /-- The results that are possible, for any answers. -/
  Res : Par → R → Prop
  start_space : ComputableInSpace start encP enc fun p => (encP p).length
  view_space : ComputableInSpace view (encPair encP (encPair enc (encOption encB)))
    (encSum (encPair enc encQ) encR) fun p => (encPair encP (encPair enc (encOption encB)) p).length
  follows : ∀ p, Script.Follows (fun c => view (p, c)) (Saves p) (script p) (start p, none)
  all : ∀ p, (script p).All (Res p)

namespace Proc

variable {Par Q β R R' ι : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool} {encR' : R' ↪ List Bool} {encI : ι ↪ List Bool}

/-- A request, and a function of the answer. -/
@[expose] def ask (q : Par → Q) (f : Par × β → R)
    (hq : ComputableInSpace q encP encQ fun p => (encP p).length)
    (hf : ComputableInSpace f (encPair encP encB) encR fun p => (encPair encP encB p).length) :
    Proc encP encQ encB encR where
  Z := Unit
  enc := encUnit
  start _ := ()
  view := fun (p, _, o) => o.elim (.inl ((), q p)) fun b => .inr (f (p, b))
  script p := .ask (q p) fun b => .ret (f (p, b))
  Saves p _ q' := q' = q p
  Res p r := ∃ b, r = f (p, b)
  start_space := budget_const ()
  view_space := by
    have h := optionElimSnd (encE := encSum (encPair encUnit encQ) encR)
      (f := fun p => Sum.inl ((), q p)) (g := fun p : Par × β => Sum.inr (f p))
      (budget_sumInl (budget_prod (budget_const ()) hq)) (budget_sumInr hf)
    exact budget_comp_linear h (budget_prod (fst encP (encPair encUnit (encOption encB)))
      (snd encP (encPair encUnit (encOption encB))).snd')
  follows p := ⟨(), rfl, rfl, fun _ => rfl⟩
  all _ b := ⟨b, rfl⟩

/-- The answer of a procedure that may not have started. -/
@[expose] def again (k : Proc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    (k.Z × Q) ⊕ R :=
  z.elim (k.view (x, (k.start x, none))) fun z => k.view (x, (z, o))

theorem again_eq (k : Proc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    again k x z o = k.view (x, z.elim (k.start x, none) fun z => (z, o)) := by
  cases z <;> rfl

theorem again_space (k : Proc encP encQ encB encR) :
    ComputableInSpace (fun p : (Par × Option β) × Option k.Z => again k p.1.1 p.2 p.1.2)
      (encPair (encPair encP (encOption encB)) (encOption k.enc)) (encSum (encPair k.enc encQ) encR)
      fun p => (encPair (encPair encP (encOption encB)) (encOption k.enc) p).length := by
  have hx := fst encP (encOption encB)
  have h₁ := budget_comp_linear k.view_space (budget_prod hx
    (budget_prod (budget_comp_linear k.start_space hx) (budget_const none)))
  have hp := fst (encPair encP (encOption encB)) k.enc
  have h₂ := budget_comp_linear k.view_space (budget_prod hp.fst'
    (budget_prod (snd (encPair encP (encOption encB)) k.enc) hp.snd'))
  exact optionElimSnd h₁ h₂

/-- The script of two procedures in sequence. -/
@[expose] def seqScript (noop : Q) (p : Script Q β R) (k : R → Script Q β R') : Script Q β R' :=
  p.bind fun r => .ask noop fun _ => k r

section Seq

variable (p : Proc encP encQ encB encR) (k : Proc (encPair encP encR) encQ encB encR') (noop : Q)

/-- The answer of a sequence in its first part. -/
@[expose] def seqFst : ((p.Z × Q) ⊕ R) → ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  Sum.elim (fun q => .inl (.inl q.1, q.2)) fun r => .inl (.inr (r, none), noop)

/-- The answer of a sequence in its second part. -/
@[expose] def seqSnd (p : Proc encP encQ encB encR) (k : Proc (encPair encP encR) encQ encB encR')
    (q : R × ((k.Z × Q) ⊕ R')) : ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  q.2.elim (fun q' => .inl (.inr (q.1, some q'.1), q'.2)) .inr

/-- Two procedures in sequence. -/
@[expose] def seq : Proc encP encQ encB encR' where
  Z := p.Z ⊕ R × Option k.Z
  enc := encSum p.enc (encPair encR (encOption k.enc))
  start x := .inl (p.start x)
  view := fun (x, z, o) => z.elim (fun z => seqFst p k noop (p.view (x, (z, o)))) fun y =>
    seqSnd p k (y.1, again k (x, y.1) y.2 o)
  script x := seqScript noop (p.script x) fun r => k.script (x, r)
  Saves x z q := z.elim (fun z => p.Saves x z q) fun y => p.Res x y.1 ∧
    ((y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q)
  Res x r' := ∃ r, p.Res x r ∧ k.Res (x, r) r'
  start_space := budget_sumInl p.start_space
  view_space := by
    have h₁ : ComputableInSpace (seqFst p k noop) (encSum (encPair p.enc encQ) encR)
        (encSum (encPair (encSum p.enc (encPair encR (encOption k.enc))) encQ) encR')
        fun q => (encSum (encPair p.enc encQ) encR q).length :=
      sumElim (budget_sumInl (budget_prod (budget_sumInl (fst p.enc encQ)) (snd p.enc encQ)))
        (budget_sumInl (budget_prod (budget_sumInr (budget_prod (budget_id (.refl _))
          (budget_const none))) (budget_const noop)))
    have h₂ : ComputableInSpace (seqSnd p k) (encPair encR (encSum (encPair k.enc encQ) encR'))
        (encSum (encPair (encSum p.enc (encPair encR (encOption k.enc))) encQ) encR')
        fun q => (encPair encR (encSum (encPair k.enc encQ) encR') q).length := by
      have hr := fst encR (encPair k.enc encQ)
      have hq := snd encR (encPair k.enc encQ)
      exact sumElimSnd (budget_sumInl (budget_prod (budget_sumInr (budget_prod hr
        (budget_optionSome hq.fst'))) hq.snd')) (budget_sumInr (snd encR encR'))
    have hc := fst (encPair encP (encOption encB)) p.enc
    have hb₁ := budget_comp_linear h₁ (budget_comp_linear p.view_space (budget_prod hc.fst'
      (budget_prod (snd (encPair encP (encOption encB)) p.enc) hc.snd')))
    have hd := fst (encPair encP (encOption encB)) (encPair encR (encOption k.enc))
    have hy := snd (encPair encP (encOption encB)) (encPair encR (encOption k.enc))
    have hb₂ := budget_comp_linear h₂ (budget_prod hy.fst' (budget_comp_linear k.again_space
      (budget_prod (budget_prod (budget_prod hd.fst' hy.fst') hd.snd') hy.snd')))
    have hx := fst encP (encPair (encSum p.enc (encPair encR (encOption k.enc))) (encOption encB))
    have hz := snd encP (encPair (encSum p.enc (encPair encR (encOption k.enc))) (encOption encB))
    exact budget_comp_linear (sumElimSnd hb₁ hb₂) (budget_prod (budget_prod hx hz.snd') hz.fst')
  follows x := by
    have hk (r : R) (hr : p.Res x r) (c : Option k.Z × Option β) (q : Script Q β R')
        (hq : Script.Follows (fun c => k.view ((x, r), c)) (k.Saves (x, r)) q
          (c.1.elim (k.start (x, r), none) fun z => (z, c.2))) :
        Script.Follows (fun c : (p.Z ⊕ R × Option k.Z) × Option β =>
          c.1.elim (fun z => seqFst p k noop (p.view (x, (z, c.2)))) fun y =>
            seqSnd p k (y.1, again k (x, y.1) y.2 c.2))
          (fun z q => z.elim (fun z => p.Saves x z q) fun y => p.Res x y.1 ∧
            ((y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q))
          q (.inr (r, c.1), c.2) := by
      induction q generalizing c with
      | ret v =>
        have hq' : k.view _ = _ := hq
        simp only [Script.Follows, Sum.elim_inr, seqSnd, again_eq, hq']
      | ask q next ih =>
        obtain ⟨z, hz, hS, hnext⟩ := hq
        refine ⟨.inr (r, some z), ?_, ⟨hr, .inr ⟨z, rfl, hS⟩⟩, fun b => ih b (some z, some b) ?_⟩
        · simp only [Sum.elim_inr, seqSnd, again_eq, hz, Sum.elim_inl]
        · exact hnext b
    have hp (c : p.Z × Option β) (q : Script Q β R) (hres : q.All (p.Res x))
        (hq : Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c) :
        Script.Follows (fun c : (p.Z ⊕ R × Option k.Z) × Option β =>
          c.1.elim (fun z => seqFst p k noop (p.view (x, (z, c.2)))) fun y =>
            seqSnd p k (y.1, again k (x, y.1) y.2 c.2))
          (fun z q => z.elim (fun z => p.Saves x z q) fun y => p.Res x y.1 ∧
            ((y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q))
          (seqScript noop q fun r => k.script (x, r)) (.inl c.1, c.2) := by
      induction q generalizing c with
      | ret r =>
        have hq' : p.view _ = _ := hq
        refine ⟨.inr (r, none), ?_, ⟨hres, .inl ⟨rfl, rfl⟩⟩, fun b => hk r hres (none, some b) _ ?_⟩
        · simp only [Sum.elim_inl, seqFst, hq', Sum.elim_inr]
        · exact k.follows (x, r)
      | ask q next ih =>
        obtain ⟨z, hz, hS, hnext⟩ := hq
        refine ⟨.inl z, ?_, hS, fun b => ih b (z, some b) (hres b) (hnext b)⟩
        simp only [Sum.elim_inl, seqFst, hz]
    exact hp (p.start x, none) _ (p.all x) (p.follows x)
  all x := (p.all x).bind fun r hr _ => (k.all (x, r)).mono fun r' hr' => ⟨r, hr, hr'⟩

end Seq

/-! ### Change of the result, the parameters and the requests -/

section Map

/-- The script with another result. -/
@[expose] def mapScript (f : R → R') (p : Script Q β R) : Script Q β R' :=
  p.bind fun r => .ret (f r)

/-- A function of the result. -/
@[expose] def map (p : Proc encP encQ encB encR) (f : Par × R → R')
    (hf : ComputableInSpace f (encPair encP encR) encR' fun q => (encPair encP encR q).length) :
    Proc encP encQ encB encR' where
  Z := p.Z
  enc := p.enc
  start := p.start
  view x := (p.view x).elim .inl fun r => .inr (f (x.1, r))
  script x := mapScript (fun r => f (x, r)) (p.script x)
  Saves := p.Saves
  Res x r' := ∃ r, p.Res x r ∧ r' = f (x, r)
  start_space := p.start_space
  view_space := by
    have h := sumElimSnd (encE := encSum (encPair p.enc encQ) encR')
      (f := fun q : Par × (p.Z × Q) => Sum.inl q.2) (g := fun q : Par × R => Sum.inr (f q))
      (budget_sumInl (snd encP (encPair p.enc encQ))) (budget_sumInr hf)
    exact budget_comp_linear h (budget_prod (fst encP (encPair p.enc (encOption encB)))
        p.view_space)
  follows x := by
    have h (q : Script Q β R) : ∀ c, Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c →
        Script.Follows (fun c => (p.view (x, c)).elim .inl fun r => .inr (f (x, r))) (p.Saves x)
          (mapScript (fun r => f (x, r)) q) c := by
      induction q with
      | ret r =>
        intro c hq
        have hq' : p.view (x, c) = .inr r := hq
        simp only [mapScript, Script.bind, Script.Follows, hq', Sum.elim_inr]
      | ask q next ih =>
        rintro c ⟨z, hz, hS, hn⟩
        exact ⟨z, by simp only [hz, Sum.elim_inl], hS, fun b => ih b _ (hn b)⟩
    exact h _ _ (p.follows x)
  all x := (p.all x).bind fun r hr => ⟨r, hr, rfl⟩

/-- A function of the parameters. -/
@[expose] def comap {Par' : Type} {encP' : Par' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par' → Par) (hf : ComputableInSpace f encP' encP fun x => (encP' x).length) :
    Proc encP' encQ encB encR where
  Z := p.Z
  enc := p.enc
  start x := p.start (f x)
  view x := p.view (f x.1, x.2)
  script x := p.script (f x)
  Saves x := p.Saves (f x)
  Res x := p.Res (f x)
  start_space := budget_comp_linear p.start_space hf
  view_space := budget_comp_linear p.view_space (budget_prod
    (budget_comp_linear hf (fst encP' (encPair p.enc (encOption encB))))
    (snd encP' (encPair p.enc (encOption encB))))
  follows x := p.follows (f x)
  all x := p.all (f x)

/-- The script with other requests. -/
@[expose] def askScript {Q' : Type} (f : Q → Q') : Script Q β R → Script Q' β R
  | .ret r => .ret r
  | .ask q next => .ask (f q) fun b => askScript f (next b)

/-- A function of the requests. -/
@[expose] def mapAsk {Q' : Type} {encQ' : Q' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par × Q → Q')
    (hf : ComputableInSpace f (encPair encP encQ) encQ' fun q => (encPair encP encQ q).length) :
    Proc encP encQ' encB encR where
  Z := p.Z
  enc := p.enc
  start := p.start
  view x := (p.view x).elim (fun q => .inl (q.1, f (x.1, q.2))) .inr
  script x := askScript (fun q => f (x, q)) (p.script x)
  Saves x z q' := ∃ q, p.Saves x z q ∧ q' = f (x, q)
  Res := p.Res
  start_space := p.start_space
  view_space := by
    have hx := fst encP (encPair p.enc encQ)
    have hq := snd encP (encPair p.enc encQ)
    have h := sumElimSnd (encE := encSum (encPair p.enc encQ') encR)
      (f := fun q : Par × (p.Z × Q) => Sum.inl (q.2.1, f (q.1, q.2.2)))
      (g := fun q : Par × R => Sum.inr q.2)
      (budget_sumInl (budget_prod hq.fst' (budget_comp_linear hf (budget_prod hx hq.snd'))))
      (budget_sumInr (snd encP encR))
    exact budget_comp_linear h (budget_prod (fst encP (encPair p.enc (encOption encB)))
        p.view_space)
  follows x := by
    have h (q : Script Q β R) : ∀ c, Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c →
        Script.Follows (fun c => (p.view (x, c)).elim (fun q => .inl (q.1, f (x, q.2))) .inr)
          (fun z q' => ∃ q, p.Saves x z q ∧ q' = f (x, q)) (askScript (fun q => f (x, q)) q) c := by
      induction q with
      | ret r =>
        intro c hq
        have hq' : p.view (x, c) = .inr r := hq
        simp only [askScript, Script.Follows, hq', Sum.elim_inr]
      | ask q next ih =>
        rintro c ⟨z, hz, hS, hn⟩
        exact ⟨z, by simp only [hz, Sum.elim_inl], ⟨q, hS, rfl⟩, fun b => ih b _ (hn b)⟩
    exact h _ _ (p.follows x)
  all x := by
    have h (q : Script Q β R) (hq : q.All (p.Res x)) : (askScript (fun q => f (x, q)) q).All
        (p.Res x) := by
      induction q with
      | ret r => exact hq
      | ask q next ih => exact fun b => ih b (hq b)
    exact h _ (p.all x)

end Map

/-! ### Loops -/

/-- The script of a loop: the rounds of a list, with an empty request between two of them. -/
@[expose] def loopScript (noop : Q) (p : R → ι → Script Q β R) : R → List ι → Script Q β R
  | r, [] => .ret r
  | r, [i] => p r i
  | r, i :: j :: L => seqScript noop (p r i) fun r' => loopScript noop p r' (j :: L)

section Loop

variable (p : Proc (encPair encP (encPair encR encI)) encQ encB encR) (noop : Q)
  (next : Par × ι → Option ι)

/-- The answer of a loop, from that of a round. -/
@[expose] def loopAns (p : Proc (encPair encP (encPair encR encI)) encQ encB encR) (noop : Q)
    (next : Par × ι → Option ι) : (Par × R × ι) × ((p.Z × Q) ⊕ R) →
      (Option ((R × ι) × Option p.Z) × Q) ⊕ R :=
  fun ((x, ri), a) => a.elim (fun (z, q) => .inl (some (ri, some z), q)) fun r =>
    (next (x, ri.2)).elim (.inr r) fun j => .inl (some ((r, j), none), noop)

theorem loopAns_space
    (hnext : ComputableInSpace next (encPair encP encI) (encOption encI)
      fun x => (encPair encP encI x).length) :
    ComputableInSpace (loopAns p noop next)
      (encPair (encPair encP (encPair encR encI)) (encSum (encPair p.enc encQ) encR))
      (encSum (encPair (encOption (encPair (encPair encR encI) (encOption p.enc))) encQ) encR)
      fun q => (encPair (encPair encP (encPair encR encI)) (encSum (encPair p.enc encQ) encR)
        q).length := by
  have hc := fst (encPair encP (encPair encR encI)) (encPair p.enc encQ)
  have hq := snd (encPair encP (encPair encR encI)) (encPair p.enc encQ)
  have h₁ := budget_sumInl (encC := encR) (budget_prod (budget_optionSome (budget_prod hc.snd'
    (budget_optionSome hq.fst'))) hq.snd')
  have hd := fst (encPair encP (encPair encR encI)) encR
  have hr := snd (encPair encP (encPair encR encI)) encR
  have h := optionElimSnd (encP := encR) (encA := encI)
    (encE := encSum (encPair (encOption (encPair (encPair encR encI) (encOption p.enc))) encQ) encR)
    (f := fun r => Sum.inr r) (g := fun q : R × ι => Sum.inl (some (q, none), noop))
    (budget_sumInr (budget_id (.refl _)))
    (budget_sumInl (budget_prod (budget_optionSome (budget_prod (budget_id (.refl _))
      (budget_const none))) (budget_const noop)))
  have h₂ := budget_comp_linear h (budget_prod hr
    (budget_comp_linear hnext (budget_prod hd.fst' hd.snd'.snd')))
  exact sumElimSnd h₁ h₂

/-- **A loop.** The rounds are those of the list `items x`, which `first` and `next` enumerate. -/
@[expose] def loop (init : Par → R) (first : Par → Option ι) (items : Par → List ι)
    (hinit : ComputableInSpace init encP encR fun x => (encP x).length)
    (hfirst : ComputableInSpace first encP (encOption encI) fun x => (encP x).length)
    (hnext : ComputableInSpace next (encPair encP encI) (encOption encI)
      fun x => (encPair encP encI x).length)
    (hf : ∀ x, first x = (items x).head?)
    (hn : ∀ x L i L', items x = L ++ i :: L' → next (x, i) = L'.head?) (Inv : Par → Option ι → R →
      Prop)
    (hI : ∀ x, Inv x (items x).head? (init x))
    (hs : ∀ x L i L' r r', items x = L ++ i :: L' → Inv x (some i) r → p.Res (x, r, i) r' →
      Inv x L'.head? r') :
    Proc encP encQ encB encR where
  Z := Option ((R × ι) × Option p.Z)
  enc := encOption (encPair (encPair encR encI) (encOption p.enc))
  start x := (first x).map fun i => ((init x, i), none)
  view := fun (x, z, o) => z.elim (.inr (init x)) fun (ri, z) =>
    loopAns p noop next ((x, ri), again p (x, ri) z o)
  script x := loopScript noop (fun r i => p.script (x, r, i)) (init x) (items x)
  Res x r := Inv x none r
  Saves x z q := ∃ r i o, z = some ((r, i), o) ∧ i ∈ items x ∧ Inv x (some i) r ∧
    ((o = none ∧ q = noop) ∨ ∃ z', o = some z' ∧ p.Saves (x, r, i) z' q)
  start_space := by
    have h := optionElimSnd (encP := encP) (encA := encI)
      (encE := encOption (encPair (encPair encR encI) (encOption p.enc)))
      (f := fun _ => none) (g := fun q : Par × ι => some ((init q.1, q.2), none))
      (budget_const none) (budget_optionSome (budget_prod (budget_prod
        (budget_comp_linear hinit (fst encP encI)) (snd encP encI)) (budget_const none)))
    refine (budget_comp_linear h (budget_prod (budget_id (.refl _)) hfirst)).of_enc_eq fun x => ?_
    dsimp only
    cases first x <;> rfl
  view_space := by
    have hl := p.loopAns_space noop next hnext
    have hx := fst encP (encOption encB)
    have h₀ := budget_sumInr (encB := encPair (encOption (encPair (encPair encR encI)
      (encOption p.enc))) encQ) (budget_comp_linear hinit hx)
    have hc := fst (encPair encP (encOption encB)) (encPair (encPair encR encI) (encOption p.enc))
    have hy := snd (encPair encP (encOption encB)) (encPair (encPair encR encI) (encOption p.enc))
    have hxi := budget_prod hc.fst' hy.fst'
    have h₁ := budget_comp_linear hl (budget_prod hxi (budget_comp_linear p.again_space
      (budget_prod (budget_prod hxi hc.snd') hy.snd')))
    have hx' := fst encP (encPair (encOption (encPair (encPair encR encI) (encOption p.enc)))
      (encOption encB))
    have hz := snd encP (encPair (encOption (encPair (encPair encR encI) (encOption p.enc)))
      (encOption encB))
    exact budget_comp_linear (optionElimSnd h₀ h₁)
      (budget_prod (budget_prod hx' hz.snd') hz.fst')
  follows x := by
    have hround (r : R) (i : ι) (L : List ι) (hi : next (x, i) = L.head?) (him : i ∈ items x)
        (hLm : ∀ j ∈ L, j ∈ items x) (hr : Inv x (some i) r)
        (hrr : ∀ r', p.Res (x, r, i) r' → Inv x L.head? r')
        (hL : ∀ r' c, Inv x L.head? r' → L ≠ [] → Script.Follows (fun c : Option ((R × ι) × Option
          p.Z) × Option β =>
          c.1.elim (.inr (init x)) fun y =>
            loopAns p noop next ((x, y.1), again p (x, y.1) y.2 c.2))
          (fun z q => ∃ r i o, z = some ((r, i), o) ∧ i ∈ items x ∧ Inv x (some i) r ∧
            ((o = none ∧ q = noop) ∨ ∃ z', o = some z' ∧ p.Saves (x, r, i) z' q))
          (loopScript noop (fun r i => p.script (x, r, i)) r' L)
          (L.head?.map fun j => ((r', j), none), c)) :
        ∀ (q : Script Q β R) (c : Option p.Z × Option β), q.All (p.Res (x, r, i)) →
        Script.Follows (fun c => p.view ((x, r, i), c)) (p.Saves (x, r, i)) q
          (c.1.elim (p.start (x, r, i), none) fun z => (z, c.2)) →
        Script.Follows (fun c : Option ((R × ι) × Option p.Z) × Option β =>
          c.1.elim (.inr (init x)) fun y =>
            loopAns p noop next ((x, y.1), again p (x, y.1) y.2 c.2))
          (fun z q => ∃ r i o, z = some ((r, i), o) ∧ i ∈ items x ∧ Inv x (some i) r ∧
            ((o = none ∧ q = noop) ∨ ∃ z', o = some z' ∧ p.Saves (x, r, i) z' q))
          (match L with
            | [] => q
            | j :: L => seqScript noop q fun r' =>
              loopScript noop (fun r i => p.script (x, r, i)) r' (j :: L))
          (some ((r, i), c.1), c.2) := by
      intro q
      induction q with
      | ret v =>
        intro c hres hq
        have hq' : p.view _ = _ := hq
        have hv : Inv x L.head? v := hrr v hres
        rcases L with _ | ⟨j, L⟩
        · simp only [Script.Follows, Option.elim_some, loopAns, again_eq, hq', Sum.elim_inr, hi,
            List.head?_nil, Option.elim_none]
        · refine ⟨some ((v, j), none), ?_,
            ⟨_, _, _, rfl, hLm j List.mem_cons_self, hv, .inl ⟨rfl, rfl⟩⟩, fun b => ?_⟩
          · simp only [Option.elim_some, loopAns, again_eq, hq', Sum.elim_inr, hi, List.head?_cons]
          · exact hL v (some b) hv (by simp)
      | ask q next' ih =>
        intro c hres hq
        obtain ⟨z, hz, hS, hnext⟩ := hq
        have hz' : (loopAns p noop next ((x, r, i), again p (x, r, i) c.1 c.2)) =
            .inl (some ((r, i), some z), q) := by
          simp only [loopAns, again_eq, hz, Sum.elim_inl]
        rcases L with _ | ⟨j, L⟩
        · exact ⟨some ((r, i), some z), hz', ⟨_, _, _, rfl, him, hr, .inr ⟨z, rfl, hS⟩⟩,
            fun b => ih b (some z, some b) (hres b) (hnext b)⟩
        · exact ⟨some ((r, i), some z), hz', ⟨_, _, _, rfl, him, hr, .inr ⟨z, rfl, hS⟩⟩,
            fun b => ih b (some z, some b) (hres b) (hnext b)⟩
    have hall (L : List ι) : ∀ L₀, items x = L₀ ++ L → L ≠ [] → ∀ r c, Inv x L.head? r →
        Script.Follows (fun c : Option ((R × ι) × Option p.Z) × Option β =>
          c.1.elim (.inr (init x)) fun y =>
            loopAns p noop next ((x, y.1), again p (x, y.1) y.2 c.2))
          (fun z q => ∃ r i o, z = some ((r, i), o) ∧ i ∈ items x ∧ Inv x (some i) r ∧
            ((o = none ∧ q = noop) ∨ ∃ z', o = some z' ∧ p.Saves (x, r, i) z' q))
          (loopScript noop (fun r i => p.script (x, r, i)) r L)
          (L.head?.map fun j => ((r, j), none), c) := by
      induction L with
      | nil => exact fun _ _ h => absurd rfl h
      | cons i L ih =>
        intro L₀ hL₀ _ r c hr
        have h := hround r i L (hn x L₀ i L hL₀) (by simp [hL₀]) (fun j hj => by simp [hL₀, hj]) hr
          (fun r' => hs x L₀ i L r r' hL₀ hr)
          (fun r' c hr' hne => ih (L₀ ++ [i]) (by simp [hL₀]) hne r' c hr') (p.script (x, r, i))
          (none, c) (p.all (x, r, i)) (p.follows (x, r, i))
        rcases L with _ | ⟨j, L⟩
        · exact h
        · exact h
    rcases hL : items x with _ | ⟨i, L⟩
    · have : first x = none := by rw [hf, hL, List.head?_nil]
      simp only [this, loopScript, Script.Follows, Option.map_none, Option.elim_none]
    · have h := hall (i :: L) [] hL (by simp) (init x) none (hL ▸ hI x)
      rw [hf]
      rw [hL] at h ⊢
      exact h
  all x := by
    have hall (L : List ι) : ∀ L₀, items x = L₀ ++ L → ∀ r, Inv x L.head? r →
        (loopScript noop (fun r i => p.script (x, r, i)) r L).All (Inv x none) := by
      induction L with
      | nil => exact fun _ _ r hr => hr
      | cons i L ih =>
        intro L₀ hL₀ r hr
        have hp := (p.all (x, r, i)).mono fun r' => hs x L₀ i L r r' hL₀ hr
        rcases L with _ | ⟨j, L⟩
        · exact hp
        · exact hp.bind fun r' hr' _ => ih (L₀ ++ [i]) (by simp [hL₀]) r' hr'
    exact hall _ [] rfl _ (hI x)

/-- **A loop over a range** of numbers. -/
@[expose] def forRange (p : Proc (encPair encP (encPair encR encNat)) encQ encB encR) (noop : Q)
    (init : Par → R) (lo hi : Par → ℕ)
    (hinit : ComputableInSpace init encP encR fun x => (encP x).length)
    (hlo : ComputableInSpace lo encP encNat fun x => (encP x).length)
    (hhi : ComputableInSpace hi encP encNat fun x => (encP x).length) (Inv : Par → ℕ → R → Prop)
    (hI : ∀ x, Inv x (lo x) (init x))
    (hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r') :
    Proc encP encQ encB encR :=
  p.loop noop (fun q => if q.2 + 1 < hi q.1 then some (q.2 + 1) else none) init
    (fun x => if lo x < hi x then some (lo x) else none) (fun x => List.range' (lo x) (hi x - lo x))
    hinit
    ((budget_ite (budget_natLt hlo hhi) (budget_optionSome hlo) (budget_const none)).of_enc_eq
      fun x => by simp)
    (by
      have hi' := snd encP encNat
      have hh := budget_comp_linear hhi (fst encP encNat)
      exact (budget_ite (budget_natLt (budget_natSucc hi') hh)
        (budget_optionSome (budget_natSucc hi')) (budget_const none)).of_enc_eq fun x => by simp)
    (fun x => by
      rcases h : hi x - lo x with _ | n
      · rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_left (by omega)]; rfl)
    (fun x L i L' h => by
      have hat {L : List ℕ} {i : ℕ} {L' : List ℕ}
          (h : List.range' (lo x) (hi x - lo x) = L ++ i :: L') :
          i = lo x + L.length ∧ L.length + L'.length + 1 = hi x - lo x := by
        have hlen := congrArg List.length h
        simp only [List.length_range', List.length_append, List.length_cons] at hlen
        have hi := congrArg (fun l => l[L.length]?) h
        simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
        rw [List.getElem?_range' (by omega)] at hi
        exact ⟨by simpa using hi.symm, by omega⟩
      obtain ⟨h₁, h₂⟩ := hat h
      dsimp only
      rcases L' with _ | ⟨j, L'⟩
      · rw [List.length_nil] at h₂
        rw [ite_eq_right (by omega)]
        rfl
      · obtain ⟨h₃, -⟩ := hat (L := L ++ [i]) (i := j) (L' := L') (by rw [h]; simp)
        rw [List.length_append, List.length_singleton] at h₃
        rw [List.length_cons] at h₂
        rw [ite_eq_left (by omega), h₁, h₃]
        rfl)
    (fun x o => Inv x (o.getD (max (lo x) (hi x))))
    (fun x => by
      rcases h : hi x - lo x with _ | n
      · have : max (lo x) (hi x) = lo x := by omega
        simpa [this] using hI x
      · simpa [List.range'_succ] using hI x)
    (fun x L i L' r r' h hr hr' => by
      have hlen := congrArg List.length h
      simp only [List.length_range', List.length_append, List.length_cons] at hlen
      have hat {L : List ℕ} {i : ℕ} {L' : List ℕ}
          (h : List.range' (lo x) (hi x - lo x) = L ++ i :: L') : i = lo x + L.length := by
        have hlen := congrArg List.length h
        simp only [List.length_range', List.length_append, List.length_cons] at hlen
        have hi := congrArg (fun l => l[L.length]?) h
        simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
        rw [List.getElem?_range' (by omega)] at hi
        simpa using hi.symm
      have h₁ := hat h
      have hnext : L'.head?.getD (max (lo x) (hi x)) = i + 1 := by
        rcases L' with _ | ⟨j, L'⟩
        · simp only [List.length_nil] at hlen
          simp only [List.head?_nil, Option.getD_none]
          omega
        · have h₂ := hat (L := L ++ [i]) (i := j) (L' := L') (by rw [h]; simp)
          rw [List.length_append, List.length_singleton] at h₂
          simp only [List.head?_cons, Option.getD_some]
          omega
      rw [hnext]
      exact hs x r i r' (by omega) (by omega) hr hr')

private theorem eq_of_reverse_range {n : ℕ} {L : List ℕ} {i : ℕ} {L' : List ℕ}
    (h : (List.range n).reverse = L ++ i :: L') : i = L'.length ∧ i < n := by
  have hlen := congrArg List.length h
  simp only [List.length_reverse, List.length_range, List.length_append, List.length_cons] at hlen
  have hi := congrArg (fun l => l[L.length]?) h
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
  rw [List.getElem?_reverse (by simp; omega), List.length_range,
    List.getElem?_range (by omega)] at hi
  simp only [Option.some.injEq] at hi
  omega

/-- **A loop over the numbers below a bound**, the largest first. -/
@[expose] def forDown (p : Proc (encPair encP (encPair encR encNat)) encQ encB encR) (noop : Q)
    (init : Par → R) (hi : Par → ℕ)
    (hinit : ComputableInSpace init encP encR fun x => (encP x).length)
    (hhi : ComputableInSpace hi encP encNat fun x => (encP x).length) (Inv : Par → ℕ → R → Prop)
    (hI : ∀ x, Inv x (hi x) (init x))
    (hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r') :
    Proc encP encQ encB encR :=
  p.loop noop (fun q => if q.2 = 0 then none else some (q.2 - 1)) init
    (fun x => if hi x = 0 then none else some (hi x - 1)) (fun x => (List.range (hi x)).reverse)
    hinit
    ((budget_ite (budget_natIsZero hhi) (budget_const none)
      (budget_optionSome (budget_natPred hhi))).of_enc_eq fun x => by simp)
    ((budget_ite (budget_natIsZero (snd encP encNat)) (budget_const none)
      (budget_optionSome (budget_natPred (snd encP encNat)))).of_enc_eq fun x => by simp)
    (fun x => by
      rcases hi x with _ | n
      · rfl
      · simp [List.range_succ])
    (fun x L i L' h => by
      obtain ⟨h₁, -⟩ := eq_of_reverse_range h
      rcases L' with _ | ⟨j, L'⟩
      · simp [h₁]
      · obtain ⟨h₂, -⟩ := eq_of_reverse_range (L := L ++ [i]) (i := j) (L' := L') (by rw [h]; simp)
        rw [List.length_cons] at h₁
        simp only [h₁, h₂, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, List.head?_cons])
    (fun x o => Inv x (o.elim 0 (· + 1)))
    (fun x => by
      have h := hI x
      revert h
      rcases hi x with _ | n
      · exact fun h => h
      · intro h
        simpa [List.range_succ] using h)
    (fun x L i L' r r' h hr hr' => by
      obtain ⟨h₁, h₂⟩ := eq_of_reverse_range h
      have hnext : L'.head?.elim 0 (· + 1) = i := by
        rcases L' with _ | ⟨j, L'⟩
        · simp [h₁]
        · obtain ⟨h₃, -⟩ := eq_of_reverse_range (L := L ++ [i]) (i := j) (L' := L')
            (by rw [h]; simp)
          simp [h₁, h₃]
      rw [hnext]
      exact hs x r i r' h₂ hr hr')

end Loop

/-! ### The saved frames of loops -/

section Saves

variable {p : Proc (encPair encP (encPair encR encNat)) encQ encB encR} {noop q : Q}
  {init : Par → R} {lo hi : Par → ℕ}
  {hinit : ComputableInSpace init encP encR fun x => (encP x).length}
  {hlo : ComputableInSpace lo encP encNat fun x => (encP x).length}
  {hhi : ComputableInSpace hi encP encNat fun x => (encP x).length} {Inv : Par → ℕ → R → Prop}

/-- A frame that a loop over a range saves at a request of a round. -/
theorem saves_forRange {hI : ∀ x, Inv x (lo x) (init x)}
    {hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r'}
    {x : Par} {z : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Z}
    (h : (p.forRange noop init lo hi hinit hlo hhi Inv hI hs).Saves x z q) (hq : q ≠ noop) :
    ∃ r i z', lo x ≤ i ∧ i < hi x ∧ Inv x i r ∧ p.Saves (x, r, i) z' q ∧
      ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5 := by
  obtain ⟨r, i, _, rfl, hy, hr, ⟨-, h⟩ | ⟨z', rfl, h⟩⟩ := h
  · exact absurd h hq
  · have hmem : lo x ≤ i ∧ i < lo x + (hi x - lo x) := List.mem_range'_1.1 hy
    refine ⟨r, i, z', hmem.1, by omega, hr, h, ?_⟩
    change (encOption (encPair (encPair encR encNat) (encOption p.enc))
      (some ((r, i), some z'))).length = _
    simp only [encOption_some, List.length_cons, length_encPair]
    omega

/-- A frame that a descending loop saves at a request of a round. -/
theorem saves_forDown {hI : ∀ x, Inv x (hi x) (init x)}
    {hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r'}
    {x : Par} {z : (p.forDown noop init hi hinit hhi Inv hI hs).Z}
    (h : (p.forDown noop init hi hinit hhi Inv hI hs).Saves x z q) (hq : q ≠ noop) :
    ∃ r i z', i < hi x ∧ Inv x (i + 1) r ∧ p.Saves (x, r, i) z' q ∧
      ((p.forDown noop init hi hinit hhi Inv hI hs).enc z).length =
        4 * (encR r).length + 2 * (encNat i).length + (p.enc z').length + 5 := by
  obtain ⟨r, i, _, rfl, hy, hr, ⟨-, h⟩ | ⟨z', rfl, h⟩⟩ := h
  · exact absurd h hq
  · refine ⟨r, i, z', by simpa using hy, hr, h, ?_⟩
    change (encOption (encPair (encPair encR encNat) (encOption p.enc))
      (some ((r, i), some z'))).length = _
    simp only [encOption_some, List.length_cons, length_encPair]
    omega

end Saves

/-! ### The scripts of composed procedures -/

theorem script_map (p : Proc encP encQ encB encR) (f : Par × R → R')
    (hf : ComputableInSpace f (encPair encP encR) encR' fun q => (encPair encP encR q).length)
    (x : Par) : (p.map f hf).script x = mapScript (fun r => f (x, r)) (p.script x) := rfl

theorem script_seq (p : Proc encP encQ encB encR) (k : Proc (encPair encP encR) encQ encB encR')
    (noop : Q) (x : Par) :
    (p.seq k noop).script x = seqScript noop (p.script x) fun r => k.script (x, r) := rfl

theorem script_comap {Par' : Type} {encP' : Par' ↪ List Bool} (p : Proc encP encQ encB encR)
    (f : Par' → Par) (hf : ComputableInSpace f encP' encP fun x => (encP' x).length) (x : Par') :
    (p.comap f hf).script x = p.script (f x) := rfl

/-! ### The runs of composed scripts -/

section Run

variable {σ : Type} {oracle : Q → σ → β × σ} {noop : Q}

theorem run_ask (q : Par → Q) (f : Par × β → R)
    (hq : ComputableInSpace q encP encQ fun p => (encP p).length)
    (hf : ComputableInSpace f (encPair encP encB) encR fun p => (encPair encP encB p).length)
    (x : Par) (s : σ) : ((ask q f hq hf).script x).run oracle s =
      (f (x, (oracle (q x) s).1), (oracle (q x) s).2) := rfl

theorem run_seqScript (p : Script Q β R) (k : R → Script Q β R') {s s' : σ} {r : R}
    (hp : p.run oracle s = (r, s')) (hn : (oracle noop s').2 = s') :
    (seqScript noop p k).run oracle s = (k r).run oracle s' := by
  rw [seqScript, Script.run_bind, hp]
  simp only [Script.run, hn]

theorem run_mapScript (f : R → R') (p : Script Q β R) (s : σ) :
    (mapScript f p).run oracle s = (f (p.run oracle s).1, (p.run oracle s).2) := by
  rw [mapScript, Script.run_bind]
  rfl

theorem run_askScript {Q' : Type} (f : Q → Q') {oracle' : Q' → σ → β × σ} (p : Script Q β R)
    (h : ∀ q s, oracle' (f q) s = oracle q s) (s : σ) :
    (askScript f p).run oracle' s = p.run oracle s := by
  induction p generalizing s with
  | ret r => rfl
  | ask q next ih => simp only [askScript, Script.run, h, ih]

/-- The run of a loop whose rounds restore the state. -/
theorem run_loopScript {p : R → ι → Script Q β R} {g : R → ι → R} {s : σ}
    (hn : (oracle noop s).2 = s) (L : List ι)
    (hp : ∀ r, ∀ i ∈ L, (p r i).run oracle s = (g r i, s)) (r : R) :
    (loopScript noop p r L).run oracle s = (L.foldl g r, s) := by
  induction L generalizing r with
  | nil => rfl
  | cons i L ih =>
    have hi := hp r i List.mem_cons_self
    rcases L with _ | ⟨j, L⟩
    · exact hi
    · rw [loopScript, run_seqScript _ _ hi hn, ih fun r i hi => hp r i (List.mem_cons_of_mem _ hi)]
      rfl

/-- The run of a loop over a range whose rounds restore the state. -/
theorem run_forRange {p : Proc (encPair encP (encPair encR encNat)) encQ encB encR}
    {init : Par → R} {lo hi : Par → ℕ}
    {hinit : ComputableInSpace init encP encR fun x => (encP x).length}
    {hlo : ComputableInSpace lo encP encNat fun x => (encP x).length}
    {hhi : ComputableInSpace hi encP encNat fun x => (encP x).length} {Inv : Par → ℕ → R → Prop}
    {hI : ∀ x, Inv x (lo x) (init x)}
    {hs : ∀ x r i r', lo x ≤ i → i < hi x → Inv x i r → p.Res (x, r, i) r' → Inv x (i + 1) r'}
    {g : R → ℕ → R} {s : σ} (hn : (oracle noop s).2 = s) (x : Par)
    (hp : ∀ r i, (p.script (x, r, i)).run oracle s = (g r i, s)) :
    ((p.forRange noop init lo hi hinit hlo hhi Inv hI hs).script x).run oracle s =
      ((List.range' (lo x) (hi x - lo x)).foldl g (init x), s) :=
  run_loopScript hn _ (fun r i _ => hp r i) _

/-- The run of a descending loop whose rounds restore the state. -/
theorem run_forDown {p : Proc (encPair encP (encPair encR encNat)) encQ encB encR}
    {init : Par → R} {hi : Par → ℕ}
    {hinit : ComputableInSpace init encP encR fun x => (encP x).length}
    {hhi : ComputableInSpace hi encP encNat fun x => (encP x).length} {Inv : Par → ℕ → R → Prop}
    {hI : ∀ x, Inv x (hi x) (init x)}
    {hs : ∀ x r i r', i < hi x → Inv x (i + 1) r → p.Res (x, r, i) r' → Inv x i r'}
    {g : R → ℕ → R} {s : σ} (hn : (oracle noop s).2 = s) (x : Par)
    (hp : ∀ r i, (p.script (x, r, i)).run oracle s = (g r i, s)) :
    ((p.forDown noop init hi hinit hhi Inv hI hs).script x).run oracle s =
      ((List.range (hi x)).reverse.foldl g (init x), s) :=
  run_loopScript hn _ (fun r i _ => hp r i) _

end Run

end Proc

end Turing.MultiTapeTM
