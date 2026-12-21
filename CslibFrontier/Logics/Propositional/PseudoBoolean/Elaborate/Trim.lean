/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.Checker

/-!
# Trimming of elaborated kernel proofs

Internal post-elaboration trimming pass (`trim`) for the VeriPB elaborator
(`Cslib.Logic.PL.VeriPB.Elab`): drops unused top-level `pol` and `rup` steps, removes them from
deletions, and renumbers remaining references. Plain-imported by `Elaborate.Core`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

/-- The constraint numbers a hint refers to. -/
private def Hint.ids : Hint → List ℕ
  | .neg => []
  | .id n => [n]

mutual

/-- The constraint numbers a kernel step refers to, other than those it deletes. -/
private def stepRefs : Step → List ℕ
  | .pol ops => ops.filterMap fun | .id n => some n | _ => none
  | .rup _ hs => hs.flatMap Hint.ids
  | .rupSearch _ => []
  | .pbc _ sub q => q :: sub.flatMap stepRefs
  | .del _ => []

/-- The constraint numbers an item of a subproof refers to. -/
private def itemRefs : RedItem → List ℕ
  | .step s => stepRefs s
  | .goal g sub q => (match g with | .db n => [n] | .hash _ => []) ++ q :: sub.flatMap stepRefs
  | .scope _ items => items.flatMap itemRefs

end

/-- The constraint numbers a top-level kernel step refers to, other than those it deletes. Orders
have numbers of their own and refer to none. -/
private def topRefs : TopStep → List ℕ
  | .step s => stepRefs s
  | .red _ _ sub q | .dom _ _ sub q => q.toList ++ (sub.getD []).flatMap itemRefs
  | .delcChecked i _ sub q => i :: q.toList ++ (sub.getD []).flatMap itemRefs
  | .core ids => ids
  | .obju _ _ sub | .presChange _ _ _ sub => (sub.getD []).flatMap itemRefs
  | _ => []

mutual

/-- Renumber the constraint references of a kernel step. -/
private def stepRenum (f : ℕ → ℕ) : Step → Step
  | .pol ops => .pol (ops.map fun | .id n => .id (f n) | o => o)
  | .rup c hs => .rup c (hs.map fun | .id n => .id (f n) | h => h)
  | .rupSearch c => .rupSearch c
  | .pbc c sub q => .pbc c (sub.map (stepRenum f)) (f q)
  | .del ids => .del (ids.map f)

/-- Renumber the constraint references of an item of a subproof. -/
private def itemRenum (f : ℕ → ℕ) : RedItem → RedItem
  | .step s => .step (stepRenum f s)
  | .goal g sub q =>
    .goal (match g with | .db n => .db (f n) | g => g) (sub.map (stepRenum f)) (f q)
  | .scope b items => .scope b (items.map (itemRenum f))

end

/-- Renumber the constraint references of a top-level kernel step. -/
private def topRenum (f : ℕ → ℕ) : TopStep → TopStep
  | .step s => .step (stepRenum f s)
  | .red c ω sub q => .red c ω (sub.map (·.map (itemRenum f))) (q.map f)
  | .dom c ω sub q => .dom c ω (sub.map (·.map (itemRenum f))) (q.map f)
  | .delcChecked i ω sub q => .delcChecked (f i) ω (sub.map (·.map (itemRenum f))) (q.map f)
  | .deld ids => .deld (ids.map f)
  | .delc ids => .delc (ids.map f)
  | .core ids => .core (ids.map f)
  | .obju d g sub => .obju d g (sub.map (·.map (itemRenum f)))
  | .presChange a x c sub => .presChange a x c (sub.map (·.map (itemRenum f)))
  | t => t

/-- The constraint numbers of a conclusion. -/
private def conclIds : Conclusion → List ℕ
  | .unsat q | .bounds _ q _ _ | .enumComplete _ q => [q]
  | _ => []

/-- Renumber the constraint of a conclusion. -/
private def conclRenum (f : ℕ → ℕ) : Conclusion → Conclusion
  | .unsat q => .unsat (f q)
  | .bounds lb q ub a => .bounds lb (f q) ub a
  | .enumComplete n q => .enumComplete n (f q)
  | c => c

/-- **Trim a kernel proof**, as VeriPB's elaborator does: drop the top-level `pol` and `rup`
steps (those tagged with their number) whose constraint nothing kept refers to, take them out of
the deletions, and renumber. The kernel database then holds fewer constraints, which no rule of
the kernel format can tell apart from a weaker database: a dropped constraint is only derived,
never core, and no step propagates the whole database. Not applied when a step moves every
constraint to the core set, or with an output section, which compare the core set with a
formula. -/
def trim (steps : Array (TopStep × Option ℕ)) (concl : Conclusion) (next : ℕ) :
    Array TopStep × Conclusion := Id.run do
  let mut needed : Array Bool := .replicate (next + 1) false
  for q in conclIds concl do needed := needed.set! q true
  let mut keep : Array Bool := .replicate steps.size true
  for k in [0:steps.size] do
    let i := steps.size - 1 - k
    let some (t, id?) := steps[i]? | continue
    match id? with
    | some k =>
      if !needed[k]! then
        keep := keep.set! i false
        continue
    | none => pure ()
    for r in topRefs t do needed := needed.set! r true
  -- The number of dropped constraints below each number.
  let mut dropped : Array Bool := .replicate (next + 1) false
  for (st, k) in steps.zip keep do
    if !k then if let some n := st.2 then dropped := dropped.set! n true
  let mut shift : Array ℕ := .mkEmpty (next + 1)
  let mut c := 0
  for n in [0:next + 1] do
    shift := shift.push c
    if dropped[n]! then c := c + 1
  let f (n : ℕ) : ℕ := n - shift[n]?.getD c
  let mut out : Array TopStep := #[]
  for (st, k) in steps.zip keep do
    if !k then continue
    let t := match st.1 with
      | .deld ids => TopStep.deld (ids.filter (!dropped[·]?.getD false))
      | t => t
    match t with
    | .deld [] => pure ()
    | t => out := out.push (topRenum f t)
  return (out, conclRenum f concl)

end Cslib.Logic.PL.VeriPB.Elab

end
