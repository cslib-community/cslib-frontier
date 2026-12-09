/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Interpreter.Eval
import Mathlib.Tactic.Linarith

/-!
# The interpreter is right

`Interpreter.interp`: if all runs of the formula coded by `f` at `x` stop with the list `l`, then
for every budget `t` of height at most `H` the interpreter `IF` at `env f x t` stops with a list
`l'` that matches the simulated runs `simS t l` run by run (`Interpreter.RelJ`, with step counts
scaled by `MM H`). From *VP ≠ VNP over every field* [AnthropicVPVNP2026], module `NS1.EvalThm`.

## Main results

* `Interpreter.interp`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Interpreter

open Cslib.Circuits.Arithmetic.Separation.Interpreter.Tree

variable {A : Type} [CommRing A] {θ : List Bool → A}

theorem Run.seq_assoc (r s t : Run A) : (r.seq s).seq t = r.seq (s.seq t) := by
  simp [Run.seq, add_assoc, mul_assoc, List.append_assoc]

theorem Fm.ofTree_cases (f : Tree) :
    (f.hd.len = 0 ∧ ofTree f = quote f.tl) ∨ (f.hd.len = 1 ∧ ofTree f = id) ∨
    (f.hd.len = 2 ∧ ofTree f = hd (ofTree f.tl)) ∨ (f.hd.len = 3 ∧ ofTree f = tl (ofTree f.tl)) ∨
    (f.hd.len = 4 ∧ ofTree f = cons (ofTree f.tl.hd) (ofTree f.tl.tl)) ∨
    (f.hd.len = 5 ∧ ofTree f = ite (ofTree f.tl.hd) (ofTree f.tl.tl.hd) (ofTree f.tl.tl.tl)) ∨
    (f.hd.len = 6 ∧ ofTree f = run (ofTree f.tl.hd) (ofTree f.tl.tl)) ∨
    (f.hd.len = 7 ∧ ofTree f = guess) ∨ ((f.hd.len = 8 ∨ 11 ≤ f.hd.len) ∧ ofTree f = fail) ∨
    (f.hd.len = 9 ∧ ofTree f = theta (ofTree f.tl)) ∨
        (f.hd.len = 10 ∧ ofTree f = mul (ofTree f.tl)) := by
  cases f with
  | nil => left; exact ⟨rfl, by rw [ofTree]; rfl⟩
  | cons o a =>
    rw [ofTree]
    simp only [hd_cons, tl_cons]
    rcases hn : o.len with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp

/-- What the interpreter does in one run: `q` is a run of the formula and the budgets that are
left. -/
structure RelJ (M j : ℕ) (r : Run A) (q : SimRun A) : Prop where
  th : r.th = q.run.th
  bill : r.bill = []
  out : r.out = .cons q.run.out q.left.enc
  cost : r.cost + j ≤ M * q.run.cost

/-- The bound for the overhead. -/
@[expose] def MM (H : ℕ) : ℕ := 1000 + 100 * H

theorem IF_case {f x : Tree} {t : Bt} {c : Fm} (hc : caseL[f.hd.len]? = some c) {M : ℕ}
    {Q : List (SimRun A)} (h : ∃ l, Ev θ c (env f x t) l ∧ List.Forall₂ (RelJ M 300) l Q) :
    ∃ l', Ev θ IF (env f x t) l' ∧ List.Forall₂ (RelJ M 0) l' Q := by
  obtain ⟨l, hl, hQ⟩ := h
  obtain ⟨k', hk', h'⟩ := selF_ev (cs := caseL) (b := fO .id) (Dt.fO (Dt.id (θ := θ) (env f x t)))
      (l := l)
    (fun c' hc' => by
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact hl)
    (fun hlen => by
      rw [List.getElem?_eq_none hlen] at hc
      simp at hc)
  refine ⟨_, h', ?_⟩
  rw [List.forall₂_map_left_iff]
  have hk : k' ≤ 300 := hk'.trans (by simp [caseL])
  refine hQ.imp fun r q hr => ⟨hr.th, hr.bill, hr.out, ?_⟩
  have := hr.cost
  simp only [Run.delay]
  omega

/-- A call for a single value: `let r = IF(args)`. -/
theorem call0 {f x : Tree} {t : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t l)) {body : Fm}
    {Q2 : SimRun A → List (SimRun A)}
    (hb : ∀ q ∈ simS t l, ∃ l2,
        Ev θ body (.cons q.run.out q.left.enc) l2 ∧ List.Forall₂ (fun s p => s.bill = [] ∧
      q.run.th * s.th = p.run.th ∧ s.out = .cons p.run.out p.left.enc ∧ M * q.run.cost + s.cost +
          400 ≤ M *
          p.run.cost) l2 (Q2 q)) :
    ∃ l', Ev θ (lett (rec' .id (fA .id) (fX .id) (fS .id)) body) (env f x t) l' ∧
      List.Forall₂ (RelJ M 300) l' ((simS t l).flatMap Q2) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have e := rec_ev (Dt.id (env f x t)) (Dt.fA (Dt.id _)) (Dt.fX (Dt.id _)) (Dt.fS (Dt.id _)) h1
  refine lett_rel e (Q := simS t l)
      (R := fun s q => s.th = q.run.th ∧ s.bill = [] ∧ s.out = .cons q.run.out q.left.enc ∧
    s.cost ≤ M * q.run.cost + 30) ?_ ?_
  · rw [List.forall₂_map_left_iff]
    refine h1'.imp fun r q hr => ⟨hr.th, hr.bill, hr.out, ?_⟩
    have := hr.cost
    simp only [Run.delay]
    omega
  · rintro s - q hq ⟨e1, e2, e3, e4⟩
    obtain ⟨l2, h2, h2'⟩ := hb q hq
    rw [← e3] at h2
    refine ⟨l2, h2, h2'.imp fun u p hu => ?_⟩
    obtain ⟨f1, f2, f3, f4⟩ := hu
    refine ⟨?_, ?_, f3, ?_⟩
    · simp only [e1, f2]
    · simp only [e2, f1, List.append_nil]
    · simp only
      omega

/-- The common tail of `call1_rel` and `call2_rel`: a run of the interpreter, prefixed by a
deterministic step with value `Y` and delayed by `d ≤ 28` steps, keeps its weight, its empty bill,
its output (paired with `Y`) and its cost bound. -/
private theorem det_seq_rel {M d : ℕ} {Y : Tree} {l1 : List (Run A)} {Q : List (SimRun A)}
    (h : List.Forall₂ (RelJ M 0) l1 Q) (hd : d + 2 ≤ 30) :
    List.Forall₂ (fun c b =>
      (((Run.det (A := A) 1 Y).seq (Run.delay d c)).tick
          ((Run.det (A := A) 1 Y).out.cons (Run.delay d c).out)).th =
          b.run.th ∧
        (((Run.det (A := A) 1 Y).seq (Run.delay d c)).tick
            ((Run.det (A := A) 1 Y).out.cons (Run.delay d c).out)).bill = [] ∧
        (((Run.det (A := A) 1 Y).seq (Run.delay d c)).tick
            ((Run.det (A := A) 1 Y).out.cons (Run.delay d c).out)).out =
                Y.cons (b.run.out.cons b.left.enc) ∧
        (((Run.det (A := A) 1 Y).seq (Run.delay d c)).tick
            ((Run.det (A := A) 1 Y).out.cons (Run.delay d c).out)).cost ≤ M * b.run.cost + 30) l1
                Q := by
  refine h.imp fun r q hr => ⟨?_, ?_, ?_, ?_⟩
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.th]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.bill]
  · simp [Run.seq, Run.tick, Run.det, Run.delay, hr.out]
  · have := hr.cost
    simp only [Run.seq, Run.tick, Run.det, Run.delay]
    omega

theorem call1_rel {f x : Tree} {t : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl.hd x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t l)) :
    ∃ l', Ev θ call1 (env f x t) l' ∧ List.Forall₂ (fun s q => s.th = q.run.th ∧ s.bill = [] ∧
      s.out = .cons (env f x t) (.cons q.run.out q.left.enc) ∧ s.cost ≤ M * q.run.cost + 30) l'
          (simS t l) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have e := Ev.cons (Dt.id (θ := θ) (env f x t))
    (rec_ev (Dt.id (env f x t)) (.hd (Dt.fA (Dt.id _))) (Dt.fX (Dt.id _)) (Dt.fS (Dt.id _)) h1)
  refine ⟨_, e, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff,
      List.forall₂_map_left_iff]
  exact det_seq_rel h1' (by norm_num)

theorem call2_rel {f x o : Tree} {t t1 : Bt} {M : ℕ} {l : List (Run A)}
    (h : ∃ l', Ev θ IF (env f.tl.tl x t1) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t1 l)) :
    ∃ l', Ev θ call2 (.cons (env f x t) (.cons o t1.enc)) l' ∧
        List.Forall₂ (fun s q => s.th = q.run.th ∧ s.bill = [] ∧
      s.out = .cons (.cons (env f x t) (.cons o t1.enc)) (.cons q.run.out q.left.enc) ∧ s.cost ≤ M *
          q.run.cost + 30) l'
      (simS t1 l) := by
  obtain ⟨l1, h1, h1'⟩ := h
  have hb : Dt θ (.hd .id) (.cons (env f x t) (.cons o t1.enc)) (env f x t) 2 := .hd (.id _)
  have e := Ev.cons (Dt.id (θ := θ) (.cons (env f x t) (.cons o t1.enc)))
    (rec_ev hb (.tl (Dt.fA hb)) (Dt.fX hb) (t := t1) (.tl (.tl (Dt.id _))) h1)
  refine ⟨_, e, ?_⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall₂_map_left_iff,
      List.forall₂_map_left_iff]
  exact det_seq_rel h1' (by norm_num)

/-- The common step of the `quote` and `id` cases: the value `o` is read off the environment by
the selector `S` in `4` steps, and the budget is kept. -/
private theorem leaf_case {f x o : Tree} {t : Bt} {S : Fm} {M : ℕ} (hM : 1000 ≤ M)
    (hc : caseL[f.hd.len]? = some (.cons S (fS .id))) (hS : Dt θ S (env f x t) o 4) :
    ∃ l', Ev θ IF (env f x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t [Run.det 1 o]) := by
  refine IF_case hc ⟨_, Dt.cons hS (Dt.fS (Dt.id _)), ?_⟩
  simp only [simS, Run.det, List.filterMap_cons, Bt.decAll, Option.map_some, List.filterMap_nil]
  refine .cons ⟨rfl, rfl, rfl, ?_⟩ .nil
  simp only
  omega

/-- The common step of the `hd` and `tl` cases: call the interpreter on the operand, then apply
the projection `π` (computed by the selector `S` in `3` steps) to the value and keep the budget.
-/
private theorem proj_call {f x : Tree} {t : Bt} {M : ℕ} {l : List (Run A)} {S : Fm}
    {π : Tree → Tree} (hM : 1000 ≤ M) (hS : ∀ y z : Tree, Dt θ S (.cons y z) (π y) 3)
    (h : ∃ l', Ev θ IF (env f.tl x t) l' ∧ List.Forall₂ (RelJ M 0) l' (simS t l)) :
    ∃ l', Ev θ (lett (rec' .id (fA .id) (fX .id) (fS .id)) (.cons S (.tl .id))) (env f x t) l' ∧
      List.Forall₂ (RelJ M 300) l' (simS t (l.map fun r => r.tick (π r.out))) := by
  rw [simS_map (G := fun r => r.tick (π r.out)) (fun _ => rfl), List.map_eq_flatMap]
  refine call0 h fun q hq => ⟨_, Dt.cons (hS _ _) (.tl (.id _)), ?_⟩
  refine .cons ⟨rfl, mul_one _, rfl, ?_⟩ .nil
  simp only [Run.tick, Run.det]
  rw [Nat.mul_succ]
  omega

/-- **The interpreter is right.** -/
theorem interp {H : ℕ} {F : Fm} {x : Tree} {l : List (Run A)} (h : Ev θ F x l) :
    ∀ f, Fm.ofTree f = F → ∀ t : Bt, t.ht ≤ H →
      ∃ l', Ev θ IF (env f x t) l' ∧ List.Forall₂ (RelJ (MM H) 0) l' (simS t l) := by
  have hM : 1000 ≤ MM H := by unfold MM; omega
  have sim_height {b : Bt} {rs : List (Run A)} {q : SimRun A}
      (hq : q ∈ simS b rs) (ht : b.ht ≤ H) : q.left.ht ≤ H :=
    (Bt.ht_decAll (mem_simS hq).2).trans_le ht
  -- Decode the instruction tag and operands once for each evaluation constructor.
  induction h <;> intro f hf t ht <;>
    rcases Fm.ofTree_cases f with h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨htag, hcode⟩ := h <;> rw [hf] at hcode <;> cases hcode
  case quote =>
    exact leaf_case hM (by rw [htag]; rfl) (Dt.fA (Dt.id _))
  case id =>
    exact leaf_case hM (by rw [htag]; rfl) (Dt.fX (Dt.id _))
  case hd ih =>
    exact IF_case (c := _) (by rw [htag]; rfl)
      (proj_call hM (fun _ _ => .hd (.hd (.id _))) (ih f.tl rfl t ht))
  case tl ih =>
    exact IF_case (c := _) (by rw [htag]; rfl)
      (proj_call hM (fun _ _ => .tl (.hd (.id _))) (ih f.tl rfl t ht))
  case cons x la lb ha iha hb ihb =>
    refine IF_case (c := _) (by rw [htag]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    rw [simS_flatMap (G := fun r s => (r.seq s).tick (.cons r.out s.out)) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    obtain ⟨l2, e2, r2⟩ := call2_rel (f := f) (o := q.run.out) (t := t)
      (ihb f.tl.tl rfl q.left (sim_height hq ht))
    rw [← s3] at e2
    rw [List.map_eq_flatMap]
    refine lett_rel e2 r2 fun u _ p hp hu => ?_
    obtain ⟨u1, u2, u3, u4⟩ := hu
    rw [u3]
    refine ⟨_, Dt.cons (.cons (.hd (.tl (.hd (.id _)))) (.hd (.tl (.id _)))) (.tl (.tl (.id _))),
        .cons ⟨?_, ?_, rfl, ?_⟩ .nil⟩
    · simp [Run.det, Run.seq, Run.tick, s1, u1]
    · simp [Run.det, s2, u2]
    · simp only [Run.det, Run.seq, Run.tick]
      linarith
  case ite x la L ha iha hb ihb hc ihc =>
    refine IF_case (c := _) (by rw [htag]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    rw [simS_flatMap (G := fun r s => (r.seq s).tick s.out) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hqt := sim_height hq ht
    have hy : Dt θ (.hd .id) s.out (env f x t) 2 := by rw [s3]; exact .hd (.id _)
    have hv : Dt θ (.hd (.tl .id)) s.out q.run.out 3 := by rw [s3]; exact .hd (.tl (.id _))
    have ht' : Dt θ (.tl (.tl .id)) s.out q.left.enc 3 := by rw [s3]; exact .tl (.tl (.id _))
    by_cases hq0 : q.run.out = .nil
    case' pos =>
      obtain ⟨l2, e2, r2⟩ := ihc q.run (mem_simS hq).1 hq0 f.tl.tl.tl rfl q.left hqt
      refine ⟨_, Ev.ite_false (hq0 ▸ hv) (rec_ev hy (.tl (.tl (Dt.fA hy))) (Dt.fX hy) ht' e2), ?_⟩
    case' neg =>
      obtain ⟨l2, e2, r2⟩ := ihb q.run (mem_simS hq).1 hq0 f.tl.tl.hd rfl q.left hqt
      refine ⟨_, Ev.ite_true hv hq0 (rec_ev hy (.hd (.tl (Dt.fA hy))) (Dt.fX hy) ht' e2), ?_⟩
    -- Either branch has the same interpreter delay and preserves the simulated run.
    all_goals
      rw [List.forall₂_map_left_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine r2.imp fun u p hu => ⟨?_, ?_, ?_, ?_⟩
      · simp [Run.delay, Run.seq, Run.tick, s1, hu.th]
      · simp [Run.delay, s2, hu.bill]
      · simp [Run.delay, Run.tick, hu.out]
      · have := hu.cost
        simp only [Run.delay, Run.seq, Run.tick]
        linarith
  case run x la lb L hL ih ha iha hb ihb =>
    refine IF_case (c := _) (by rw [htag]; rfl) ?_
    obtain ⟨l1, e1, r1⟩ := call1_rel (iha f.tl.hd rfl t ht)
    have hlist :
        (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
            =
        la.flatMap fun r => (lb.flatMap fun s => (L r s).map fun t => s.seq t).map fun u =>
            (r.seq u).tick u.out := by
      simp only [List.map_flatMap, List.map_map, Run.seq_assoc]
      rfl
    rw [hlist, simS_flatMap (G := fun r s => (r.seq s).tick s.out) (fun _ _ => rfl)]
    refine lett_rel e1 r1 fun s _ q hq hs => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    have hqt := sim_height hq ht
    obtain ⟨l2, e2, r2⟩ := call2_rel (f := f) (o := q.run.out) (t := t) (ihb f.tl.tl rfl q.left hqt)
    rw [← s3] at e2
    rw [simS_flatMap (G := fun r s => r.seq s) (fun _ _ => rfl), List.map_flatMap]
    refine lett_rel e2 r2 fun u _ p hp hu => ?_
    obtain ⟨u1, u2, u3, u4⟩ := hu
    obtain ⟨l3, e3, r3⟩ := ih q.run (mem_simS hq).1 p.run (mem_simS hp).1 q.run.out rfl
      p.left (sim_height hp hqt)
    have hy : Dt θ (.hd (.hd .id)) u.out (env f x t) 3 := by rw [u3]; exact .hd (.hd (.id _))
    have hf' : Dt θ (.hd (.tl (.hd .id))) u.out q.run.out 4 :=
        by rw [u3]; exact .hd (.tl (.hd (.id _)))
    have hx : Dt θ (.hd (.tl .id)) u.out p.run.out 3 := by rw [u3]; exact .hd (.tl (.id _))
    have ht' : Dt θ (.tl (.tl .id)) u.out p.left.enc 3 := by rw [u3]; exact .tl (.tl (.id _))
    refine ⟨_, rec_ev hy hf' hx ht' e3, ?_⟩
    rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
    refine r3.imp fun v w hv => ⟨?_, ?_, ?_, ?_⟩
    · simp [Run.delay, Run.seq, Run.tick, s1, u1, hv.th]
    · simp [Run.delay, s2, u2, hv.bill]
    · simp [Run.delay, Run.seq, Run.tick, hv.out]
    · have := hv.cost
      simp only [Run.delay, Run.seq, Run.tick, Function.comp_apply]
      linarith
  case guess =>
    refine IF_case (c := .cons .guess (fS .id))
        (by rw [htag]; rfl) ⟨_, Ev.cons (.guess _) (Dt.fS (Dt.id _)), ?_⟩
    simp only [simS, Run.det, List.filterMap_cons, Bt.decAll, Option.map_some, List.filterMap_nil]
    refine .cons ⟨?_, rfl, rfl, ?_⟩ (.cons ⟨?_, rfl, rfl, ?_⟩ .nil)
    · simp [Run.seq, Run.tick]
    · simp only [Run.seq, Run.tick]; omega
    · simp [Run.seq, Run.tick]
    · simp only [Run.seq, Run.tick]; omega
  case fail x =>
    obtain ⟨k', hk', h'⟩ := selF_ev (cs := caseL) (b := fO .id)
        (Dt.fO (Dt.id (θ := θ) (env f x t))) (l := [])
      (fun c' hc' => by
        rcases htag with htag | htag
        · rw [htag] at hc'
          obtain rfl := Option.some.inj hc'
          exact .fail _
        · rw [List.getElem?_eq_none (by simpa [caseL] using htag)] at hc'
          simp at hc')
      (fun _ => rfl)
    exact ⟨_, h', by simp [simS]⟩
  case theta ih =>
    refine IF_case (c := _) (by rw [htag]; rfl) ?_
    rw [simS_map (G := fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩) (fun _ => rfl),
        List.map_eq_flatMap]
    refine call0 (ih f.tl rfl t ht) fun q hq =>
        ⟨_, Ev.cons (Ev.theta (Dt.hd (.id _))) (Dt.tl (.id _)), ?_⟩
    refine .cons ⟨rfl, ?_, rfl, ?_⟩ .nil
    · simp [Run.seq, Run.tick, Run.det]
    · simp only [Run.seq, Run.tick, Run.det]
      linarith
  case mul l h ih =>
    refine IF_case (c := _) (by rw [htag]; rfl) ?_
    have hlist : simS t (l.map fun r => (⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩ : Run A))
        =
        (simS t l).flatMap fun q => ((Bt.dec q.run.out.path q.left).map fun t' =>
          (⟨⟨q.run.cost + 1, q.run.th, q.run.bill ++ [q.run.out.path], .nil⟩, t'⟩ : SimRun
              A)).toList := by
      rw [← List.filterMap_eq_flatMap_toList]
      simp only [simS, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr rfl fun r _ => ?_
      simp [Bt.decAll_append, Bt.decAll, Option.map_bind, Option.bind_map]
    rw [hlist]
    refine call0 (ih f.tl rfl t ht) fun q hq => ?_
    cases hd : Bt.dec q.run.out.path q.left with
    | none =>
      refine ⟨_,
          Ev.cons_nil_right (Dt.quote _ _)
              (Ev.run_nil (.quote _ _) (.cons (.quote _ _) (.id _)) ?_), .nil⟩
      rw [Fm.ofTree_code]
      exact DC_none hd
    | some t2 =>
      obtain ⟨k, hk, hdc⟩ := DC_some (θ := θ) hd
      refine ⟨_, Dt.cons (.quote _ _) (.run (.quote _ _) (.cons (.quote _ _) (.id _)) (i := k) ?_),
          .cons ⟨rfl, ?_, rfl, ?_⟩ .nil⟩
      · rw [Fm.ofTree_code]
        exact hdc
      · simp [Run.det]
      · simp only [Run.det]
        have : 60 * q.left.ht + 420 ≤ MM H := by
          have := sim_height hq ht
          unfold MM
          omega
        linarith

end Cslib.Circuits.Arithmetic.Separation.Interpreter
