/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import all CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour
import all CslibFrontier.Computability.StreamArithmetic.ScoreWordTour

/-!
# Nested predecessor tours

A move on states is a partial bijection between labelled states: from a state by a port to a state
with a token, and back. Each level of a hierarchy replaces a port by a word of ports of the level
below. The tokens between the letters are forgotten, so the composition is no longer injective, and
the token of the composition is the position of the start among the at most `K` starts that end
at the same state. Both directions of a level are a tour whose steps are moves of the level below,
in both directions, and the state is never copied.

The result `runs_lev` is that the moves of level `j` run in the recursion of
`Turing.MultiTapeTM.Runs`, within the space of one step plus `j` frames of the tour. A frame holds
two counters up to `K + 1`, a word and an index, and nothing of the size of a state.
-/

@[expose] public section

namespace CslibFrontierTests.PredecessorTour

open Turing MultiTapeTM Tour CallStack

/-- A move and its inverse. -/
structure Move (σ : Type) where
  up : ℕ → σ → Option (ℕ × σ)
  down : ℕ → σ → Option (ℕ × σ)

structure Move.Valid {σ : Type} (M : Move σ) (K : ℕ) (Q : σ → Prop) : Prop where
  up_eq {p q : ℕ} {x y : σ} : p < K → Q x → M.up p x = some (q, y) →
    q < K ∧ Q y ∧ M.down q y = some (p, x)
  down_eq {p q : ℕ} {x y : σ} : q < K → Q y → M.down q y = some (p, x) →
    p < K ∧ Q x ∧ M.up p x = some (q, y)

/-- A start with a port, a state with the letters that remain, and a state after a move of the
level below, whose token is still known. -/
inductive Node
  | start (p : ℕ)
  | rdy (w : List ℕ)
  | got (q : ℕ) (w : List ℕ)
  deriving DecidableEq

abbrev Idx := ℕ ⊕ ℕ
abbrev Val := Option (ℕ ⊕ Node)
abbrev Fr := Option (Frame Node Idx)

variable {σ : Type} (K m : ℕ)

def callUp (p : ℕ) : Fr := some ⟨.out, K + 1, 0, .start p, .exit⟩
def callDown (q : ℕ) : Fr := some ⟨.chk true, K + 1, q, .rdy [], .enter⟩

/-- The tour of a level, with the words of the ports and the move of the level below. -/
def tour (word : ℕ → List ℕ) (M : Move σ) : Tour σ Node Idx Fr Val where
  step
    | (x, .start p) => some (x, .rdy (word p))
    | (_, .rdy []) => none
    | (x, .rdy (c :: w)) => (M.up c x).map fun r => (r.2, .got r.1 w)
    | (x, .got _ w) => some (x, .rdy w)
  pre
    | (_, .start _), _ => none
    | (y, .rdy w), .inl p => if word p = w then some (y, .start p) else none
    | (y, .rdy w), .inr q => some (y, .got q w)
    | (y, .got q w), _ => (M.down q y).map fun r => (r.2, .rdy (r.1 :: w))
  cands
    | .start _ => []
    | .rdy w => (List.range K).map .inl ++ if w.length < m then (List.range K).map .inr else []
    | .got _ _ => [.inl 0]
  idx
    | .start p => .inl p
    | .rdy _ => .inl 0
    | .got q _ => .inr q
  mark
    | .start _ => true
    | _ => false
  final
    | .rdy [] => true
    | _ => false
  out v := v
  nop := none
  ask
    | .got q _, _ => callDown K q
    | _, _ => none
  got
    | .rdy w, .inl p, _ => if word p = w then some (.start p) else none
    | .rdy w, .inr q, _ => some (.got q w)
    | .got _ w, _, some (some (.inr (.start c))) => some (.rdy (c :: w))
    | _, _, _ => none
  askUp
    | .rdy (c :: _) => callUp K c
    | _ => none
  gotUp
    | .start p, _ => some (.rdy (word p))
    | .rdy (_ :: w), some (some (.inl q)) => some (.got q w)
    | .got _ w, _ => some (.rdy w)
    | _, _ => none

/-- The nodes that occur, also those that no run of the program from a start reaches. -/
def Legal' : Node → Prop
  | .start p => p < K
  | .rdy w => w.length ≤ m ∧ ∀ c ∈ w, c < K
  | .got q w => q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K

variable {K m} {word : ℕ → List ℕ} {M : Move σ} {Q : σ → Prop}

theorem sound (hM : M.Valid K Q)
    (hword : ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K) :
    (tour K m word M).Sound (Legal' K m) Q where
  step_eq := by
    rintro ⟨y, k⟩ ⟨x, k'⟩ i hP hQ hi hx
    rcases k with p | w | ⟨q, w⟩
    · simp [tour] at hi
    · rcases i with p | q
      · simp only [tour] at hx
        split at hx
        · next h => cases hx; simp [tour, h]
        · simp at hx
      · simp only [tour, Option.some.injEq] at hx
        cases hx
        simp [tour]
    · obtain rfl : i = .inl 0 := by simpa [tour] using hi
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      simp [tour, (hM.down_eq hP.1 hQ hd).2.2]
  pre_eq := by
    rintro ⟨y, k⟩ ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ hP hQ hs
    · simp only [tour, Option.some.injEq] at hs
      cases hs
      have hp : p < K := hP
      simp [tour, hp]
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      simp [tour, (hM.up_eq (hP.2 c (by simp)) hQ hu).2.2]
    · simp only [tour, Option.some.injEq] at hs
      cases hs
      have hq : q < K := hP.1
      have hw : w.length < m := hP.2.1
      simp [tour, hq, hw]
  pre_legal := by
    rintro ⟨y, k⟩ ⟨x, k'⟩ i hP hQ hi hx
    rcases k with p | w | ⟨q, w⟩
    · simp [tour] at hi
    · rcases i with p | q
      · simp only [tour] at hx
        split at hx
        · cases hx
          refine ⟨?_, hQ⟩
          simp only [tour] at hi
          split at hi <;> simpa [Legal'] using hi
        · simp at hx
      · simp only [tour, Option.some.injEq] at hx
        cases hx
        simp only [tour] at hi
        split at hi
        · next h => exact ⟨⟨by simpa using hi, h, hP.2⟩, hQ⟩
        · simp at hi
    · simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hP.1 hQ hd
      refine ⟨⟨hP.2.1, fun c hc => ?_⟩, hQ'⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hp
      · exact hP.2.2 c hc
  step_legal := by
    rintro ⟨y, k⟩ ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ hP hQ hs
    · simp only [tour, Option.some.injEq] at hs
      cases hs
      exact ⟨hword p hP, hQ⟩
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      obtain ⟨hq, hQ', -⟩ := hM.up_eq (hP.2 c (by simp)) hQ hu
      exact ⟨⟨hq, hP.1, fun e he => hP.2 e (by simp [he])⟩, hQ'⟩
    · simp only [tour, Option.some.injEq] at hs
      cases hs
      exact ⟨⟨hP.2.1.le, hP.2.2⟩, hQ⟩
  nodup k := by
    rcases k with p | w | ⟨q, w⟩
    · simp [tour]
    · simp only [tour]
      rw [List.nodup_append]
      refine ⟨List.nodup_range.map Sum.inl_injective, ?_, ?_⟩
      · split
        · exact List.nodup_range.map Sum.inr_injective
        · simp
      · intro a ha b hb
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        split at hb
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
          exact Sum.inl_ne_inr
        · exact (List.not_mem_nil hb).elim
    · simp [tour]
  mark_cands := by
    rintro (p | w | ⟨q, w⟩) h <;> simp [tour] at h ⊢

/-- The height of the tree of a node. -/
def height (m : ℕ) : Node → ℕ
  | .start _ => 1
  | .rdy w => 2 * (m - w.length) + 2
  | .got _ w => 2 * (m - w.length) + 1

theorem below {h : ℕ} {y : σ × Node} (hP : Legal' K m y.2) (hh : height m y.2 ≤ h)
    (hM : M.Valid K Q) (hQ : Q y.1) : (tour K m word M).Below h y := by
  induction h generalizing y with
  | zero => obtain ⟨y, p | w | ⟨q, w⟩⟩ := y <;> simp [height] at hh
  | succ h ih =>
    obtain ⟨y, p | w | ⟨q, w⟩⟩ := y
    · exact .inl rfl
    · refine .inr fun i hi x hx => ?_
      rcases i with p | q
      · simp only [tour] at hx
        split at hx
        · cases hx
          refine ih ?_ (by simp only [height] at hh ⊢; omega) hQ
          simp only [tour] at hi
          split at hi <;> simpa [Legal'] using hi
        · simp at hx
      · simp only [tour, Option.some.injEq] at hx
        cases hx
        simp only [tour] at hi
        split at hi
        · next hw =>
          exact ih ⟨by simpa using hi, hw, hP.2⟩ (by simp only [height] at hh ⊢; omega) hQ
        · simp at hi
    · refine .inr fun i hi x hx => ?_
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hP.1 hQ hd
      refine ih ⟨hP.2.1, fun c hc => ?_⟩ ?_ hQ'
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hp
        · exact hP.2.2 c hc
      · have := hP.2.1
        simp only [height, List.length_cons] at hh ⊢
        omega

/-- The last state of the run from a state. -/
theorem exists_end (hM : M.Valid K Q)
    (hword : ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K) {x : σ} {p : ℕ} (hp : p < K)
    (hQ : Q x) :
    ∃ z, (tour K m word M).Reach (x, .start p) z ∧ (tour K m word M).step z = none := by
  have key : ∀ (w : List ℕ) (x : σ), Q x → (∀ c ∈ w, c < K) →
      ∃ z, (tour K m word M).Reach (x, .rdy w) z ∧ (tour K m word M).step z = none := by
    intro w
    induction w with
    | nil => exact fun x _ _ => ⟨_, .refl, rfl⟩
    | cons c w ih =>
      intro x hQ hw
      rcases hu : M.up c x with _ | ⟨q, y⟩
      · exact ⟨_, .refl, by simp [tour, hu]⟩
      · obtain ⟨z, hz, hz'⟩ := ih y (hM.up_eq (hw c (by simp)) hQ hu).2.1
          fun e he => hw e (by simp [he])
        refine ⟨z, .head (b := (y, Node.got q w)) (by simp [tour, hu])
          (.head (b := (y, Node.rdy w)) rfl hz), hz'⟩
  obtain ⟨z, hz, hz'⟩ := key (word p) x hQ (hword p hp).2
  exact ⟨z, .head (b := (x, Node.rdy (word p))) rfl hz, hz'⟩

open Classical in
/-- The move of a level: the position of the start among the at most `K` starts of the end. -/
noncomputable def lift (K m : ℕ) (word : ℕ → List ℕ) (M : Move σ) : Move σ where
  up p x :=
    if h : ∃ r : ℕ × σ, (tour K m word M).Reach (x, .start p) (r.2, .rdy []) ∧
        ∃ u v, (tour K m word M).marks true (2 * m + 2) (r.2, .rdy []) =
          u ++ (x, .start p) :: v ∧ v.length = r.1 ∧ u.length + 1 + v.length ≤ K then
      some h.choose else none
  down q y :=
    if h : ∃ r : ℕ × σ, ∃ u v, (tour K m word M).marks true (2 * m + 2) (y, .rdy []) =
        u ++ (r.2, .start r.1) :: v ∧ v.length = q ∧ u.length + 1 + v.length ≤ K then
      some h.choose else none

theorem split_unique {X : Type} {u v u' v' : List X} {x x' : X}
    (h : u ++ x :: v = u' ++ x' :: v') (hv : v.length = v'.length) : x = x' := by
  have h' := (List.append_inj' h (by simp [hv])).2
  simp only [List.cons.injEq] at h'
  exact h'.1

theorem split_unique' {X : Type} {u v u' v' : List X} {x : X}
    (h : u ++ x :: v = u' ++ x :: v') (hn : (u ++ x :: v).Nodup) : v = v' := by
  classical
  have hx : x ∉ u := fun hx => by
    have := (List.nodup_append.1 hn).2.2 x hx x (by simp)
    exact this rfl
  have hx' : x ∉ u' := fun hx => by
    have := (List.nodup_append.1 (h ▸ hn)).2.2 x hx x (by simp)
    exact this rfl
  have h₁ := congrArg (List.dropWhile (· ≠ x)) h
  rw [List.dropWhile_append_of_pos (by rintro a ha; simpa using fun e : a = x => hx (e ▸ ha)),
    List.dropWhile_append_of_pos (by rintro a ha; simpa using fun e : a = x => hx' (e ▸ ha))] at h₁
  simpa using h₁

theorem lift_down_iff {q p : ℕ} {x y : σ} : (lift K m word M).down q y = some (p, x) ↔
    ∃ u v, (tour K m word M).marks true (2 * m + 2) (y, .rdy []) = u ++ (x, .start p) :: v ∧
      v.length = q ∧ u.length + 1 + v.length ≤ K := by
  simp only [lift]
  constructor
  · intro h
    split at h
    · next hex =>
      have := hex.choose_spec
      rw [Option.some.inj h] at this
      exact this
    · simp at h
  · rintro ⟨u, v, hL, hv, hK⟩
    have hex : ∃ r : ℕ × σ, ∃ u v, (tour K m word M).marks true (2 * m + 2) (y, .rdy []) =
        u ++ (r.2, .start r.1) :: v ∧ v.length = q ∧ u.length + 1 + v.length ≤ K :=
      ⟨(p, x), u, v, hL, hv, hK⟩
    rw [dite_eq_left hex]
    obtain ⟨u', v', hL', hv', -⟩ := hex.choose_spec
    have := split_unique (hL'.symm.trans hL) (hv'.trans hv.symm)
    simp only [Prod.mk.injEq, Node.start.injEq] at this
    rw [Option.some.injEq, ← this.1, ← this.2]

theorem rdy_legal : Legal' K m (.rdy []) := ⟨by simp, by simp⟩

theorem below_rdy (hM : M.Valid K Q) {y : σ} (hy : Q y) :
    (tour K m word M).Below (2 * m + 2) (y, .rdy []) :=
  below rdy_legal (by simp [height]) hM hy

theorem lift_up_iff (hM : M.Valid K Q)
    (hword : ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K) {q p : ℕ} {x y : σ} (hp : p < K)
    (hx : Q x) : (lift K m word M).up p x = some (q, y) ↔
    (tour K m word M).Reach (x, .start p) (y, .rdy []) ∧
    ∃ u v, (tour K m word M).marks true (2 * m + 2) (y, .rdy []) = u ++ (x, .start p) :: v ∧
      v.length = q ∧ u.length + 1 + v.length ≤ K := by
  have ht := sound hM hword
  simp only [lift]
  constructor
  · intro h
    split at h
    · next hex =>
      have := hex.choose_spec
      rw [Option.some.inj h] at this
      exact this
    · simp at h
  · rintro ⟨hr, u, v, hL, hv, hK⟩
    have hex : ∃ r : ℕ × σ, (tour K m word M).Reach (x, .start p) (r.2, .rdy []) ∧
        ∃ u v, (tour K m word M).marks true (2 * m + 2) (r.2, .rdy []) =
          u ++ (x, .start p) :: v ∧ v.length = r.1 ∧ u.length + 1 + v.length ≤ K :=
      ⟨(q, y), hr, u, v, hL, hv, hK⟩
    rw [dite_eq_left hex]
    obtain ⟨hr', u', v', hL', hv', -⟩ := hex.choose_spec
    generalize hex.choose = c at *
    obtain ⟨q', y'⟩ := c
    have hy := hr'.unique hr rfl rfl
    simp only [Prod.mk.injEq, and_true] at hy
    subst hy
    have hy := (ht.reach_legal hr (show Legal' K m (.start p) from hp) hx).2
    have hn := ht.nodup_marks (b := true) rdy_legal hy (below_rdy (word := word) hM hy)
    rw [hL] at hn
    have := split_unique' (hL.symm.trans hL') hn
    subst this
    rw [← hv, hv']

theorem lift_valid (hM : M.Valid K Q)
    (hword : ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K) :
    (lift K m word M).Valid K Q where
  up_eq hp hx h := by
    obtain ⟨hr, u, v, hL, hv, hK⟩ := (lift_up_iff hM hword hp hx).1 h
    exact ⟨by omega, ((sound hM hword).reach_legal hr (show Legal' K m (.start _) from hp) hx).2,
      lift_down_iff.2 ⟨u, v, hL, hv, hK⟩⟩
  down_eq {p q x y} hq hy h := by
    obtain ⟨u, v, hL, hv, hK⟩ := lift_down_iff.1 h
    obtain ⟨-, hp, hx, hr⟩ := (sound hM hword).mem_marks (b := true) (h := 2 * m + 2)
      (x := (x, .start p)) rdy_legal hy (by rw [hL]; simp)
    exact ⟨hp, hx, (lift_up_iff hM hword hp hx).2 ⟨hr, u, v, hL, hv, hK⟩⟩

/-! ### The recursion -/

/-- The move of a level. The words of the tour at depth `e` are `word e`. -/
noncomputable def lev (K m d : ℕ) (word : ℕ → ℕ → List ℕ) (M : Move σ) : ℕ → Move σ
  | 0 => M
  | j + 1 => lift K m (word (d - (j + 1))) (lev K m d word M j)

/-- The body. The number of waiting frames is the depth, and the moves at depth `d` are given. -/
def body (K m d : ℕ) (word : ℕ → ℕ → List ℕ) (M : Move σ)
    (p : (((Fr × Option Val) × List Fr) × σ) × Unit) : ((Fr × Fr) ⊕ Val) × σ :=
  match p.1.1.1.1 with
  | none => (.inr none, p.1.2)
  | some f =>
    if p.1.1.2.length < d then
      (((tour K m (word p.1.1.2.length) M).toControl.act K f p.1.1.1.2).map
        (fun c => (some c.1, c.2)) id, p.1.2)
    else match f.ph, f.node with
      | .out, .start c => ((M.up c p.1.2).elim (.inr none, p.1.2)
          fun r => (.inr (some (.inl r.1)), r.2))
      | _, _ => ((M.down f.tok p.1.2).elim (.inr none, p.1.2)
          fun r => (.inr (some (.inr (.start r.1))), r.2))

/-- The values that occur. -/
def Ok (K : ℕ) : Option Val → Prop
  | some (some (.inl q)) => q < K
  | some (some (.inr k)) => ∃ p < K, k = .start p
  | _ => True

/-- The search does not depend on the move of the level below, only its calls' answers do. -/
theorem act_congr (word : ℕ → List ℕ) (M M' : Move σ) (f : Frame Node Idx) (o : Option Val) :
    (tour K m word M).toControl.act K f o = (tour K m word M').toControl.act K f o := rfl

theorem lev_valid {d : ℕ} {word : ℕ → ℕ → List ℕ} (hM : M.Valid K Q)
    (hword : ∀ e, ∀ p < K, (word e p).length ≤ m ∧ ∀ c ∈ word e p, c < K) (j : ℕ) :
    (lev K m d word M j).Valid K Q := by
  induction j with
  | zero => exact hM
  | succ j ih => exact lift_valid ih (hword _)

/-- The result of a move of a level. -/
def upResult (M : Move σ) (p : ℕ) (x : σ) : Val × σ :=
  (M.up p x).elim (none, x) fun r => (some (.inl r.1), r.2)

def downResult (M : Move σ) (q : ℕ) (y : σ) : Val × σ :=
  (M.down q y).elim (none, y) fun r => (some (.inr (.start r.1)), r.2)

section Space

variable {d : ℕ} {word : ℕ → ℕ → List ℕ} (encF : Fr ↪ List Bool)
  (T : (((Fr × Option Val) × List Fr) × σ) × Unit → ℕ) (N c : ℕ)

/-- **The moves of level `j` run within `N + j * c`**, where `N` is the space of a step and `c` is
the length of a frame. -/
theorem runs_lev (hM : M.Valid K Q)
    (hword : ∀ e, ∀ p < K, (word e p).length ≤ m ∧ ∀ c ∈ word e p, c < K)
    (hframe : ∀ f : Frame Node Idx, (tour K m (word 0) M).toControl.Legal (Legal' K m) K f →
      (encF (some f)).length + 1 ≤ c)
    (hstep : ∀ (f : Fr) (o : Option Val) (s : σ) (l : List Fr),
      (∀ g, f = some g → (tour K m (word 0) M).toControl.Legal (Legal' K m) K g) → Ok K o → Q s →
      T (((((f, o), l), s), ())) ≤ N + cost encF l)
    (j : ℕ) : ∀ l : List Fr, l.length + j = d →
      (∀ p < K, ∀ x, Q x → Runs (body K m d word M) T encF () l
        ((callUp K p, none), x) (N + j * c) (upResult (lev K m d word M j) p x)) ∧
      (∀ q < K, ∀ y, Q y → Runs (body K m d word M) T encF () l
        ((callDown K q, none), y) (N + j * c) (downResult (lev K m d word M j) q y)) := by
  induction j with
  | zero =>
    intro l hl
    have hl' : ¬ l.length < d := by omega
    constructor
    · intro p hp x hx
      have h₁ := hstep (callUp K p) none x l (by
        rintro g hg
        cases hg
        exact ⟨hp, le_rfl, Nat.zero_le K, by simp⟩) trivial hx
      rw [Nat.zero_mul, Nat.add_zero]
      refine .ret ?_ h₁
      simp only [body, callUp, hl', ↓reduceIte, lev]
      cases M.up p x <;> rfl
    · intro q hq y hy
      have h₁ := hstep (callDown K q) none y l (by
        rintro g hg
        cases hg
        exact ⟨rdy_legal, le_rfl, hq.le, by simp⟩) trivial hy
      rw [Nat.zero_mul, Nat.add_zero]
      refine .ret ?_ h₁
      simp only [body, callDown, hl', ↓reduceIte, lev]
      cases M.down q y <;> rfl
  | succ j ih =>
    intro l hl
    have hl' : l.length < d := by omega
    have hdep : l.length = d - (j + 1) := by omega
    set M' := lev K m d word M j with hM'
    have hV : M'.Valid K Q := lev_valid hM hword j
    set t := tour K m (word l.length) M' with ht'
    have ht : t.Sound (Legal' K m) Q := sound hV (hword _)
    have hlegal {f : Frame Node Idx} (hf : t.toControl.Legal (Legal' K m) K f) :
        (tour K m (word 0) M).toControl.Legal (Legal' K m) K f := ⟨hf.node, hf.ctr, hf.tok, hf.sub⟩
    have hcost {f : Frame Node Idx} (hf : t.toControl.Legal (Legal' K m) K f) :
        (encF (some f)).length + 1 + (N + j * c) ≤ N + (j + 1) * c := by
      have := hframe f (hlegal hf)
      rw [Nat.add_mul]
      omega
    have hR : Realized (body K m d word M) T encF () l (N + (j + 1) * c) K some id (Ok K) t
        (Legal' K m) Q := by
      have hnop {f : Frame Node Idx} {s : σ} (hf : t.toControl.Legal (Legal' K m) K f) (hs : Q s) :
          CallRuns (body K m d word M) T encF () l (N + (j + 1) * c) some id (Ok K) f none s
            none s := by
        have h₁ := hstep none none s (some f :: l) (by simp) trivial hs
        refine ⟨trivial, N + j * c, hcost hf, .ret rfl ?_⟩
        simp only [id_eq]
        omega
      have hup {f : Frame Node Idx} {s : σ} {p : ℕ} (hf : t.toControl.Legal (Legal' K m) K f)
          (hp : p < K)
          (hs : Q s) : CallRuns (body K m d word M) T encF () l (N + (j + 1) * c) some id
            (Ok K) f (callUp K p) s (upResult M' p s).1 (upResult M' p s).2 := by
        refine ⟨?_, N + j * c, hcost hf, (ih (some f :: l) (by simp; omega)).1 p hp s hs⟩
        simp only [upResult]
        rcases hu : M'.up p s with _ | ⟨q, y⟩
        · trivial
        · exact (hV.up_eq hp hs hu).1
      have hdown {f : Frame Node Idx} {s : σ} {q : ℕ} (hf : t.toControl.Legal (Legal' K m) K f)
          (hq : q < K)
          (hs : Q s) : CallRuns (body K m d word M) T encF () l (N + (j + 1) * c) some id
            (Ok K) f (callDown K q) s (downResult M' q s).1 (downResult M' q s).2 := by
        refine ⟨?_, N + j * c, hcost hf, (ih (some f :: l) (by simp; omega)).2 q hq s hs⟩
        simp only [downResult]
        rcases hu : M'.down q s with _ | ⟨p, y⟩
        · trivial
        · exact ⟨p, (hV.down_eq hq hs hu).1, rfl⟩
      refine ⟨trivial, ?_, ?_, fun hf hs => ⟨none, hnop hf hs⟩, ?_, ?_⟩
      · intro f o s hf hs ho
        simp only [body, hl', ↓reduceIte]
        rfl
      · intro f o s hf hs ho
        have h₁ := hstep (some f) o s l
          (by rintro g hg; cases hg; exact hlegal hf) ho hs
        omega
      · rintro ⟨ph, r, tok, p | w | ⟨q, w⟩, sub⟩ i s hf rfl hs
        · have := hf.sub i (.inr rfl)
          simp [ht', tour] at this
        · refine ⟨none, s, hnop hf hs, ?_, fun _ => rfl⟩
          rcases i with p | q
          · simp only [ht', tour]
            split <;> rfl
          · rfl
        · have hq : q < K := hf.node.1
          refine ⟨_, _, hdown hf hq hs, ?_, ?_⟩ <;> simp only [ht', tour, downResult] <;>
            cases M'.down q s <;> simp
      · rintro ⟨ph, r, tok, p | (_ | ⟨e, w⟩) | ⟨q, w⟩, sub⟩ s hf rfl hs
        · exact ⟨none, s, hnop hf hs, rfl, fun _ => rfl⟩
        · exact ⟨none, s, hnop hf hs, rfl, fun _ => rfl⟩
        · have he : e < K := hf.node.2 e (by simp)
          refine ⟨_, _, hup hf he hs, ?_, ?_⟩ <;> simp only [ht', tour, upResult] <;>
            cases M'.up e s <;> simp
        · exact ⟨none, s, hnop hf hs, rfl, fun _ => rfl⟩
    have hlev : lev K m d word M (j + 1) = lift K m (word l.length) M' := by rw [lev, ← hdep]
    rw [hlev]
    constructor
    · intro p hp x hx
      have hpl : Legal' K m (.start p) := hp
      obtain ⟨z, hz, hz'⟩ := exists_end (word := word l.length) hV (hword _) hp hx
      obtain ⟨hPz, hQz⟩ := ht.reach_legal hz hpl hx
      have hb : t.Below (2 * m + 2) z := below hPz (by
        obtain ⟨z, p' | w | ⟨q, w⟩⟩ := z <;> simp only [height] <;> omega) hV hQz
      obtain ⟨u, v, hL⟩ := List.append_of_mem
        (ht.mem_marks_of_reach (b := true) hpl hx rfl hz hb)
      have hrun := hR.runs_up ht hPz hQz hb hz' hL none trivial
      have hlen : (t.marks true (2 * m + 2) z).length = u.length + 1 + v.length := by
        rw [hL]; simp; omega
      have hres : upResult (lift K m (word l.length) M') p x =
          if (t.marks true (2 * m + 2) z).length ≤ K ∧ t.final z.2 = true then
            (t.out (some (.inl v.length)), z.1) else (t.out none, x) := by
        split
        · next hc =>
          obtain ⟨y, k⟩ := z
          obtain rfl : k = .rdy [] := by
            rcases k with p' | (_ | ⟨e, w⟩) | ⟨q, w⟩ <;> simp [ht', tour] at hc ⊢
          rw [upResult, (lift_up_iff hV (hword _) hp hx).2 ⟨hz, u, v, hL, rfl, by omega⟩]
          rfl
        · next hc =>
          rcases hu : (lift K m (word l.length) M').up p x with _ | ⟨q, y⟩
          · rw [upResult, hu]; rfl
          · obtain ⟨hr, u', v', hL', hv', hK'⟩ := (lift_up_iff hV (hword _) hp hx).1 hu
            obtain rfl := hz.unique hr hz' rfl
            refine (hc ⟨?_, rfl⟩).elim
            rw [hL']
            simp
            omega
      rw [hres]
      exact hrun
    · intro q hq y hy
      have hb : t.Below (2 * m + 2) (y, .rdy []) := below_rdy hV hy
      have hdn : t.step (y, .rdy []) = none := rfl
      rcases hd : (lift K m (word l.length) M').down q y with _ | ⟨p, x⟩
      · rw [downResult, hd]
        refine hR.runs_down_none ht rdy_legal hy hb hdn hq.le ?_ none trivial
        by_contra hcon
        rw [not_or, not_lt, not_le] at hcon
        obtain ⟨hc₁, hc₂⟩ := hcon
        obtain ⟨u, x, v, hL, hv⟩ : ∃ u x v,
            t.marks true (2 * m + 2) (y, .rdy []) = u ++ x :: v ∧ v.length = q := by
          generalize t.marks true (2 * m + 2) (y, .rdy []) = L at *
          refine ⟨L.take (L.length - 1 - q), L[L.length - 1 - q], L.drop (L.length - 1 - q + 1),
            ?_, ?_⟩
          · rw [← List.drop_eq_getElem_cons, List.take_append_drop]
          · rw [List.length_drop]; omega
        obtain ⟨hmk, -⟩ := ht.mem_marks (b := true) (h := 2 * m + 2) rdy_legal hy (x := x)
          (by rw [hL]; simp)
        obtain ⟨x, p | w | ⟨q', w⟩⟩ := x
        · have := lift_down_iff.2 ⟨u, v, hL, hv, by
            rw [hL] at hc₁; simp at hc₁; omega⟩
          rw [hd] at this
          simp at this
        · simp [ht', tour] at hmk
        · simp [ht', tour] at hmk
      · obtain ⟨u, v, hL, rfl, hK'⟩ := lift_down_iff.1 hd
        rw [downResult, hd]
        exact hR.runs_down ht rdy_legal hy hb hdn hL (by rw [hL]; simp; omega) none trivial

end Space

/-! ### Oracle runs at the cap -/

private def flipMove : Move Bool where
  up p s := some (p, !s)
  down q s := some (q, !s)

private theorem flipMove_valid : flipMove.Valid 1 (fun _ => True) where
  up_eq hp _ h := by
    cases h
    exact ⟨hp, trivial, by simp [flipMove]⟩
  down_eq hq _ h := by
    cases h
    exact ⟨hq, trivial, by simp [flipMove]⟩

private def moveAtPort (p : ℕ) (x : Bool) : Bool := if p = 0 then !x else x

private def twoPortMove : Move Bool where
  up p x := some (p, moveAtPort p x)
  down p x := some (p, moveAtPort p x)

private theorem twoPortMove_valid : twoPortMove.Valid 2 (fun _ => True) where
  up_eq {p q x y} hp _ h := by
    cases h
    exact ⟨hp, trivial, by by_cases h : p = 0 <;> simp [twoPortMove, moveAtPort, h]⟩
  down_eq {p q x y} hp _ h := by
    cases h
    exact ⟨hp, trivial, by by_cases h : p = 0 <;> simp [twoPortMove, moveAtPort, h]⟩

private def twoPortTour : Tour Bool Node Idx Fr Val := tour 2 1 (fun p => [p]) twoPortMove

-- Both starts reach `true`. Testing only marked starts keeps the port from `false`,
-- even though its final move reaches a cursor that fails the exposure test.
example :
    let guarded := twoPortTour.guardMarks (fun x => !x.1)
    guarded.marks true 4 (true, .rdy []) = [(false, .start 0)] ∧
      guarded.pre (true, .got 0 []) (.inl 0) = some (false, .rdy [0]) ∧
      guarded.step (true, .start 1) = none := by
  decide

-- The first and last edges each have one later start. The middle edge has none.
example :
    let move : Move Unit := ⟨fun p s => some (p, s), fun p s => some (p, s)⟩
    let word (p : ℕ) := if p = 2 then [1] else [0]
    let t := tour 3 1 word move
    let start : Unit × Node := ((), .start 0)
    let path : List (Unit × Node) := [((), .rdy [0]), ((), .got 0 []), ((), .rdy [])]
    let blocks := (start :: path).zipWith (t.laterMarks 6) path
    let tally := (blocks.map (fun b => min 1 b.length)).foldl (fun a n => min 1 (a + n)) 0
    blocks.map List.length = [1, 0, 1] ∧ tally = 1 ∧
      ∃ before after, t.marks true 6 ((), .rdy []) = before ++ start :: after ∧
        min 1 after.length = tally := by
  intro move word t start path blocks tally
  have valid : move.Valid 3 (fun _ => True) := by
    constructor <;> intro p q x y hp _ h <;> cases h <;> exact ⟨hp, trivial, rfl⟩
  have words (p : ℕ) (_ : p < 3) : (word p).length ≤ 1 ∧ ∀ c ∈ word p, c < 3 := by
    by_cases h : p = 2 <;> simp [word, h]
  have legal : Legal' 3 1 start.2 := by
    change 0 < 3
    decide
  have walk : (start :: path).IsChain fun a b => t.step a = some b :=
    .cons_cons rfl (.cons_cons rfl (.cons_cons rfl (.singleton _)))
  have height : t.Below 6 (path.getLastD start) :=
    Tour.Below.mono t (below_rdy (m := 1) (word := word) (y := ()) valid trivial) (by decide)
  obtain ⟨before, after, ordered, capped⟩ :=
    (sound valid words).marks_chain_tally 1 legal trivial rfl walk height
  exact ⟨by decide, by decide, before, after, ordered, capped.symm⟩

private theorem twoPortTour_reach (x : Bool) (p : ℕ) :
    twoPortTour.Reach (x, .start p) (moveAtPort p x, .rdy []) := by
  have hp : twoPortTour.Reach (x, .start p) (x, .rdy [p]) := .tail .refl rfl
  exact (hp.tail (show twoPortTour.step (x, .rdy [p]) =
    some (moveAtPort p x, .got p []) from rfl)).tail rfl

open Cslib.StreamArithmetic in
-- Two different source cursors have equal positive rounded scores at the same target.
-- The same ordinal routes the two cursors to different starts. A zero stream removes an
-- ineligible cursor from the positive bucket before counting. The remaining cursor
-- agrees with its source digits through place four and differs at every later place.
example :
    let read (_ : Node) (_ : Bool) (_ : ℕ) := toDig 1
    let filtered (_ : Node) (x : Bool) (j : ℕ) := toDig (if !x && j ≤ 4 then 1 else 0)
    let scored := ScoreTerminalTour.tour twoPortTour 0 read
    let scoredFiltered := ScoreTerminalTour.tour twoPortTour 0 filtered
    ((scored.marks true 16 ((1, true), .motion (.rdy []))).length = 2) ∧
      ((scored.marks true 16 ((0, true), .motion (.rdy []))).length = 0) ∧
      ((scoredFiltered.marks true 16 ((1, true), .motion (.rdy []))).length = 1) := by
  intro read filtered scored scoredFiltered
  let ports : Finset (Bool × Node) := {(false, .start 0), (true, .start 1)}
  have hs : twoPortTour.Sound (Legal' 2 1) (fun _ => True) :=
    sound twoPortMove_valid (fun p hp => ⟨by simp, fun c hc => (List.mem_singleton.mp hc) ▸ hp⟩)
  have hb : twoPortTour.Below 4 (true, .rdy []) := below_rdy twoPortMove_valid trivial
  have hp (x : Bool) (a : Node) : (x, a) ∈ ports ↔
      Legal' 2 1 a ∧ True ∧ twoPortTour.mark a = true ∧
        twoPortTour.Reach (x, a) (true, .rdy []) := by
    cases a with
    | rdy | got => simp [ports, twoPortTour, tour]
    | start p =>
      constructor
      · intro hm
        simp only [ports, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Node.start.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by norm_num [Legal'], trivial, rfl, twoPortTour_reach false 0⟩
        · exact ⟨by norm_num [Legal'], trivial, rfl, twoPortTour_reach true 1⟩
      · rintro ⟨hl, _, _, hr⟩
        have hidx : p < 2 := hl
        have he := (twoPortTour_reach x p).unique hr (by rfl) (by rfl)
        have hcursor := congrArg Prod.fst he
        rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> cases x <;>
          simp_all [ports, moveAtPort]
  let address (x : Bool) (_ : Unit) : Option Node := some (.start (if x then 1 else 0))
  have hmatch (x : Bool) (a : Node) : (x, a) ∈ ports ↔ address x () = some a := by
    cases x <;> simp [ports, address, eq_comm]
  have hreach (sources : Finset Bool) (eligible : Bool → Prop)
      (hsources : ∀ x, x ∈ sources ↔ eligible x) (x : Bool) (a : Node) :
      Legal' 2 1 a ∧ True ∧ twoPortTour.mark a = true ∧ twoPortTour.Reach (x, a) (true, .rdy [])
        ∧ eligible x ↔ ∃ z ∈ sources, ∃ i : Unit, x = z ∧ address z i = some a ∧ True := by
    constructor
    · rintro ⟨hl, _, hm, hr, he⟩
      exact ⟨x, (hsources x).mpr he, (), rfl, (hmatch x a).mp ((hp x a).mpr
        ⟨hl, trivial, hm, hr⟩), trivial⟩
    · rintro ⟨z, hz, ⟨⟩, rfl, ha, _⟩
      obtain ⟨hl, _, hm, hr⟩ := (hp x a).mp ((hmatch x a).mpr ha)
      exact ⟨hl, trivial, hm, hr, (hsources x).mp hz⟩
  let digits (x : Bool) := read (.rdy []) x
  have hunique (x : Bool) : ∃! _ : Unit, True :=
    ⟨(), trivial, fun i _ => Subsingleton.elim i ()⟩
  have hreachAll (x : Bool) (a : Node) := hreach Finset.univ (fun _ => True) (by simp) x a
  have hcount q := ScoreTerminalTour.marks_sourceBucket_length twoPortTour 0 read hs
    (q := q) (y := true) (k := .rdy []) (by simp [Legal']) trivial hb Finset.univ
    (fun _ (_ : Unit) => True) (Function.Embedding.refl _) address digits
    (fun _ _ => True) hreachAll (fun _ _ _ => trivial)
    (fun x i _ _ => ⟨.start (if x then 1 else 0), rfl, rfl⟩)
    (fun x _ _ => hunique x) true
  have hw (x : Bool) : scoreWord (digits x) 0 = 1 := by
    change scoreWord (fun _ => toDig 1) 0 = 1
    decide
  refine ⟨by simpa [hw] using hcount 1, by simpa [hw] using hcount 0, ?_⟩
  let sources : Finset Bool := {false}
  have heligible (x : Bool) (a : Node) (hw : scoreWord (filtered a x) 0 = 1) : x = false := by
    cases x
    · rfl
    · exact False.elim ((show scoreWord (fun _ => toDig 0) 0 ≠ 1 by decide) hw)
  have hreachFiltered (x : Bool) (a : Node) :=
    hreach sources (· = false) (fun _ => Finset.mem_singleton) x a
  have hf := ScoreTerminalTour.marks_sourceBucket_length twoPortTour 0 filtered hs
    (q := 1) (y := true) (k := .rdy []) (by simp [Legal']) trivial hb sources
    (fun _ (_ : Unit) => True) (Function.Embedding.refl _) address digits
    (fun x _ => x = false) hreachFiltered heligible
    (fun x i hx _ => by
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨.start 0, rfl, scoreWord_congr fun j hj => by simp [filtered, digits, read, hj]⟩)
    (fun x _ _ => hunique x) true
  simpa [sources, hw] using hf

private def flipTour : Tour Bool Node Idx Fr Val := tour 1 1 (fun _ => [0]) flipMove

-- Both directions check the source cursor, even when the move flips it.
example :
    let guarded := flipTour.guardSteps Prod.fst
    guarded.step (true, .rdy [0]) = some (false, .got 0 []) ∧
      guarded.pre (false, .got 0 []) (.inl 0) = some (true, .rdy [0]) ∧
      guarded.step (false, .rdy [0]) = none ∧
      guarded.pre (true, .got 0 []) (.inl 0) = none := by
  decide

private def moveOracle (M : Move Bool) : Fr → Bool → Val × Bool
  | none, s => (none, s)
  | some f, s =>
    match f.ph, f.node with
    | .out, .start p => upResult M p s
    | _, _ => downResult M f.tok s

private theorem moveOracle_correct (K m : ℕ) (word : ℕ → List ℕ) (M : Move Bool) :
    (tour K m word M).Oracle (Legal' K m) (fun _ => True) (moveOracle M) where
  nop _ := rfl
  ask {k i s} _ _ _ := by
    rcases k with p | w | ⟨q, w⟩
    · simp [tour, moveOracle]
    · rcases i with p | q
      · by_cases hw : word p = w <;> simp [tour, moveOracle, hw]
      · simp [tour, moveOracle]
    · rcases h : M.down q s with _ | ⟨c, x⟩ <;>
        simp [tour, moveOracle, callDown, downResult, h]
  askUp {k s} _ _ := by
    rcases k with p | (_ | ⟨c, w⟩) | ⟨q, w⟩
    · simp [tour, moveOracle]
    · simp [tour, moveOracle]
    · rcases h : M.up c s with _ | ⟨q, y⟩ <;> simp [tour, moveOracle, callUp, upResult, h]
    · simp [tour, moveOracle]

private abbrev flipOracle := moveOracle flipMove

private theorem flipOracle_correct : flipTour.Oracle (Legal' 1 1) (fun _ => True) flipOracle :=
  moveOracle_correct 1 1 (fun _ => [0]) flipMove

open Cslib.StreamArithmetic in
-- Routing through the actual motion oracle flips the cursor in both directions. The attached
-- score word survives both requests, even though neither request supplies a score digit.
example :
    let read (_ : Node) (_ : Bool) (_ : ℕ) := toDig 0
    ScoreTerminalTour.reply flipTour 5 read flipOracle (.step (.motion (.rdy [0]))) (17, false) =
      (some (.inr (.motion (.got 0 []))), (17, true)) ∧
    ScoreTerminalTour.reply flipTour 5 read flipOracle
      (.pre (.motion (.got 0 [])) (.motion (.inl 0))) (17, true) =
      (some (.inr (.motion (.rdy [0]))), (17, false)) := by
  intro read
  constructor
  · rw [ScoreTerminalTour.reply_motion_step]
    rfl
  · rw [ScoreTerminalTour.reply_motion_pre _ _ _ _ _ _ _ _ (by rfl)]
    rfl

open Cslib.StreamArithmetic in
open ScoreTerminalTour in
-- Fabricate a legal pending read while the shared word is nonzero. The digit callback would
-- change both registers if invoked, but the live guard rejects and the composed reply agrees.
-- At word zero the same request selects the source digit.
example (encK : Node ↪ List Bool) (encI : Idx ↪ List Bool) :
    let k := inverseProbe (encK := encK) (encI := encI)
    let a : Node := .start 0
    let d := toDig 0
    let q : ScoreTerminalTour.Request Node Idx := .pre (.score a (.pending 0 0 d)) (.score .read)
    let probe : ProbeRequest → (ℕ × Bool) → (Bool ⊕ Dig) × (ℕ × Bool)
      | .guard, s => (.inl (inverseProbeOffset 0 q s.1).isSome, s)
      | .digit, (0, x) => (.inr d, (0, x))
      | .digit, (_ + 1, x) => (.inr d, (0, !x))
    k.raw.RunsTo q probe (k.start q, none) (1, false) (none, (1, false)) ∧
      ScoreTerminalTour.reply flipTour 0 (fun _ _ _ => d) flipOracle q (1, false) =
        (none, (1, false)) ∧
      inverseProbeOffset 0 q 0 = some (a, 0) ∧
      k.raw.RunsTo q probe (k.start q, none) (0, false)
        (ScoreTerminalTour.reply flipTour 0 (fun _ _ _ => d) flipOracle q (0, false)) := by
  intro k a d q probe
  have hreject : inverseProbeOffset 0 q 1 = none := by
    change inverseProbeOffset (ι := Idx) 0
      (.pre (.score a (.pending 0 0 d)) (.score .read)) 1 = none
    rw [inverseProbeOffset_pending]
    decide
  have hguard : probe .guard (1, false) = (.inl false, (1, false)) := by
    change (Sum.inl (β := Dig) (inverseProbeOffset 0 q 1).isSome, (1, false)) = _
    rw [hreject]
    rfl
  have hno := inverseProbe_runsTo_reject (encK := encK) (encI := encI) probe q (1, false) hguard
  have hrun := inverseProbe_runsTo (encK := encK) (encI := encI) flipTour 0 (fun _ _ _ => d)
    flipOracle probe a 0 0 d (1, false) rfl (fun b j hj => by
      change inverseProbeOffset 0 q 1 = some (b, j) at hj
      rw [hreject] at hj
      cases hj)
  refine ⟨hno, hrun.1.unique hno, ?_, ?_⟩
  · change inverseProbeOffset (ι := Idx) 0 (.pre (.score a (.pending 0 0 d)) (.score .read)) 0 = _
    rw [inverseProbeOffset_pending, ite_eq_left (by decide)]
  · exact (inverseProbe_runsTo flipTour 0 (fun _ _ _ => d) flipOracle probe a 0 0 d
      (0, false) rfl (fun _ _ _ => rfl)).1

open Cslib.StreamArithmetic in
open ScoreTerminalTour ScoreTerminalTour.RoutedTally ComputableInSpace in
-- Exercise the physical stack at relative offset zero. The same saved request
-- succeeds only when the callback reads digit four from the matching live cursor.
example (encK : Node ↪ List Bool) (encI : Idx ↪ List Bool)
    (tally : RawProc encUnit (ScoreTerminalTour.encRequest Node Idx encK encI)
      (ScoreTerminalTour.encAnswer encK) (ScoreTerminalTour.encAnswer encK)) :
    let readDigit (cursor : Bool) : Dig := if cursor then toDig 1 else toDig 0
    let place : Unit → ℕ := fun _ => 0
    let readAt : Unit → Node → Bool → ℕ → Dig := fun _ _ cursor j =>
      if j = 4 then readDigit cursor else toDig 0
    let other : Unit → ScoreTerminalTour.Request Node Idx → ℕ × Bool →
        ScoreTerminalTour.Answer Node × (ℕ × Bool) := fun _ _ state => (none, state)
    let encRegisters := encDigitInput encUnit encK encBool
    let encLeaf := encOtherInput encUnit encK encI encBool
    let hplace := budget_const (encIn := encUnit) (encB := encNat) 0
    let hdigit : ComputableInSpace (fun x => readAt x.1 x.2.1.1 x.2.2 (place x.1 + 4 - x.2.1.2))
        encRegisters (encFinite Dig) (fun x => (encRegisters x).length) :=
      by
        let live := snd encUnit (encPair (encPair encK encNat) encBool)
        let digitPlace := budget_natSub (budget_const 4) live.fst'.snd'
        refine (budget_ite (budget_natEq digitPlace (budget_const 4))
          (budget_comp_linear (of_finite (encB := encFinite Dig) readDigit) live.snd')
          (budget_const (toDig 0))).of_enc_eq ?_
        intro input
        simp [readAt, place]
    let hother : ComputableInSpace (fun x => other x.1 x.2.1 x.2.2) encLeaf
        (encPair (ScoreTerminalTour.encAnswer encK) (encPair encNat encBool))
        (fun x => (encLeaf x).length) :=
      budget_prod (budget_const none)
        (snd encUnit (encPair (ScoreTerminalTour.encRequest Node Idx encK encI)
          (encPair encNat encBool))).snd'
    let sys := system (encA := encUnit) hplace hdigit hother (fun _ : Unit => ())
      (budget_const ()) tally
    let origin : Node := .start 0
    let q : ScoreTerminalTour.Request Node Idx := .pre
      (.score origin (.pending 0 0 (toDig 1))) (.score .read)
    let entry : Call Node Idx := .inr (.inl q)
    let spent := 2 * (encCall encK encI entry).length + 7
    let W := spent + 20
    ∀ word : ℕ, ∀ cursor : Bool, word ≤ 1 →
      Calls sys.body sys.encFrame (encPair encNat encBool) () W []
        (((entry, none), none), (word, cursor)) spent
        (.inl (if word = 0 ∧ cursor = true then some (.inr (.score origin (.suffix 0 0)))
          else none), (word, cursor)) := by
  intro readDigit place readAt other encRegisters encLeaf hplace hdigit hother sys origin q entry
    spent W word cursor hword
  have hs : (encPair encNat encBool (word, cursor)).length ≤ W := by
    have length := Turing.MultiTapeTM.length_encNat_mono hword
    have one : (encNat 1).length = 1 := rfl
    cases cursor <;> simp only [length_encPair, encBool_apply, List.length_cons,
      List.length_nil] <;> dsimp only [W] <;> omega
  have hcallback (tag : ProbeRequest) :
      (sys.encFrame (.inr (.inr tag), none)).length ≤ W := by
    have bound := (length_encFinite_lt tag).le
    change (encPair (encCall encK encI) (encOption sys.encZ) (.inr (.inr tag), none)).length ≤ W
    simp only [length_encPair, encOption_none, List.length_nil]
    have framed : (encCall encK encI (.inr (.inr tag))).length =
        (encFinite ProbeRequest tag).length + 2 := rfl
    rw [framed]
    have card : Nat.card ProbeRequest = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [card] at bound
    dsimp only [W, spent]
    omega
  have hprobe (phase : Bool) :
      (sys.encFrame (probeFrame hplace hdigit hother (budget_const ()) tally q phase)).length
        ≤ W :=
    (Nat.le_succ _).trans ((probe_charge hplace hdigit hother (budget_const ()) tally q phase).trans
      (Nat.le_add_right ..))
  have run := probe_calls (motion := fun _ : Unit => flipTour)
    hplace hdigit hother (budget_const ()) tally (a := ()) (l := []) (W := W)
    origin 0 0 (toDig 1) (word, cursor) flipOracle hs hcallback hprobe
  change Calls sys.body sys.encFrame (encPair encNat encBool) () W []
    (((entry, none), none), (word, cursor)) spent _ at run
  have hr : ScoreTerminalTour.reply flipTour 0 (readAt ()) flipOracle q (word, cursor) =
      ((if word = 0 ∧ cursor = true then some (.inr (.score origin (.suffix 0 0))) else none),
        (word, cursor)) := by
    have hw : word = 0 ∨ word = 1 := by omega
    rcases hw with rfl | rfl <;> cases cursor <;> rfl
  rw [show (let p : Unit := (); reply flipTour (place p) (readAt p) flipOracle q (word, cursor))
    = _ from hr] at run
  exact run

private def flipStart : Option ℕ → Frame Node Idx
  | none => ⟨.out, 2, 0, .start 0, .exit⟩
  | some tok => ⟨.chk true, 2, tok, .rdy [], .enter⟩

open ComputableInSpace in
/-- One start at the cap. The forward and backward calls change the shared state. Token one
is within the counter bound but out of range and must leave the shared state at the end. -/
example {encP : Option ℕ ↪ List Bool} {encF : Frame Node Idx ↪ List Bool}
    {encQ : Fr ↪ List Bool} {encB : Val ↪ List Bool} {W : ℕ}
    (hstart : ComputableInSpace flipStart encP encF fun p => (encP p).length)
    (hview : ComputableInSpace
      (fun p : Option ℕ × (Frame Node Idx × Option Val) => flipTour.toControl.act 1 p.2.1 p.2.2)
      (encViewInput encP encF encB) (encViewOutput encF encQ encB)
      fun p => (encViewInput encP encF encB p).length)
    (hframe : ∀ f, flipTour.toControl.Legal (Legal' 1 1) 1 f → (encF f).length ≤ W) :
    let k := Control.rawProc (fun _ => flipTour.toControl) (fun _ => Legal' 1 1) (fun _ => 1)
      flipStart hstart hview
    k.RunsTo none flipOracle (k.start none, none) false (some (.inl 0), true) ∧
    k.RunsTo (some 0) flipOracle (k.start (some 0), none) true (some (.inr (.start 0)), false) ∧
    k.RunsTo (some 1) flipOracle (k.start (some 1), none) true (none, true) := by
  have ht : flipTour.Sound (Legal' 1 1) (fun _ => True) :=
    sound flipMove_valid (by intro p hp; simp)
  have hp : Legal' 1 1 (.rdy []) := rdy_legal
  have hb : flipTour.Below 4 (true, .rdy []) := below_rdy flipMove_valid trivial
  have hL : flipTour.marks true 4 (true, .rdy []) = [] ++ (false, .start 0) :: [] := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact flipOracle_correct.runsTo_up (tour := fun _ => flipTour) (K := fun _ => 1)
      (P := fun _ => Legal' 1 1) (p := none) hframe ht hp trivial hb rfl hL none
  · have run := flipOracle_correct.runsTo_down_at (tour := fun _ => flipTour) (K := fun _ => 1)
      (P := fun _ => Legal' 1 1) (p := some 0) (hstart := hstart) (hview := hview)
      hframe ht hp trivial hb rfl (tok := 0) (by decide) none
    rwa [hL] at run
  · have run := flipOracle_correct.runsTo_down_at (tour := fun _ => flipTour) (K := fun _ => 1)
      (P := fun _ => Legal' 1 1) (p := some 1) (hstart := hstart) (hview := hview)
      hframe ht hp trivial hb rfl (tok := 1) le_rfl none
    rwa [hL] at run

private def overfullStart (inverse : Bool) : Frame Node Idx :=
  if inverse then ⟨.chk true, 2, 0, .rdy [], .enter⟩ else ⟨.out, 2, 0, .start 0, .exit⟩

open ComputableInSpace in
/-- Two starts at cap one reject both forward and inverse requests. In each direction
the cursor is restored after trying a move that changes it. -/
example {encF : Frame Node Idx ↪ List Bool} {encQ : Fr ↪ List Bool} {encB : Val ↪ List Bool}
    {W : ℕ} (hstart : ComputableInSpace overfullStart encBool encF fun p => (encBool p).length)
    (hview : ComputableInSpace
      (fun (_, f, o) => twoPortTour.toControl.act 1 f o)
      (encViewInput encBool encF encB) (encViewOutput encF encQ encB)
      fun p => (encViewInput encBool encF encB p).length)
    (hframe : ∀ f, twoPortTour.toControl.Legal (Legal' 2 1) 1 f → (encF f).length ≤ W) :
    let k := Control.rawProc (fun _ => twoPortTour.toControl) (fun _ => Legal' 2 1) (fun _ => 1)
      overfullStart hstart hview
    k.RunsTo false (moveOracle twoPortMove) (k.start false, none) false (none, false) ∧
      k.RunsTo true (moveOracle twoPortMove) (k.start true, none) true (none, true) := by
  have ho : twoPortTour.Oracle (Legal' 2 1) (fun _ => True) (moveOracle twoPortMove) :=
    moveOracle_correct 2 1 (fun p => [p]) twoPortMove
  have ht : twoPortTour.Sound (Legal' 2 1) (fun _ => True) :=
    sound twoPortMove_valid (fun p hp => ⟨by simp, fun c hc => (List.mem_singleton.mp hc) ▸ hp⟩)
  have hp : Legal' 2 1 (.rdy []) := rdy_legal
  have hb : twoPortTour.Below 4 (true, .rdy []) := below_rdy twoPortMove_valid trivial
  have hL : twoPortTour.marks true 4 (true, .rdy []) =
      [] ++ (false, .start 0) :: [(true, .start 1)] := rfl
  have hK : 1 < (twoPortTour.marks true 4 (true, .rdy [])).length := by rw [hL]; decide
  constructor
  · have h := ho.runsTo_up (tour := fun _ => twoPortTour) (K := fun _ => 1)
      (P := fun _ => Legal' 2 1) (p := false) (hstart := hstart) (hview := hview)
      hframe ht hp trivial hb rfl hL none
    rwa [ite_eq_right (fun h => hK.not_ge h.1)] at h
  · have run := ho.runsTo_down_at (tour := fun _ => twoPortTour) (K := fun _ => 1)
      (P := fun _ => Legal' 2 1) (p := true) (hstart := hstart) (hview := hview)
      hframe ht hp trivial hb rfl (tok := 0) (by decide) none
    rwa [hL] at run

open ComputableInSpace in
/-- The tally at cap zero visits a start that flips the shared bit. The return walk restores
the bit and reports the saturated count zero. -/
example {encF : Frame Node Idx ↪ List Bool} {encQ : Fr ↪ List Bool} {encB : Val ↪ List Bool}
    {W : ℕ}
    (hstart : ComputableInSpace (fun _ : Unit => (⟨.tally, 1, 0, .rdy [], .enter⟩ : Frame Node Idx))
      encUnit encF fun p => (encUnit p).length)
    (hview : ComputableInSpace
      (fun p : Unit × (Frame Node Idx × Option Val) => flipTour.toControl.act 0 p.2.1 p.2.2)
      (encViewInput encUnit encF encB) (encViewOutput encF encQ encB)
      fun p => (encViewInput encUnit encF encB p).length)
    (hframe : ∀ f, flipTour.toControl.Legal (Legal' 1 1) 0 f → (encF f).length ≤ W) :
    let k := Control.rawProc (fun _ => flipTour.toControl) (fun _ => Legal' 1 1) (fun _ => 0)
      (fun _ => ⟨.tally, 1, 0, .rdy [], .enter⟩) hstart hview
    k.RunsTo () flipOracle (k.start (), none) true (some (.inl 0), true) := by
  have ht : flipTour.Sound (Legal' 1 1) (fun _ => True) :=
    sound flipMove_valid (by intro p hp; simp)
  have hp : Legal' 1 1 (.rdy []) := rdy_legal
  have hb : flipTour.Below 4 (true, .rdy []) := below_rdy flipMove_valid trivial
  have h := flipOracle_correct.runsTo_tally (tour := fun _ => flipTour) (K := fun _ => 0)
    (P := fun _ => Legal' 1 1) (p := ()) (hstart := hstart) (hview := hview)
    hframe ht hp trivial hb rfl none
  have hout : flipTour.out (some (.inl 0)) = some (.inl 0) := rfl
  rw [Nat.zero_min, hout] at h
  exact h

section RoutedScoreChecks

open Cslib.StreamArithmetic
open ComputableInSpace
open ScoreTerminalTour.RoutedTally

private def idleMotion : Tour Unit Unit Unit Unit Unit where
  cands _ := []
  idx _ := ()
  mark _ := true
  final _ := true
  out _ := ()
  nop := ()
  ask _ _ := ()
  got _ _ _ := none
  askUp _ := ()
  gotUp _ _ := none
  step _ := none
  pre _ _ := none

private def idleRead (_ _ _ : Unit) (_ : ℕ) : Dig := toDig 0

private noncomputable abbrev idleFrame := ScoreTerminalTour.encFrame encUnit encUnit
private noncomputable abbrev idleRequest := ScoreTerminalTour.encRequest Unit Unit encUnit encUnit
private noncomputable abbrev idleAnswer := ScoreTerminalTour.encAnswer encUnit

private theorem idleView :
    ComputableInSpace
      (fun (p, f, o) => (ScoreTerminalTour.tour idleMotion 0 (idleRead p)).act 1 f o)
      (encViewInput encUnit idleFrame idleAnswer) (encViewOutput idleFrame idleRequest idleAnswer)
      fun x => (encViewInput encUnit idleFrame idleAnswer x).length :=
  ScoreTerminalTour.view_inSpace (fun _ => idleMotion) idleRead (fun _ => 0) (fun _ => 1)
    idleMotion.toControl (first := fun _ _ _ => .exit) (next := fun _ _ _ _ => .exit)
    (budget_const _) (budget_const true) (budget_const true) (budget_const ())
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (budget_const _) (budget_const _)
    (fun _ b _ => by cases b <;> rfl) (fun _ b _ _ => by cases b <;> rfl)

private noncomputable def idleTally :=
  ScoreTerminalTour.tallyProc (fun _ => idleMotion) idleRead
    (fun _ => 0) (fun _ => 1) (fun _ _ => True) (fun _ => ())
    (budget_const _) (budget_const _) idleView

private def idleOther (_ : Unit) (q : ScoreTerminalTour.Request Unit Unit) (s : ℕ × Unit) :=
  ScoreTerminalTour.localReply (fun _ => true) 0 (toDig 0) q s

private theorem idleOtherSpace :
    ComputableInSpace (fun x => idleOther x.1 x.2.1 x.2.2)
      (encOtherInput encUnit encUnit encUnit encUnit) (encPair idleAnswer (encPair encNat encUnit))
      fun x => (encOtherInput encUnit encUnit encUnit encUnit x).length := by
  have args := snd encUnit (encPair idleRequest (encPair encNat encUnit))
  exact ScoreTerminalTour.localReply_inSpace (budget_const true) (budget_const 0)
    (budget_const (toDig 0)) args.fst' args.snd' (.of_le fun _ => Nat.zero_le _)

private noncomputable def idleSystem :=
  system (place := fun _ => 0) (readAt := idleRead)
    (other := idleOther) (budget_const 0) (budget_const (toDig 0)) idleOtherSpace
    (fun _ : Unit => ()) (budget_const (encIn := encUnit) ()) idleTally

private noncomputable def idleProbeFrame (q : ScoreTerminalTour.Request Unit Unit) (z : Bool) :
    idleSystem.Frame :=
  probeFrame (place := fun _ => 0) (readAt := idleRead)
    (other := idleOther) (budget_const 0) (budget_const (toDig 0)) idleOtherSpace
    (budget_const (encIn := encUnit) ()) idleTally q z

-- Use the native stack both with the cleared live word and with a forged word. The second test
-- enters at the digit leaf directly, so it also checks the guard in that leaf.
example :
    let q : ScoreTerminalTour.Request Unit Unit :=
      .pre (.score () (.pending 0 0 (toDig 0))) (.score .read)
    let request : Call Unit Unit := .inr (.inl q)
    let ans := ScoreTerminalTour.reply idleMotion 0 (idleRead ()) (fun _ s => ((), s)) q (0, ())
    (∃ W, Calls idleSystem.body idleSystem.encFrame (encPair encNat encUnit) () W []
      (((request, none), none), (0, ())) (2 * (encCall encUnit encUnit request).length + 7)
      (.inl ans.1, ans.2)) ∧
    idleSystem.leaf (((.inr (.inr .digit), [idleProbeFrame q true]), (1, ())), ()) =
      (.inr (.inl false), (1, ())) := by
  intro q request ans
  constructor
  · let state := (encPair encNat encUnit (0, ())).length
    let guard := (idleSystem.encFrame (.inr (.inr .guard), none)).length
    let digit := (idleSystem.encFrame (.inr (.inr .digit), none)).length
    let start := (idleSystem.encFrame (idleProbeFrame q false)).length
    let resume := (idleSystem.encFrame (idleProbeFrame q true)).length
    refine ⟨state + guard + digit + start + resume, ?_⟩
    exact probe_calls (motion := fun _ => idleMotion) (place := fun _ => 0)
      (readAt := idleRead) (other := idleOther) (budget_const 0)
      (budget_const (toDig 0)) idleOtherSpace (budget_const (encIn := encUnit) ()) idleTally
      () 0 0 (toDig 0) (0, ()) (fun _ s => ((), s)) (by change state ≤ _; omega)
      (by intro tag; cases tag <;> first | change guard ≤ _; omega | change digit ≤ _; omega)
      (by
        change ∀ z, (idleSystem.encFrame (idleProbeFrame q z)).length ≤ _
        intro z
        cases z
        · change start ≤ _; omega
        · change resume ≤ _; omega)
  · exact digit_leaf_rejects (place := fun _ => 0)
      (readAt := idleRead) (other := idleOther) (budget_const 0)
      (budget_const (toDig 0)) idleOtherSpace (budget_const (encIn := encUnit) ()) idleTally
      [idleProbeFrame q true] () (by decide)

-- A forward read uses the supplied digit. A completed suffix clips at the same precision
-- without reading a digit, through the actual evaluator leaf.
example :
    let read : ScoreTerminalTour.Request Unit Unit := .step (.score () (.suffix 0 0))
    let finish : ScoreTerminalTour.Request Unit Unit := .step (.score () (.suffix 5 372))
    ScoreTerminalTour.localReply (fun _ => true) 0 (toDig 1) read (0, ()) =
      (some (.inr (.score () (.pending 0 0 (toDig 1)))), (0, ())) ∧
    ScoreTerminalTour.digitOffset 0 finish 0 = none ∧
    idleSystem.leaf (((.inr (.inr .guard), [idleProbeFrame finish false]), (0, ())), ()) =
      (.inl (some (.inr (.score () .done))), (1, ())) := by
  exact ⟨rfl, rfl, rfl⟩

-- Both the read at offset zero and clipping at offset five use the native dispatcher.
example (i w : ℕ) :
    let q : ScoreTerminalTour.Request Unit Unit := .step (.score () (.suffix i w))
    let request : Call Unit Unit := .inr (.inl q)
    let ans := ScoreTerminalTour.reply idleMotion 0 (idleRead ()) (fun _ s => ((), s)) q (0, ())
    ∃ W, Calls idleSystem.body idleSystem.encFrame (encPair encNat encUnit) () W []
      (((request, none), none), (0, ())) (2 * (encCall encUnit encUnit request).length + 7)
      (.inl ans.1, ans.2) := by
  intro q request ans
  let liveBound := (encPair encNat encUnit (1, ())).length
  let guard := (idleSystem.encFrame (.inr (.inr .guard), none)).length
  let digit := (idleSystem.encFrame (.inr (.inr .digit), none)).length
  let start := (idleSystem.encFrame (idleProbeFrame q false)).length
  let resume := (idleSystem.encFrame (idleProbeFrame q true)).length
  let W := liveBound + guard + digit + start + resume
  refine ⟨W, ?_⟩
  refine forward_probe_calls (motion := fun _ => idleMotion) (place := fun _ => 0)
    (readAt := idleRead) (other := idleOther) (budget_const 0) (budget_const (toDig 0))
    idleOtherSpace (budget_const (encIn := encUnit) ()) idleTally () i w (0, ())
    (fun _ s => ((), s)) (fun s => s.1 ≤ 1) ?_ (by decide) ?_ ?_ ?_ ?_
  · intro live h
    rcases live with ⟨word, ⟨⟩⟩
    change word ≤ 1 at h
    have length := Turing.MultiTapeTM.length_encNat_mono h
    change (encPair encNat encUnit (word, ())).length ≤ W
    have bound : (encPair encNat encUnit (word, ())).length ≤ liveBound := by
      simp only [liveBound, length_encPair]
      omega
    exact bound.trans (by dsimp only [W]; omega)
  · intro tag
    cases tag
    · change guard ≤ W
      dsimp only [W]
      omega
    · change digit ≤ W
      dsimp only [W]
      omega
  · intro live _ hoff
    exact ScoreTerminalTour.localReply_eq idleMotion 0 (idleRead ()) (fun _ s => ((), s))
      (toDig 0) q live trivial (fun _ _ h => by rw [hoff] at h; cases h)
  · intro live h
    exact ScoreTerminalTour.reply_word_le idleMotion 0 (idleRead ()) (fun _ s => ((), s))
      q live h le_rfl
  · intro phase
    cases phase
    · change start ≤ W; dsimp only [W]; omega
    · change resume ≤ W; dsimp only [W]; omega

end RoutedScoreChecks

end CslibFrontierTests.PredecessorTour
