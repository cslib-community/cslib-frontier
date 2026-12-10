/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring

/-!
# Routes and wires on the wrapped de Bruijn graph

A route follows a switch setting through the wrapped de Bruijn graph: at every vertex the bit `dir
v` picks the successor. A wire constraint at a vertex passes its color to the successor along the
wire's edge, so a valid coloring is constant along a wired route, and routes that never share a
vertex carry independent colors. Routes and wires form the wiring layer of the reduction from
circuit satisfiability to de Bruijn coloring ([BenSassonSudan2008], §5.2, Definition 5.7 and
Theorem 5.8; [PolishchukSpielman1994]).

Every permutation of `(k + 1)`-bit words is realized by one static switch setting when the graph
has `(k + 1) ^ 2 ≤ m + 1` layers, from any starting layer
(`WrappedDeBruijnSwitchSchedule`, `exists_wrappedDeBruijnRoute_perm`). The wires along those
routes are colored by `exists_color_wrappedDeBruijnRoute_perm` when `(k + 1) ^ 2 ≤ m`.
`exists_color_wrappedDeBruijnWireGateInstance_iff` puts an optional Boolean gate on the same
local view. Source colors extend to a valid coloring of the wires and the gates if and only if
they extend to an assignment that stays constant on each wired route and equals the gate on the
two successor colors. The vertex color is the output, and the zero-successor and one-successor
colors are the inputs, in that order. Drawing a circuit as one coloring instance, the size
bounds and an executable callback remain open under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnRoute`: the route that follows a switch setting for `t` steps.
* `Cslib.PCP.wrappedDeBruijnRouteBits`: the edge bits read by a route.
* `Cslib.PCP.wrappedDeBruijnWireAccepts`: the wire constraint at one vertex.
* `Cslib.PCP.wrappedDeBruijnWireInstance`: the coloring instance with a wire constraint at every
  vertex.
* `Cslib.PCP.wrappedDeBruijnWireGateInstance`: the wire constraint and an optional Boolean gate
  at every vertex.

## Main results

* `Cslib.PCP.wrappedDeBruijnWalk_routeBits`: a route is the walk along its own edge bits.
* `Cslib.PCP.val_wrappedDeBruijnRoute_snd`: a route of length `t` advances the layer by `t`,
  cyclically.
* `Cslib.PCP.eq_of_wrappedDeBruijnRoute_eq`: routes that start in one layer and meet within
  `depth` steps meet at the same step.
* `Cslib.PCP.valid_wrappedDeBruijnWireInstance_iff`: a coloring satisfies the wire constraint at
  a vertex exactly when each wire passes its color one step.
* `Cslib.PCP.color_wrappedDeBruijnSuccessor_eq`: a wire passes its color one step.
* `Cslib.PCP.color_wrappedDeBruijnRoute_eq`: a valid coloring is constant along a wired route.
* `Cslib.PCP.exists_color_wrappedDeBruijnWireInstance`: routes from one layer that are injective
  at every step, up to `depth` steps, extend any source colors to a coloring that satisfies
  every wire constraint.
* `Cslib.PCP.exists_color_wrappedDeBruijnWireGateInstance_iff`: source colors extend to a valid
  coloring of the wires and the gates if and only if they extend to an assignment that is
  constant on each wired route and equals each gate on the two successor colors.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2.
* [A. Polishchuk and D. A. Spielman, *Nearly-linear size holographic proofs*]
  [PolishchukSpielman1994].
-/

public section

namespace Cslib.PCP

/-- The route from `v` that follows the switch setting `dir` at every vertex for `t` steps. -/
@[expose]
def wrappedDeBruijnRoute {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) : ℕ → WrappedDeBruijnVertex k m
  | 0 => v
  | t + 1 => wrappedDeBruijnSuccessor (dir (wrappedDeBruijnRoute dir v t))
      (wrappedDeBruijnRoute dir v t)

/-- The edge bits read by the first `t` steps of a route. -/
@[expose]
def wrappedDeBruijnRouteBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) : Fin t → ZMod 2 :=
  fun s => dir (wrappedDeBruijnRoute dir v s)

/-- A route is the walk along its own edge bits. -/
theorem wrappedDeBruijnWalk_routeBits {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    wrappedDeBruijnWalk v (wrappedDeBruijnRouteBits dir v t) = wrappedDeBruijnRoute dir v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hinit : Fin.init (wrappedDeBruijnRouteBits dir v (t + 1)) =
        wrappedDeBruijnRouteBits dir v t := rfl
    rw [wrappedDeBruijnWalk, hinit, ih]
    rfl

/-- A route of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnRoute_snd {k m : ℕ} (dir : WrappedDeBruijnVertex k m → ZMod 2)
    (v : WrappedDeBruijnVertex k m) (t : ℕ) :
    ((wrappedDeBruijnRoute dir v t).2 : ℕ) = (v.2 + t) % (m + 1) := by
  rw [← wrappedDeBruijnWalk_routeBits, val_wrappedDeBruijnWalk_snd]

/-- Two routes that start in the same layer and meet within `m` steps meet at the same step. -/
theorem eq_of_wrappedDeBruijnRoute_eq {k m : ℕ} {dir : WrappedDeBruijnVertex k m → ZMod 2}
    {v u : WrappedDeBruijnVertex k m} {s s' : ℕ} (hvu : v.2 = u.2) (hs : s ≤ m) (hs' : s' ≤ m)
    (h : wrappedDeBruijnRoute dir v s = wrappedDeBruijnRoute dir u s') : s = s' := by
  have h2 := congrArg (fun x => (x.2 : ℕ)) h
  simp only [val_wrappedDeBruijnRoute_snd, hvu] at h2
  have h3 : s ≡ s' [MOD m + 1] := Nat.ModEq.add_left_cancel' _ h2
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

/-- The wire constraint: a vertex whose wire leaves along edge bit `d` passes its color to its
successor along `d`. A vertex with no wire is unconstrained. -/
@[expose]
def wrappedDeBruijnWireAccepts {A : Type*} {k m : ℕ}
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2)) (v : WrappedDeBruijnVertex k m)
    (c : Fin 3 → A) : Prop :=
  ∀ d, wire v = some d → c (if d = 0 then 1 else 2) = c 0

/-- The wire instance: width `k + 1`, `m + 1` layers, and the wire constraint at every vertex. -/
@[expose]
def wrappedDeBruijnWireInstance (A : Type*) (k m : ℕ)
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2)) : WrappedDeBruijnColoringInstance A :=
  ⟨k, m, wrappedDeBruijnWireAccepts wire⟩

/-- The wire constraint at `v` holds for a coloring exactly when every wire leaving `v` along
`d` passes the color of `v` to its successor along `d`. -/
theorem valid_wrappedDeBruijnWireInstance_iff {A : Type*} {k m : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {v : WrappedDeBruijnVertex k m} :
    (wrappedDeBruijnWireInstance A k m wire).Valid color v ↔
      ∀ d, wire v = some d → color (wrappedDeBruijnSuccessor d v) = color v := by
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) d with rfl | rfl <;> rfl

/-- A wire passes the color one step along its direction. -/
theorem color_wrappedDeBruijnSuccessor_eq {A : Type*} {k m : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {v : WrappedDeBruijnVertex k m} {d : ZMod 2}
    (hv : (wrappedDeBruijnWireInstance A k m wire).Valid color v) (hd : wire v = some d) :
    color (wrappedDeBruijnSuccessor d v) = color v :=
  valid_wrappedDeBruijnWireInstance_iff.mp hv d hd

/-- Wire soundness: along a route whose vertices carry wires in the route's direction, a
valid coloring is constant. -/
theorem color_wrappedDeBruijnRoute_eq {A : Type*} {k m t : ℕ}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)} {color : WrappedDeBruijnVertex k m → A}
    {dir : WrappedDeBruijnVertex k m → ZMod 2} {v : WrappedDeBruijnVertex k m}
    (hwire : ∀ s < t,
      wire (wrappedDeBruijnRoute dir v s) = some (dir (wrappedDeBruijnRoute dir v s)))
    (hvalid : ∀ s < t,
      (wrappedDeBruijnWireInstance A k m wire).Valid color (wrappedDeBruijnRoute dir v s)) :
    color (wrappedDeBruijnRoute dir v t) = color v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (color_wrappedDeBruijnSuccessor_eq (hvalid t (by omega)) (hwire t (by omega))).trans
      (ih (fun s hs => hwire s (by omega)) (fun s hs => hvalid s (by omega)))

/-- Wire completeness: if the sources lie in one layer, the routes from them run at most `m`
steps and are injective in the source at every step, and wires sit exactly on the first `t`
steps of those routes, then every choice of source colors extends to a coloring that satisfies
every wire constraint. Injectivity at every step makes the routes vertex-disjoint across steps
too, because routes from one layer meet only at equal steps
(`eq_of_wrappedDeBruijnRoute_eq`). -/
theorem exists_color_wrappedDeBruijnWireInstance {A : Type*} [Inhabited A] {ι : Type*}
    {k m t : ℕ} {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)}
    {dir : WrappedDeBruijnVertex k m → ZMod 2} {src : ι → WrappedDeBruijnVertex k m}
    (ht : t ≤ m) (hlayer : ∀ a b, (src a).2 = (src b).2)
    (hinj : ∀ s ≤ t, Function.Injective fun a => wrappedDeBruijnRoute dir (src a) s)
    (hon : ∀ a, ∀ s < t, wire (wrappedDeBruijnRoute dir (src a) s) =
      some (dir (wrappedDeBruijnRoute dir (src a) s)))
    (hoff : ∀ u, wire u ≠ none → ∃ a, ∃ s < t, wrappedDeBruijnRoute dir (src a) s = u)
    (val : ι → A) :
    ∃ color : WrappedDeBruijnVertex k m → A, (∀ a, color (src a) = val a) ∧
      ∀ v, (wrappedDeBruijnWireInstance A k m wire).Valid color v := by
  classical
  have hdisj : ∀ a b s s', s ≤ t → s' ≤ t →
      wrappedDeBruijnRoute dir (src a) s = wrappedDeBruijnRoute dir (src b) s' → a = b := by
    intro a b s s' hs hs' h
    obtain rfl := eq_of_wrappedDeBruijnRoute_eq (hlayer a b) (hs.trans ht) (hs'.trans ht) h
    exact hinj s hs h
  let color : WrappedDeBruijnVertex k m → A := fun u =>
    if h : ∃ a, ∃ s ≤ t, wrappedDeBruijnRoute dir (src a) s = u then val h.choose else default
  have hcolor : ∀ a, ∀ s ≤ t, color (wrappedDeBruijnRoute dir (src a) s) = val a := by
    intro a s hs
    have h : ∃ b, ∃ r ≤ t,
        wrappedDeBruijnRoute dir (src b) r = wrappedDeBruijnRoute dir (src a) s :=
      ⟨a, s, hs, rfl⟩
    obtain ⟨s', hs', he⟩ := Classical.choose_spec h
    have hc : color (wrappedDeBruijnRoute dir (src a) s) = val (Classical.choose h) := by
      simp only [color, h, ↓reduceDIte]
    rw [hc, hdisj _ _ _ _ hs' hs he]
  refine ⟨color, fun a => hcolor a 0 (Nat.zero_le _), fun u => ?_⟩
  refine valid_wrappedDeBruijnWireInstance_iff.mpr fun d hd => ?_
  obtain ⟨a, s, hs, rfl⟩ := hoff u (by simp [hd])
  rw [hon a s hs, Option.some_inj] at hd
  subst hd
  exact (hcolor a (s + 1) hs).trans (hcolor a s hs.le).symm

/-- Wires together with an optional Boolean gate at every vertex. `k` and `m` are the word-width
and layer parameters, as in `wrappedDeBruijnWireInstance`. The gate reads the same three colors
as the wire constraint. Its output is the vertex color `c 0`, and its inputs are the
zero-successor color `c 1` and the one-successor color `c 2`, in that order. `none` adds no
gate. A unary operation is a function of the zero successor that ignores the one successor. A
vertex may carry both a wire and a gate; the coloring then has to satisfy both, and the two
constraints can disagree. -/
@[expose]
def wrappedDeBruijnWireGateInstance (k m : ℕ)
    (wire : WrappedDeBruijnVertex k m → Option (ZMod 2))
    (gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)) :
    WrappedDeBruijnColoringInstance Bool :=
  ⟨k, m, fun v c =>
    wrappedDeBruijnWireAccepts wire v c ∧ ∀ f, gate v = some f → c 0 = f (c 1) (c 2)⟩

/-- Source colors extend along the wired routes to a coloring of `wrappedDeBruijnWireGateInstance`
if and only if they extend to an assignment that carries each source color unchanged through
step `t` and, at every gate, equals that gate applied to the zero-successor and one-successor
colors.

`hon` places the wire at each route step `s < t` in the direction `dir` takes there. `hoff`
says every wire lies on one of those steps. The wire constraints are then exactly constancy on
the routes: a valid coloring is constant by `color_wrappedDeBruijnRoute_eq`, and an assignment
that is already constant on the routes satisfies every wire. The gate equations are imposed on
the same assignment, so a gate that disagrees with the color a wire carries makes both sides
false. Routes may share vertices. If they do and the source colors disagree, both sides are
false, with no injectivity or layer hypothesis.

The routes, the wires and the gates are given. This does not draw a circuit or choose the
routes. That construction, the size bounds and the reduction remain open (#8457). -/
theorem exists_color_wrappedDeBruijnWireGateInstance_iff {k m t : ℕ} {ι : Type*}
    {wire : WrappedDeBruijnVertex k m → Option (ZMod 2)}
    {gate : WrappedDeBruijnVertex k m → Option (Bool → Bool → Bool)}
    {dir : WrappedDeBruijnVertex k m → ZMod 2}
    {src : ι → WrappedDeBruijnVertex k m}
    (hon : ∀ a, ∀ s < t,
      wire (wrappedDeBruijnRoute dir (src a) s) =
        some (dir (wrappedDeBruijnRoute dir (src a) s)))
    (hoff : ∀ u, wire u ≠ none →
      ∃ a, ∃ s < t, wrappedDeBruijnRoute dir (src a) s = u)
    (val : ι → Bool) :
    (∃ color : WrappedDeBruijnVertex k m → Bool,
      (∀ a, color (src a) = val a) ∧
        ∀ v, (wrappedDeBruijnWireGateInstance k m wire gate).Valid color v) ↔
      (∃ assign : WrappedDeBruijnVertex k m → Bool,
        (∀ a, ∀ s ≤ t, assign (wrappedDeBruijnRoute dir (src a) s) = val a) ∧
          ∀ v f, gate v = some f →
            assign v = f (assign (wrappedDeBruijnSuccessor 0 v))
              (assign (wrappedDeBruijnSuccessor 1 v))) := by
  constructor
  · rintro ⟨color, hsrc, hvalid⟩
    refine ⟨color, fun a s hs => ?_, fun v f hf => ?_⟩
    · have hconst : color (wrappedDeBruijnRoute dir (src a) s) = color (src a) :=
        color_wrappedDeBruijnRoute_eq (fun r hr => hon a r (Nat.lt_of_lt_of_le hr hs))
          (fun r _ => (hvalid (wrappedDeBruijnRoute dir (src a) r)).1)
      exact hconst.trans (hsrc a)
    · exact (hvalid v).2 f hf
  · rintro ⟨assign, hcarry, hgate⟩
    refine ⟨assign, fun a => hcarry a 0 (Nat.zero_le _), fun v => ?_⟩
    have hwire : (wrappedDeBruijnWireInstance Bool k m wire).Valid assign v :=
      valid_wrappedDeBruijnWireInstance_iff.mpr fun d hd => by
        obtain ⟨a, s, hs, rfl⟩ := hoff v (hd ▸ Option.some_ne_none d)
        rw [hon a s hs, Option.some_inj] at hd
        subst hd
        rw [show wrappedDeBruijnSuccessor (dir (wrappedDeBruijnRoute dir (src a) s))
              (wrappedDeBruijnRoute dir (src a) s) =
              wrappedDeBruijnRoute dir (src a) (s + 1) from rfl,
            hcarry a (s + 1) hs, hcarry a s hs.le]
    dsimp only [WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnWireGateInstance,
      wrappedDeBruijnWireInstance] at hwire ⊢
    exact ⟨hwire, fun f hf => hgate v f hf⟩

end Cslib.PCP
