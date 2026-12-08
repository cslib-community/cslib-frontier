/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Communication.KarchmerWigderson
import CslibFrontier.Computability.Communication.Operations

/-!
# Karchmer–Wigderson protocol composition

Given Karchmer–Wigderson protocols `p` for `f : BooleanFunction m` and `q` for
`g : BooleanFunction k`, Alice and Bob can solve the Karchmer–Wigderson game for `f ⋄ g` in depth
at most `p.depth + q.depth` [KarchmerWigderson1990], [KarchmerRazWigderson1995],
[KushilevitzNisan1997]:

1. Both players run `p` on the block evaluations `fun i => g (BitString.block · i)` to locate a
   block index `i : Fin m` where `g (BitString.block x i) ≠ g (BitString.block y i)`.
2. In the monotone game (`ExceedsAt`), `g (BitString.block x i) = true` and
   `g (BitString.block y i) = false` already hold at every leaf, so running `q` directly on block
   `i` yields `Protocol.monotoneKWCompose` of exact depth `p.depth + q.depth`
   (`Monotone.exists_kwProtocol_comp`).
3. In the non-monotone game (`DiffersAt`), at any reachable leaf `output i` of `p` with surviving
   input sets `A` and `B`, soundness on `A × B` forces `x' i` to take one constant value across
   `A` and the opposite value across `B`, so plugging in either `q` or `q.swap` on block `i`
   yields `Protocol.kwCompose` of exact depth `p.depth + q.depth`
   (`Boolean.exists_kwProtocol_comp`).

These direct protocol compositions give the unconditional Karchmer–Wigderson communication
complexity upper bounds for `f ⋄ g` (`Boolean.ecomplexity_differsAt_blockCompose_le` and
`Monotone.ecomplexity_exceedsAt_blockCompose_le`).

**Scope note.** Only unconditional protocol-composition constructions and upper bounds are proved
here. The Karchmer–Raz–Wigderson conjecture [KarchmerRazWigderson1995] (proving matching or
super-logarithmic lower bounds for KW protocol composition) remains open and is not claimed.

## Main definitions

* `Cslib.Communication.Protocol.kwCompose`: compose two `KWProtocol`s for the `DiffersAt` game of
  `f ⋄ g` without adding a distinguishing bit.
* `Cslib.Communication.Protocol.monotoneKWCompose`: compose two `KWProtocol`s for the `ExceedsAt`
  game of `f ⋄ g`.

## Main results

* `Cslib.Communication.Protocol.depth_kwCompose`,
  `Cslib.Communication.Protocol.solves_kwCompose`: depth and correctness of `kwCompose`.
* `Cslib.Communication.Protocol.depth_monotoneKWCompose`,
  `Cslib.Communication.Protocol.solves_monotoneKWCompose`: depth and correctness of
  `monotoneKWCompose`.
* `Cslib.Circuits.Boolean.exists_kwProtocol_comp`,
  `Cslib.Circuits.Boolean.ecomplexity_differsAt_blockCompose_le`: KW-protocol composition bridge
  for `DiffersAt`.
* `Cslib.Circuits.Monotone.exists_kwProtocol_comp`,
  `Cslib.Circuits.Monotone.ecomplexity_exceedsAt_blockCompose_le`: monotone KW-protocol
  composition bridge for `ExceedsAt`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib

open BitString

namespace Communication.Protocol

variable {m k : ℕ}

/-! ### Non-monotone KW protocol composition (`DiffersAt`) -/

open Classical in
/-- Compose an outer protocol `p` on `Fin m` with an inner protocol `q` on `Fin k` for `f ⋄ g`
relative to the surviving outer Alice set `A`. At an internal node, Alice or Bob simulates `p` on
their block evaluations `fun i => g (block · i)`. At a leaf `output i`, soundness of `p` on `A × B`
forces `x' i` to be constant on `A` and opposite on `B` whenever `B` is nonempty, so
`∃ x' ∈ A, x' i = true` determines whether to run `q` or `q.swap` on block `i`. -/
noncomputable def kwCompose (g : BooleanFunction k) :
    KWProtocol (Fin m) → KWProtocol (Fin k) → Set (BitString m) → KWProtocol (Fin (m * k))
  | .output i, q, A =>
    let q' := if ∃ x' ∈ A, x' i = true then q else q.swap
    (q'.comap (fun x => block x i) (fun y => block y i)).map fun j => finProdFinEquiv (i, j)
  | .alice send p₀ p₁, q, A =>
    .alice (fun x => send fun i => g (block x i))
      (kwCompose g p₀ q {x' ∈ A | send x' = false})
      (kwCompose g p₁ q {x' ∈ A | send x' = true})
  | .bob send p₀ p₁, q, A =>
    .bob (fun y => send fun i => g (block y i))
      (kwCompose g p₀ q A)
      (kwCompose g p₁ q A)

/-- `kwCompose g p q A` has exact depth `p.depth + q.depth`. -/
@[simp] theorem depth_kwCompose (g : BooleanFunction k) (p : KWProtocol (Fin m))
    (q : KWProtocol (Fin k)) (A : Set (BitString m)) :
    (kwCompose g p q A).depth = p.depth + q.depth := by
  induction p generalizing A with
  | output i =>
    dsimp only [kwCompose]
    split_ifs <;> simp
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [kwCompose, depth_alice, depth_bob, ih₀, ih₁]
    omega

/-- If `p` solves `DiffersAt` on `A × B` and `q` solves `DiffersAt` on `{u | g u = true} ×
{v | g v = false}`, then `kwCompose g p q A` solves `DiffersAt` on inputs whose block-`g` vectors
lie in `A` and `B`. -/
theorem solves_kwCompose {g : BooleanFunction k} {p : KWProtocol (Fin m)}
    {q : KWProtocol (Fin k)} {A B : Set (BitString m)}
    (hp : p.Solves DiffersAt A B)
    (hq : q.Solves DiffersAt {u | g u = true} {v | g v = false}) :
    (kwCompose g p q A).Solves DiffersAt
      {x : BitString (m * k) | (fun i => g (block x i)) ∈ A}
      {y : BitString (m * k) | (fun i => g (block y i)) ∈ B} := by
  induction p generalizing A B with
  | output i =>
    intro x hx y hy
    have hxy : g (block x i) ≠ g (block y i) := hp _ hx _ hy
    dsimp only [kwCompose]
    split_ifs with hcond
    · rcases hcond with ⟨z, hz, hzi⟩
      have hyi : g (block y i) = false :=
        Bool.eq_false_iff.2 (Ne.symm (by
          simpa only [run_output, differsAt_iff, hzi] using hp z hz _ hy))
      have hxi : g (block x i) = true := Bool.eq_true_of_not_eq_false (hyi ▸ hxy)
      simpa only [run_map, run_comap, differsAt_iff, block_apply] using
        hq (block x i) hxi (block y i) hyi
    · have hxi : g (block x i) = false :=
        Bool.eq_false_iff.2 fun hxtrue => hcond ⟨_, hx, hxtrue⟩
      have hyi : g (block y i) = true := Bool.eq_true_of_not_eq_false (hxi ▸ hxy.symm)
      simpa only [run_map, run_comap, run_swap, differsAt_iff, block_apply] using
        (hq (block y i) hyi (block x i) hxi).symm
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro x hx y hy
    cases hs : send fun i => g (block x i)
    · have h₀ := ih₀ (A := {x' ∈ A | send x' = false}) (B := B) fun x' hx' y' hy' => by
        simpa only [run_alice, hx'.2, Bool.cond_false] using hp x' hx'.1 y' hy'
      simpa only [kwCompose, run_alice, hs, Bool.cond_false] using h₀ x ⟨hx, hs⟩ y hy
    · have h₁ := ih₁ (A := {x' ∈ A | send x' = true}) (B := B) fun x' hx' y' hy' => by
        simpa only [run_alice, hx'.2, Bool.cond_true] using hp x' hx'.1 y' hy'
      simpa only [kwCompose, run_alice, hs, Bool.cond_true] using h₁ x ⟨hx, hs⟩ y hy
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro x hx y hy
    cases hs : send fun i => g (block y i)
    · have h₀ := ih₀ (A := A) (B := {y' ∈ B | send y' = false}) fun x' hx' y' hy' => by
        simpa only [run_bob, hy'.2, Bool.cond_false] using hp x' hx' y' hy'.1
      simpa only [kwCompose, run_bob, hs, Bool.cond_false] using h₀ x hx y ⟨hy, hs⟩
    · have h₁ := ih₁ (A := A) (B := {y' ∈ B | send y' = true}) fun x' hx' y' hy' => by
        simpa only [run_bob, hy'.2, Bool.cond_true] using hp x' hx' y' hy'.1
      simpa only [kwCompose, run_bob, hs, Bool.cond_true] using h₁ x hx y ⟨hy, hs⟩

/-! ### Monotone KW protocol composition (`ExceedsAt`) -/

/-- Compose an outer monotone KW protocol `p` on `Fin m` with an inner monotone KW protocol `q` on
`Fin k` for `f ⋄ g`: run `p` on `fun i => g (block · i)`, and at leaf `i` run `q` on block `i`.
Unlike the non-monotone case, `ExceedsAt` already fixes `g (block x i) = true` and
`g (block y i) = false`, so no case split or player swap is needed. -/
def monotoneKWCompose (g : BooleanFunction k) (p : KWProtocol (Fin m))
    (q : KWProtocol (Fin k)) : KWProtocol (Fin (m * k)) :=
  (p.comap (fun x i => g (block x i)) (fun y i => g (block y i))).bind fun i =>
    (q.comap (fun x => block x i) (fun y => block y i)).map fun j => finProdFinEquiv (i, j)

/-- `monotoneKWCompose g p q` has exact depth `p.depth + q.depth`. -/
@[simp] theorem depth_monotoneKWCompose (g : BooleanFunction k) (p : KWProtocol (Fin m))
    (q : KWProtocol (Fin k)) :
    (monotoneKWCompose g p q).depth = p.depth + q.depth := by
  unfold monotoneKWCompose
  induction p with
  | output i => simp [comap, bind]
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [comap, bind, depth_alice, depth_bob, ih₀, ih₁]
    omega

/-- If `p` and `q` solve the monotone KW games of `f` and `g` (on `A × B` and
`{u | g u = true} × {v | g v = false}`), then `monotoneKWCompose g p q` solves `ExceedsAt` on the
corresponding lifted sets. -/
theorem solves_monotoneKWCompose {g : BooleanFunction k} {p : KWProtocol (Fin m)}
    {q : KWProtocol (Fin k)} {A B : Set (BitString m)}
    (hp : p.Solves ExceedsAt A B)
    (hq : q.Solves ExceedsAt {u | g u = true} {v | g v = false}) :
    (monotoneKWCompose g p q).Solves ExceedsAt
      {x : BitString (m * k) | (fun i => g (block x i)) ∈ A}
      {y : BitString (m * k) | (fun i => g (block y i)) ∈ B} := by
  intro x hx y hy
  set i := p.run (fun i => g (block x i)) (fun i => g (block y i))
  have hi : ExceedsAt (fun a => g (block x a)) (fun a => g (block y a)) i := hp _ hx _ hy
  have hj := hq (block x i) hi.1 (block y i) hi.2
  simpa only [monotoneKWCompose, run_bind, run_comap, run_map, exceedsAt_iff, block_apply] using hj

end Communication.Protocol

namespace Circuits

open Communication

/-- Shared helper reducing `Protocol.ecomplexity` composition to protocol-level composition. -/
private theorem ecomplexity_blockCompose_le_of_comp {m k : ℕ}
    (R : ∀ {n : ℕ}, BitString n → BitString n → Fin n → Prop)
    (f : BooleanFunction m) (g : BooleanFunction k)
    (hcomp : ∀ {p : KWProtocol (Fin m)} {q : KWProtocol (Fin k)},
      p.Solves R {x | f x = true} {y | f y = false} →
      q.Solves R {u | g u = true} {v | g v = false} →
      ∃ r : KWProtocol (Fin (m * k)),
        r.Solves R {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ∧
          r.depth ≤ p.depth + q.depth) :
    Protocol.ecomplexity R {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ≤
      Protocol.ecomplexity R {x | f x = true} {y | f y = false} +
        Protocol.ecomplexity R {u | g u = true} {v | g v = false} := by
  by_cases hf : ∃ p : KWProtocol (Fin m), p.Solves R {x | f x = true} {y | f y = false}
  · by_cases hg : ∃ q : KWProtocol (Fin k), q.Solves R {u | g u = true} {v | g v = false}
    · obtain ⟨p, hp, hdp⟩ := Protocol.exists_solves_depth_eq_ecomplexity hf
      obtain ⟨q, hq, hdq⟩ := Protocol.exists_solves_depth_eq_ecomplexity hg
      obtain ⟨r, hr, hdr⟩ := hcomp hp hq
      refine (Protocol.ecomplexity_le_depth hr).trans ?_
      rw [← hdp, ← hdq]
      exact_mod_cast hdr
    · simp [not_ne_iff.1 (Protocol.ecomplexity_ne_top_iff.not.2 hg)]
  · simp [not_ne_iff.1 (Protocol.ecomplexity_ne_top_iff.not.2 hf)]

namespace Boolean

/-- **Karchmer–Wigderson protocol composition (`DiffersAt`).** Protocols `p` and `q` solving the
Karchmer–Wigderson games of `f` and `g` compose to a protocol solving the Karchmer–Wigderson game
of `f ⋄ g` in depth at most `p.depth + q.depth`. -/
theorem exists_kwProtocol_comp {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    {p : KWProtocol (Fin m)} {q : KWProtocol (Fin k)}
    (hp : p.Solves DiffersAt {x | f x = true} {y | f y = false})
    (hq : q.Solves DiffersAt {u | g u = true} {v | g v = false}) :
    ∃ r : KWProtocol (Fin (m * k)),
      r.Solves DiffersAt {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ∧
        r.depth ≤ p.depth + q.depth :=
  ⟨Protocol.kwCompose g p q {x | f x = true},
    Protocol.solves_kwCompose hp hq,
    (Protocol.depth_kwCompose g p q _).le⟩

/-- **KW communication complexity upper bound under block composition.** -/
theorem ecomplexity_differsAt_blockCompose_le {m k : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction k) :
    Protocol.ecomplexity DiffersAt {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ≤
      Protocol.ecomplexity DiffersAt {x | f x = true} {y | f y = false} +
        Protocol.ecomplexity DiffersAt {u | g u = true} {v | g v = false} :=
  ecomplexity_blockCompose_le_of_comp DiffersAt f g exists_kwProtocol_comp

end Boolean

namespace Monotone

/-- **Monotone Karchmer–Wigderson protocol composition (`ExceedsAt`).** Monotone KW protocols `p`
and `q` for `f` and `g` compose to a monotone KW protocol for `f ⋄ g` of depth at most
`p.depth + q.depth`. -/
theorem exists_kwProtocol_comp {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    {p : KWProtocol (Fin m)} {q : KWProtocol (Fin k)}
    (hp : p.Solves ExceedsAt {x | f x = true} {y | f y = false})
    (hq : q.Solves ExceedsAt {u | g u = true} {v | g v = false}) :
    ∃ r : KWProtocol (Fin (m * k)),
      r.Solves ExceedsAt {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ∧
        r.depth ≤ p.depth + q.depth :=
  ⟨Protocol.monotoneKWCompose g p q,
    Protocol.solves_monotoneKWCompose hp hq,
    (Protocol.depth_monotoneKWCompose g p q).le⟩

/-- **Monotone KW communication complexity upper bound under block composition.** -/
theorem ecomplexity_exceedsAt_blockCompose_le {m k : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction k) :
    Protocol.ecomplexity ExceedsAt {x | (f ⋄ g) x = true} {y | (f ⋄ g) y = false} ≤
      Protocol.ecomplexity ExceedsAt {x | f x = true} {y | f y = false} +
        Protocol.ecomplexity ExceedsAt {u | g u = true} {v | g v = false} :=
  ecomplexity_blockCompose_le_of_comp ExceedsAt f g exists_kwProtocol_comp

end Monotone

end Circuits

end Cslib
