/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Specialize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time Kleene's second recursion theorem

This module generalizes the two-way recursion theorem in
`CslibFrontier/Computability/Machines/Turing/MultiTape/Halting/Rice.lean` and the description-size
bounds in `SMNBounds.lean` / `Specialize.lean` to the full **polynomial-time Kleene second
recursion theorem** with explicit step-count transfer and quadratic encoded description lengths in
native `Turing.MultiTapeTM.Universal` ([Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248][Sipser2013];
[Moschovakis, pp. 189-190][Moschovakis2010]; [Kleene, §2, p. 153][Kleene1938]).

For any polynomial-time description transformer `F : Desc × α → Desc`,
`Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint_param` constructs a polynomial-time family
`e : α → Desc` whose description length grows quadratically in `(encP p).length + 1`, whose
`runWord` input-output behavior agrees identically with `F (e p, p)`, and which transfers any
`t`-step run of `F (e p, p)` to a run of `e p` within `C * (t + (encP p).length + x.length + 1) ^ K`
steps. Specializing to `Unit` yields the non-parametric fixed-point theorem
`Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint`. For total polynomial-time self-referential
functions `body : Desc × α → List Bool`,
`Turing.MultiTapeTM.Universal.exists_polyTime_selfRef` realizes `a ↦ body (e, a)` directly through
`Universal.specialize` without universal search overhead.

## Main definitions

* `Turing.MultiTapeTM.Universal.paramSelfDesc`: hardwires both a controller description `G` and a
  framed parameter `p` into `G` to support parametric self-reference.
* `Turing.MultiTapeTM.Universal.constBitDesc`: single-step constant-bit machine description.

## Main results

* `Turing.MultiTapeTM.Universal.runWord_eq_of_eq_some`,
  `Turing.MultiTapeTM.Universal.exists_runWord_isSome_iff_halts`,
  `Turing.MultiTapeTM.Universal.runWord_hardwire`,
  `Turing.MultiTapeTM.Universal.runWord_specialize`: determinism, halting equivalence, and exact
  step-count transfer for `runWord` under `hardwire` and `specialize`.
* `Turing.MultiTapeTM.Universal.exists_desc_of_polyTime`: realizes any polynomial-time bit-output
  function as a `Desc` with an explicit polynomial `runWord` clock.
* `Turing.MultiTapeTM.Universal.descLen_paramSelfDesc_le`,
  `Turing.MultiTapeTM.Universal.computableInPolyTime_paramSelfDesc`,
  `Turing.MultiTapeTM.Universal.runWord_paramSelfDesc`: quadratic length bound, polynomial-time
  compilation, and exact step map for `paramSelfDesc`.
* `Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint_param`,
  `Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint`: parametric and non-parametric
  polynomial-time Kleene fixed-point theorems with explicit polynomial step-count transfer.
* `Turing.MultiTapeTM.Universal.exists_polyTime_selfRef`: direct self-referential polynomial-time
  machine construction.
* `Turing.MultiTapeTM.Universal.runWord_constBitDesc`: exact one-step evaluation of `constBitDesc`.

## References

* [M. Sipser, *Introduction to the Theory of Computation* (3rd ed.), §6.1, Theorem 6.3,
  p. 248][Sipser2013]
* [Y. N. Moschovakis, *Kleene's Amazing Second Recursion Theorem*, pp. 189-190][Moschovakis2010]
* [S. C. Kleene, *On Notation for Ordinal Numbers*, §2, p. 153][Kleene1938]
* Time-transfer formulation of Kleene's fixed-point theorem informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner (`Tactic/EncLen`),
  Clément Trecourt, and Edward Lockhart (`Halting/UnboundedSearch`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Turing.MultiTapeTM.Universal

/-! ### Determinism, halting, and exact step-count maps for `runWord` -/

/-- Determinism of `runWord`: any two halted runs of `d` on `w` return the same bit word. -/
theorem runWord_eq_of_eq_some {d : Desc} {w o₁ o₂ : List Bool} {t₁ t₂ : ℕ}
    (h₁ : runWord d w t₁ = some o₁) (h₂ : runWord d w t₂ = some o₂) : o₁ = o₂ := by
  rcases le_total t₁ t₂ with h | h
  · exact Option.some.inj ((runWord_mono h h₁).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (runWord_mono h h₂))

/-- `runWord` eventually succeeds on `w` if and only if `d` halts on `w.map eBit`. -/
theorem exists_runWord_isSome_iff_halts {d : Desc} {w : List Bool} :
    (∃ t, (runWord d w t).isSome = true) ↔ d.Halts (w.map eBit) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨u, hu, -⟩ := runWord_eq_some_iff.mp ho
    exact ⟨t, congrArg Prod.snd hu⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold runWord universal
    simp [ht]

/-- Exact step-count map for `runWord` under `hardwire`. -/
theorem runWord_hardwire (d : Desc) (p x : List Bool) (t : ℕ) :
    runWord (hardwire d p) x (2 * (p.length + x.length) + 4 + t) = runWord d (p ++ x) t := by
  unfold runWord universal simulate
  dsimp only
  rw [Hardwire.iterate_hardwire]
  simp [Redirect.redirectCfg]

/-- Exact step-count map for `runWord` under `specialize`. -/
@[simp, scoped grind =]
theorem runWord_specialize (controller program : Desc) (x : List Bool) (t : ℕ) :
    runWord (specialize controller program) x (specializePrepareSteps program x + t) =
      runWord controller (delimit (eDesc program) ++ x) t := by
  unfold runWord
  rw [universal_specialize]

/-- Convert a `ComputesInTimeAndSpace` witness on a finite binary machine into a `runWord`
equality on its universal description. -/
theorem runWord_desc_of_computesInTimeAndSpace {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) {tm : MultiTapeTM k Bool State} {w o : List Bool} {t s : ℕ}
    (h : tm.ComputesInTimeAndSpace w o t s) :
    runWord (desc eS eBit tm) w t = some o := by
  obtain ⟨p, hp_head, hp_halt, hp_out, hp_len, -⟩ :=
    tm.computesInTimeAndSpace_iff_exists_runPath.mp h
  have hlast : p.last = tm.runFrom (tm.initCfg w) p.length :=
    (tm.runPath_last_eq_runFrom p).trans (congrArg (fun c => tm.runFrom c p.length) hp_head)
  rw [hlast] at hp_halt hp_out
  simpa only [hp_out] using runWord_desc_of_halted eS tm hp_halt hp_len

/-- Every polynomial-time bit-output function is realized by a universal description with an
explicit polynomial `runWord` clock. -/
theorem exists_desc_of_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ∃ (d : Desc) (C K : ℕ),
      ∀ a, runWord d (enc a) (C * ((enc a).length + 1) ^ K) = some (f a) := by
  obtain ⟨C, K, k, State, _, tm, htm⟩ := computableInPolyTime_exists_timeAndSpace hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  exact ⟨desc eS eBit tm, C, K, fun a => runWord_desc_of_computesInTimeAndSpace eS (htm a)⟩

/-! ### Parametric self-application prefix -/

/-- Hardwire the self-delimiting encodings of both `G` and parameter `p` before the residual input
of `G`, matching `encProd eDesc (encProd encP encBits) (G, (p, x))`. -/
@[expose] def paramSelfDesc {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α) : Desc :=
  hardwire G (delimit (eDesc G) ++ delimit (encP p))

/-- Producing `paramSelfDesc G encP p` from `(G, p)` is polynomial time. -/
theorem computableInPolyTime_paramSelfDesc_pair {α : Type} (encP : α ↪ List Bool) :
    ComputableInPolyTime (fun q : Desc × α => paramSelfDesc q.1 encP q.2)
      (encProd eDesc encP) eDesc := by
  have h1 : ComputableInPolyTime (fun q : Desc × α => eDesc q.1) (encProd eDesc encP) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst eDesc encP)
  have h2 : ComputableInPolyTime (fun q : Desc × α => encP q.2) (encProd eDesc encP) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd eDesc encP)
  exact computableInPolyTime_hardwire_comp (ComputableInPolyTime.fst eDesc encP) (by polytime)

/-- For fixed controller `G`, `p ↦ paramSelfDesc G encP p` is polynomial time. -/
theorem computableInPolyTime_paramSelfDesc {α : Type} (G : Desc) (encP : α ↪ List Bool) :
    ComputableInPolyTime (paramSelfDesc G encP) encP eDesc :=
  (computableInPolyTime_paramSelfDesc_pair encP).comp
    ((ComputableInPolyTime.const G).prod ComputableInPolyTime.id')

/-- Concrete quadratic upper bound on `descLen (paramSelfDesc G encP p)`. -/
theorem descLen_paramSelfDesc_le {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α) :
    descLen (paramSelfDesc G encP p) ≤
      2500 * (4 * descLen G + 3) ^ 2 * ((encP p).length + 1) ^ 2 := by
  have hhw := Hardwire.descLen_hardwire_le G (delimit (eDesc G) ++ delimit (encP p))
  have hlen : (encProd eDesc encBits (G, delimit (eDesc G) ++ delimit (encP p))).length ≤
      (4 * descLen G + 3) * ((encP p).length + 1) := by
    simp only [length_encProd, List.length_append, length_delimit, descLen, encBits_apply]
    nlinarith
  calc descLen (paramSelfDesc G encP p)
      ≤ 2500 * (encProd eDesc encBits (G, delimit (eDesc G) ++ delimit (encP p))).length ^ 2 := hhw
    _ ≤ 2500 * ((4 * descLen G + 3) * ((encP p).length + 1)) ^ 2 :=
        Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hlen 2)
    _ = 2500 * (4 * descLen G + 3) ^ 2 * ((encP p).length + 1) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_assoc]

/-- Exact step-count map for `paramSelfDesc G encP p` on input `x`. -/
theorem runWord_paramSelfDesc {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α)
    (x : List Bool) (t : ℕ) :
    runWord (paramSelfDesc G encP p) x
        (4 * descLen G + 4 * (encP p).length + 2 * x.length + 8 + t) =
      runWord G (encProd eDesc (encProd encP encBits) (G, (p, x))) t := by
  have hstep : 4 * descLen G + 4 * (encP p).length + 2 * x.length + 8 =
      2 * ((delimit (eDesc G) ++ delimit (encP p)).length + x.length) + 4 := by
    enc_len [descLen]
  rw [paramSelfDesc, hstep, runWord_hardwire]
  simp [encProd, List.append_assoc]

/-! ### Polynomial-time Kleene second recursion theorem -/

private theorem kleene_param_time_bound (C_s D_s lenG t lp lx : ℕ) :
    4 * lenG + 4 * lp + 2 * lx + 8 +
      C_s * (t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1) ^ D_s ≤
      (4 * lenG + 8 + C_s * (2 * lenG + 3) ^ D_s) * (t + lp + lx + 1) ^ max 1 D_s := by
  set B := t + lp + lx + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have h1 : 4 * lenG + 4 * lp + 2 * lx + 8 ≤ (4 * lenG + 8) * B ^ max 1 D_s := by
    have hlin : 4 * lenG + 4 * lp + 2 * lx + 8 ≤ (4 * lenG + 8) * B := by
      dsimp only [B]
      nlinarith
    exact hlin.trans (Nat.mul_le_mul_left _
      (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 D_s)))
  have h2 : C_s * (t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1) ^ D_s ≤
      C_s * (2 * lenG + 3) ^ D_s * B ^ max 1 D_s := by
    have hbase : t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1 ≤ (2 * lenG + 3) * B := by
      dsimp only [B]
      nlinarith
    calc C_s * (t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1) ^ D_s
        ≤ C_s * ((2 * lenG + 3) * B) ^ D_s := Nat.mul_le_mul_left C_s (Nat.pow_le_pow_left hbase _)
      _ = C_s * (2 * lenG + 3) ^ D_s * B ^ D_s := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ C_s * (2 * lenG + 3) ^ D_s * B ^ max 1 D_s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 D_s))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- **Parametric polynomial-time Kleene second recursion theorem**
([Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248][Sipser2013];
[Moschovakis, pp. 189-190][Moschovakis2010]; polynomial-time step-transfer strengthening):
for every polynomial-time description transformer `F : Desc × α → Desc`, there is a
polynomial-time family `e : α → Desc` with quadratic encoded description length whose `runWord`
behavior equals `F (e p, p)` and which transfers every `t`-step run of `F (e p, p)` to a run of
`e p` within `C * (t + (encP p).length + x.length + 1) ^ K` steps. -/
theorem exists_kleene_fixedPoint_param {α : Type} {encP : α ↪ List Bool}
    {F : Desc × α → Desc}
    (hF : ComputableInPolyTime F (encProd eDesc encP) eDesc) :
    ∃ (e : α → Desc) (C_len C K : ℕ),
      ComputableInPolyTime e encP eDesc ∧
      (∀ p, descLen (e p) ≤ C_len * ((encP p).length + 1) ^ 2) ∧
      (∀ p x o, (∃ t, runWord (e p) x t = some o) ↔ (∃ t, runWord (F (e p, p)) x t = some o)) ∧
      (∀ p x t o, runWord (F (e p, p)) x t = some o →
        runWord (e p) x (C * (t + (encP p).length + x.length + 1) ^ K) = some o) := by
  classical
  let encIn : Desc × (α × List Bool) ↪ List Bool := encProd eDesc (encProd encP encBits)
  let step : Desc × (α × List Bool) → ℕ → Option (List Bool) := fun q s =>
    runWord (F (paramSelfDesc q.1 encP q.2.1, q.2.1)) q.2.2 s
  have hstep : ComputableInPolyTime (fun r : (Desc × (α × List Bool)) × ℕ => step r.1 r.2)
      (encProd encIn encUnary) (encSilentOption encBits) := by
    have hpair : ComputableInPolyTime
        (fun r : (Desc × (α × List Bool)) × ℕ => (r.1.1, r.1.2.1))
        (encProd encIn encUnary) (encProd eDesc encP) := by polytime
    have hself : ComputableInPolyTime (fun r : (Desc × (α × List Bool)) × ℕ =>
        paramSelfDesc r.1.1 encP r.1.2.1) (encProd encIn encUnary) eDesc :=
      (computableInPolyTime_paramSelfDesc_pair encP).comp hpair
    have hFd : ComputableInPolyTime (fun r : (Desc × (α × List Bool)) × ℕ =>
        F (paramSelfDesc r.1.1 encP r.1.2.1, r.1.2.1)) (encProd encIn encUnary) eDesc :=
      hF.comp (hself.prod (by polytime))
    exact computableInPolyTime_runWord hFd (by polytime) (by polytime)
  obtain ⟨k, State, _, tm, C_s, D_s, hrun, hhalts⟩ := exists_unboundedSearch hstep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let G : Desc := desc eS eBit tm
  let e : α → Desc := paramSelfDesc G encP
  let C_t : ℕ := 4 * descLen G + 8 + C_s * (2 * descLen G + 3) ^ D_s
  have hfwd : ∀ p x t o, runWord (F (e p, p)) x t = some o →
      runWord (e p) x (C_t * (t + (encP p).length + x.length + 1) ^ max 1 D_s) = some o := by
    intro p x t o ho
    have hex : ∃ s, (step (G, (p, x)) s).isSome := ⟨t, by simp [step, e, ho]⟩
    let t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ t := Nat.find_min' hex (by simp [step, e, ho])
    obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    have ho_eq : o₀ = o := runWord_eq_of_eq_some ho₀ ho
    subst ho_eq
    have htm := hrun (G, (p, x)) t₀ o₀ (fun s hs => by simpa using Nat.find_min hex hs) ho₀
    have hG := runWord_desc_of_computesInTimeAndSpace eS htm
    rw [← runWord_paramSelfDesc G encP p x] at hG
    refine runWord_mono ?_ hG
    have hlen : (encIn (G, (p, x))).length = 2 * descLen G + 1 + (2 * (encP p).length + 1 +
        x.length) := by simp [encIn, descLen]
    rw [hlen]
    have hstep_le : t₀ + (2 * descLen G + 1 + (2 * (encP p).length + 1 + x.length)) + 1 ≤
        t + (2 * descLen G + 1 + (2 * (encP p).length + 1 + x.length)) + 1 := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left C_s (Nat.pow_le_pow_left hstep_le D_s)) _).trans
      (kleene_param_time_bound C_s D_s (descLen G) t (encP p).length x.length)
  refine ⟨e, 2500 * (4 * descLen G + 3) ^ 2, C_t, max 1 D_s,
    computableInPolyTime_paramSelfDesc G encP, descLen_paramSelfDesc_le G encP, fun p x o => ?_,
    hfwd⟩
  refine ⟨fun ⟨t', ht'⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, hfwd p x t o ht⟩⟩
  have hGH : G.Halts ((encIn (G, (p, x))).map eBit) := by
    have h1 := exists_runWord_isSome_iff_halts.mp ⟨t', Option.isSome_iff_exists.mpr ⟨o, ht'⟩⟩
    simpa only [e, paramSelfDesc, Desc.halts_hardwire, encIn, encProd_apply, encBits_apply,
      List.append_assoc] using h1
  have htmH : tm.Halts (encIn (G, (p, x))) := (Desc.halts_desc eS eBit tm _).mp hGH
  obtain ⟨t, ht⟩ := (hhalts (G, (p, x))).mp htmH
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp ht
  have hback := hfwd p x t o' ho'
  exact ⟨t, runWord_eq_of_eq_some ht' hback ▸ ho'⟩

/-- **Polynomial-time Kleene second recursion theorem**
([Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248][Sipser2013];
[Moschovakis, pp. 189-190][Moschovakis2010]; polynomial-time step-transfer strengthening):
for every polynomial-time `F : Desc → Desc`, there is a description `e` with the same `runWord`
behavior as `F e` and explicit polynomial step-count transfer. -/
theorem exists_kleene_fixedPoint {F : Desc → Desc} (hF : ComputableInPolyTime F eDesc eDesc) :
    ∃ (e : Desc) (C K : ℕ),
      (∀ x o, (∃ t, runWord e x t = some o) ↔ (∃ t, runWord (F e) x t = some o)) ∧
      (∀ x t o, runWord (F e) x t = some o →
        runWord e x (C * (t + x.length + 1) ^ K) = some o) := by
  obtain ⟨e, _, C, K, _, _, hbeh, htime⟩ :=
    exists_kleene_fixedPoint_param (encP := encUnit) (hF.comp (ComputableInPolyTime.fst _ _))
  refine ⟨e (), C, K, hbeh (), fun x t o ho => ?_⟩
  have hlen : (encUnit ()).length = 0 := rfl
  simpa only [hlen, add_zero] using htime () x t o ho

/-- **Direct self-referential polynomial-time machine:** for every polynomial-time
`body : Desc × α → List Bool`, there is a description `e : Desc` computing `a ↦ body (e, a)` in
time `C * ((encA a).length + 1) ^ K` directly via `specialize`, without universal search. -/
theorem exists_polyTime_selfRef {α : Type} {encA : α ↪ List Bool}
    {body : Desc × α → List Bool}
    (hbody : ComputableInPolyTime body (encProd eDesc encA) encBits) :
    ∃ (e : Desc) (C K : ℕ),
      ∀ a, runWord e (encA a) (C * ((encA a).length + 1) ^ K) = some (body (e, a)) := by
  have hg : ComputableInPolyTime (fun q : Desc × α => body (specialize q.1 q.1, q.2))
      (encProd eDesc encA) encBits := by
    have hdiag : ComputableInPolyTime (fun q : Desc × α => (q.1, q.1))
        (encProd eDesc encA) (encProd eDesc eDesc) := by polytime
    exact hbody.comp ((computableInPolyTime_specialize.comp hdiag).prod (by polytime))
  obtain ⟨G, C, K, hG⟩ := exists_desc_of_polyTime hg
  let e : Desc := specialize G G
  refine ⟨e, 4 * descLen G + 6 + C * (2 * descLen G + 2) ^ K, max 1 K, fun a => ?_⟩
  have hrun := hG (G, a)
  rw [encProd_apply, ← runWord_specialize G G (encA a)] at hrun
  refine runWord_mono ?_ hrun
  set B := (encA a).length + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hprep : specializePrepareSteps G (encA a) ≤ (4 * descLen G + 6) * B ^ max 1 K := by
    have h1 : specializePrepareSteps G (encA a) ≤ (4 * descLen G + 6) * B := by
      simp only [specializePrepareSteps, B]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left _
      (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 K)))
  have hbodyT : C * ((encProd eDesc encA (G, a)).length + 1) ^ K ≤
      C * (2 * descLen G + 2) ^ K * B ^ max 1 K := by
    have hlen : (encProd eDesc encA (G, a)).length + 1 ≤ (2 * descLen G + 2) * B := by
      simp only [length_encProd, descLen, B]
      nlinarith
    calc C * ((encProd eDesc encA (G, a)).length + 1) ^ K
        ≤ C * ((2 * descLen G + 2) * B) ^ K := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen K)
      _ = C * (2 * descLen G + 2) ^ K * B ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ C * (2 * descLen G + 2) ^ K * B ^ max 1 K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 K))
  rw [Nat.add_mul]
  exact Nat.add_le_add hprep hbodyT

/-! ### Single-step constant-bit machine -/

/-- Single-step constant-bit description: on every bit input, halts in one step emitting `[b]`. -/
@[expose] def constBitDesc (b : Bool) : Desc :=
  ⟨0, 0, Redirect.bitSyms.map fun r => (⟨0, r, []⟩, ⟨.zero, [], some (eBit b), none⟩)⟩

/-- `constBitDesc b` outputs `[b]` on every bit input `w` at every clock `1 ≤ t`. -/
theorem runWord_constBitDesc (b : Bool) (w : List Bool) {t : ℕ} (ht : 1 ≤ t) :
    runWord (constBitDesc b) w t = some [b] := by
  refine runWord_mono ht ?_
  have he : ((⟨0, inputSymbol (w.map eBit) 1, []⟩, ⟨.zero, [], some (eBit b), none⟩) : Key × Act) ∈
      (constBitDesc b).table :=
    List.mem_map.mpr ⟨_, Redirect.inputSymbol_map_eBit_mem w 1, rfl⟩
  have hf := Redirect.find?_eq_some_of_mem he fun e' he' _ => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp he'
    rfl
  have hstep : step (constBitDesc b) (w.map eBit) (init (constBitDesc b)) =
      (⟨none, 1, []⟩, some (eBit b)) := by
    rw [Redirect.step_of_find? (c := init (constBitDesc b)) (q := 0) rfl hf]
    rfl
  simp only [runWord, universal, simulate, Function.iterate_one, stepOut, hstep, List.nil_append,
    Option.toList_some, Option.isNone_none, ↓reduceIte, List.map_cons, List.map_nil]
  cases b <;> rfl

/-! ### Non-vacuity witnesses -/

-- A polynomial-time quine: a description outputting its own encoding `eDesc e` on every input.
private example :
    ∃ (e : Desc) (C K : ℕ),
      ∀ x : List Bool, runWord e x (C * (x.length + 1) ^ K) = some (eDesc e) := by
  have hbody : ComputableInPolyTime (fun q : Desc × List Bool => eDesc q.1)
      (encProd eDesc encBits) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst eDesc encBits)
  obtain ⟨e, C, K, h⟩ := exists_polyTime_selfRef hbody
  exact ⟨e, C, K, fun x => by simpa only [encBits_apply] using h x⟩

-- Non-vacuity of `exists_kleene_fixedPoint` on `constBitDesc true`.
private example :
    ∃ (e : Desc) (C K : ℕ),
      ∀ x : List Bool, runWord e x (C * (1 + x.length + 1) ^ K) = some [true] := by
  obtain ⟨e, C, K, _, htime⟩ :=
    exists_kleene_fixedPoint (F := fun _ => constBitDesc true)
      (ComputableInPolyTime.const (constBitDesc true))
  exact ⟨e, C, K, fun x => htime x 1 [true] (runWord_constBitDesc true x le_rfl)⟩

end Turing.MultiTapeTM.Universal
