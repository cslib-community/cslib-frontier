/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/OmegaLanguage.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.SafetyLiveness
public import Mathlib.Topology.GDelta.Basic

/-!
# Topology, quotients, and ω-power algebra of ω-languages

Extends `Cslib.ωLanguage` with core operations, Cantor-topology characterizations, and ω-power
algebraic identities from [Staiger1997] and [Landweber1969]:

1. **Preimages, left quotients, and finite prefixes:** `ωLanguage.preimage` (pullback along a
   letter map), `ωLanguage.leftQuot` (left derivative `u⁻¹ p`), and `ωLanguage.prefixes`
   (`pref(p)`).
2. **Cantor-topology characterizations:** open sets are precisely `l * ⊤`
   (`isOpen_iff_exists_hmul_top`), topological closure coincides with the ω-limit of finite
   prefixes (`closure_eq_prefixes_omegaLim`), and `G_δ` sets are precisely ω-limits `l↗ω`
   (`isGδ_iff_exists_omegaLim`), over arbitrary alphabets (including empty and infinite types).
3. **Letter-map and ω-power algebra:** distributivity of `map` over `⊔`, `⨆`, `*`, and `^ω`, the
   unconditional rotation law `l * (m * l)^ω = (l * m)^ω` (`hmul_mul_omegaPow`), positive-power
   invariance `(l ^ n)^ω = l^ω` (`pow_omegaPow`), and ω-power sum denesting
   `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` (`add_omegaPow`).

## Main definitions

* `Cslib.ωLanguage.preimage`: pullback of an ω-language along a letter map `f : α → β`.
* `Cslib.ωLanguage.leftQuot`: left quotient `{s | u ++ω s ∈ p}` by a finite word `u`.
* `Cslib.ωLanguage.prefixes`: language of finite prefixes `{u | ∃ s, u ++ω s ∈ p}`.

## Main results

* `Cslib.ωLanguage.isOpen_iff_exists_hmul_top`: an ω-language is open iff it equals `l * ⊤`.
* `Cslib.ωLanguage.closure_eq_prefixes_omegaLim`: `p.closure = p.prefixes↗ω`.
* `Cslib.ωLanguage.isGδ_iff_exists_omegaLim`: an ω-language is `G_δ` iff it equals `l↗ω`
  [Landweber1969, Staiger1997].
* `Cslib.ωLanguage.map_omegaPow`: `(l^ω).map f = (Language.map f l)^ω`.
* `Cslib.ωLanguage.hmul_mul_omegaPow`: `l * (m * l)^ω = (l * m)^ω` [Staiger1997].
* `Cslib.ωLanguage.pow_omegaPow`: `(l ^ n)^ω = l^ω` for `0 < n`.
* `Cslib.ωLanguage.add_omegaPow`: `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997].

## References

* [L. H. Landweber, *Decision Problems for ω-Automata*][Landweber1969]
* [L. Staiger, *ω-Languages*][Staiger1997]
-/

public section

namespace Cslib.ωLanguage

open Set Filter ωSequence
open scoped Computability

variable {α β γ : Type*}

/-! ### Part 1: Preimages, left quotients, and prefixes -/

/-- Pullback of an ω-language along a letter map `f : α → β`. -/
@[expose] def preimage (f : α → β) (p : ωLanguage β) : ωLanguage α :=
  ⟨ωSequence.map f ⁻¹' p.toSet⟩

@[simp]
theorem mem_preimage (f : α → β) (p : ωLanguage β) (s : ωSequence α) :
    s ∈ p.preimage f ↔ s.map f ∈ p :=
  Iff.rfl

@[simp]
theorem preimage_bot (f : α → β) : (⊥ : ωLanguage β).preimage f = ⊥ := rfl

@[simp]
theorem preimage_top (f : α → β) : (⊤ : ωLanguage β).preimage f = ⊤ := rfl

@[simp]
theorem preimage_sup (f : α → β) (p q : ωLanguage β) :
    (p ⊔ q).preimage f = p.preimage f ⊔ q.preimage f := rfl

@[simp]
theorem preimage_inf (f : α → β) (p q : ωLanguage β) :
    (p ⊓ q).preimage f = p.preimage f ⊓ q.preimage f := rfl

@[simp]
theorem preimage_compl (f : α → β) (p : ωLanguage β) :
    pᶜ.preimage f = (p.preimage f)ᶜ := rfl

@[simp]
theorem preimage_id (p : ωLanguage α) : p.preimage id = p := by
  apply mem_ext
  intro s
  simp only [mem_preimage, ωSequence.map_id]

theorem preimage_comp (g : β → γ) (f : α → β) (p : ωLanguage γ) :
    p.preimage (g ∘ f) = (p.preimage g).preimage f := rfl

/-- The preimage of an ω-limit along a letter map is the ω-limit of the word-map preimage. -/
theorem preimage_omegaLim (f : α → β) (l : Language β) :
    (l↗ω).preimage f = (Language.preimage (List.map f) l)↗ω := by
  apply mem_ext
  intro s
  simp only [mem_preimage, mem_omegaLim, Language.mem_preimage, extract_eq_take, ← map_take]

/-- Left quotient (state / derivative) `u⁻¹ p = {s | u ++ω s ∈ p}` of an ω-language `p` by a
finite word `u` [Staiger1997]. -/
@[expose] def leftQuot (u : List α) (p : ωLanguage α) : ωLanguage α :=
  ⟨{s | u ++ω s ∈ p}⟩

@[simp]
theorem mem_leftQuot (u : List α) (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.leftQuot u ↔ u ++ω s ∈ p :=
  Iff.rfl

@[simp]
theorem leftQuot_nil (p : ωLanguage α) : p.leftQuot [] = p := rfl

theorem leftQuot_append (u v : List α) (p : ωLanguage α) :
    p.leftQuot (u ++ v) = (p.leftQuot u).leftQuot v := by
  apply mem_ext
  intro s
  simp only [mem_leftQuot, append_append_ωSequence]

@[simp]
theorem leftQuot_bot (u : List α) : (⊥ : ωLanguage α).leftQuot u = ⊥ := rfl

@[simp]
theorem leftQuot_top (u : List α) : (⊤ : ωLanguage α).leftQuot u = ⊤ := rfl

@[simp]
theorem leftQuot_sup (u : List α) (p q : ωLanguage α) :
    (p ⊔ q).leftQuot u = p.leftQuot u ⊔ q.leftQuot u := rfl

@[simp]
theorem leftQuot_inf (u : List α) (p q : ωLanguage α) :
    (p ⊓ q).leftQuot u = p.leftQuot u ⊓ q.leftQuot u := rfl

@[simp]
theorem leftQuot_compl (u : List α) (p : ωLanguage α) :
    pᶜ.leftQuot u = (p.leftQuot u)ᶜ := rfl

/-- The finite-word prefix language `pref(p) = {u | ∃ s, u ++ω s ∈ p}` of an ω-language `p`
[Staiger1997]. -/
@[expose] def prefixes (p : ωLanguage α) : Language α :=
  {u | ∃ s, u ++ω s ∈ p}

@[simp]
theorem mem_prefixes (p : ωLanguage α) (u : List α) :
    u ∈ p.prefixes ↔ ∃ s, u ++ω s ∈ p :=
  Iff.rfl

/-- `p.prefixes` is closed under taking prefixes. -/
theorem prefixes_of_prefix {p : ωLanguage α} {u v : List α} (huv : u <+: v) (hv : v ∈ p.prefixes) :
    u ∈ p.prefixes := by
  obtain ⟨w, rfl⟩ := huv
  obtain ⟨s, hs⟩ := hv
  exact ⟨w ++ω s, by rwa [← append_append_ωSequence]⟩

/-! ### Part 2: Cantor topology and ω-limit characterizations -/

/-- Every ω-language of the form `l * ⊤` is open in the Cantor topology [Staiger1997]. -/
theorem isOpen_hmul_top (l : Language α) : IsOpen (l * (⊤ : ωLanguage α)).toSet := by
  rw [ωSequence.isOpen_iff]
  rintro s ⟨x, hx, t, -, rfl⟩
  refine ⟨x.length, fun y => ?_⟩
  change (x ++ω t).take x.length ++ω y ∈ l * (⊤ : ωLanguage α)
  rw [take_append_of_le_length x.length x t le_rfl, List.take_length]
  exact append_mem_hmul hx (mem_top y)

/-- Every open ω-language equals `(pᶜ.prefixes)ᶜ * ⊤`. -/
theorem isOpen_eq_compl_prefixes_compl_hmul_top {p : ωLanguage α} (hp : IsOpen p.toSet) :
    p = (pᶜ.prefixes)ᶜ * (⊤ : ωLanguage α) := by
  apply mem_ext
  intro s
  rw [mem_hmul]
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff p.toSet).mp hp s hs
    refine ⟨s.take n, ?_, s.drop n, mem_top _, append_take_drop n s⟩
    rintro ⟨y, hy⟩
    exact hy (hn y)
  · rintro ⟨x, hx, t, -, rfl⟩
    by_contra hnot
    exact hx ⟨t, hnot⟩

/-- An ω-language is open in the Cantor topology iff it has the form `l * ⊤` [Staiger1997]. -/
theorem isOpen_iff_exists_hmul_top (p : ωLanguage α) :
    IsOpen p.toSet ↔ ∃ l : Language α, p = l * (⊤ : ωLanguage α) :=
  ⟨fun hp => ⟨(pᶜ.prefixes)ᶜ, isOpen_eq_compl_prefixes_compl_hmul_top hp⟩,
    fun ⟨l, hl⟩ => hl ▸ isOpen_hmul_top l⟩

/-- Membership in the topological closure `p.closure` is equivalent to having every finite prefix
extend to an element of `p` [Staiger1997]. -/
theorem mem_closure_iff_forall_take_mem_prefixes (p : ωLanguage α) (s : ωSequence α) :
    s ∈ p.closure ↔ ∀ n : ℕ, s.take n ∈ p.prefixes := by
  change s ∈ _root_.closure p.toSet ↔ ∀ n : ℕ, ∃ t, s.take n ++ω t ∈ p
  rw [mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨t, ht_cyl, ht_p⟩ := h (s.cylinder n) (isOpen_cylinder s n) (by
      rw [cylinder_def]
      intro _ _; rfl)
    rw [cylinder_eq_prepend_range] at ht_cyl
    obtain ⟨y, rfl⟩ := ht_cyl
    exact ⟨y, ht_p⟩
  · intro h U hU hsU
    obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff U).mp hU s hsU
    obtain ⟨y, hy⟩ := h n
    exact ⟨s.take n ++ω y, hn y, hy⟩

/-- The topological closure of any ω-language equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem closure_eq_prefixes_omegaLim (p : ωLanguage α) : p.closure = p.prefixes↗ω := by
  apply mem_ext
  intro s
  rw [mem_closure_iff_forall_take_mem_prefixes, mem_omegaLim, frequently_atTop]
  constructor
  · intro h n
    exact ⟨n, le_rfl, by simpa only [extract_eq_take] using h n⟩
  · intro h n
    obtain ⟨m, hnm, hm⟩ := h n
    rw [extract_eq_take] at hm
    exact prefixes_of_prefix (take_prefix_take_left n m s hnm) hm

/-- An ω-language is closed (a safety property) iff it equals the ω-limit of its finite prefixes
[Staiger1997]. -/
theorem isClosed_iff_eq_prefixes_omegaLim (p : ωLanguage α) :
    IsClosed p.toSet ↔ p = p.prefixes↗ω := by
  rw [← closure_eq_prefixes_omegaLim, ← closure_eq_iff_isClosed]
  constructor
  · intro h; exact ωLanguage.ext h.symm
  · intro h; exact (congrArg ωLanguage.toSet h).symm

/-- Monotonicity of `omegaLim`. -/
theorem omegaLim_mono {l₁ l₂ : Language α} (h : l₁ ≤ l₂) : l₁↗ω ≤ l₂↗ω :=
  fun _ hs => hs.mono fun _ hm => h hm

/-- The ω-limit distributes over finite unions. -/
theorem omegaLim_add (l m : Language α) : (l + m)↗ω = l↗ω ⊔ m↗ω := by
  apply mem_ext
  intro s
  simp only [mem_omegaLim, mem_sup, Language.mem_add, frequently_or_distrib]

/-- Every ω-limit `l↗ω` is a `G_δ` set in the Cantor topology [Landweber1969, Staiger1997]. -/
theorem isGδ_omegaLim (l : Language α) : IsGδ (l↗ω).toSet := by
  have heq : (l↗ω).toSet = ⋂ n : ℕ, {s : ωSequence α | ∃ m ≥ n, s.extract 0 m ∈ l} := by
    ext s
    simp only [omegaLim_def, mem_ofPred_eq, frequently_atTop, mem_iInter]
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun n => ?_
  rw [ωSequence.isOpen_iff]
  rintro s ⟨m, hmn, hm⟩
  refine ⟨m, fun y => ⟨m, hmn, ?_⟩⟩
  rw [extract_eq_take] at hm ⊢
  have htake : (s.take m ++ω y).take m = s.take m := by
    rw [take_append_of_le_length m (s.take m) y (by simp only [length_take, le_refl]),
      take_take, min_self]
  rwa [htake]

/-- **Landweber's topological characterization of `G_δ` ω-languages:** an ω-language is a `G_δ`
set in the Cantor topology iff it is the ω-limit `l↗ω` of some finite-word language `l`
[Landweber1969, Staiger1997]. -/
theorem isGδ_iff_exists_omegaLim (p : ωLanguage α) :
    IsGδ p.toSet ↔ ∃ l : Language α, p = l↗ω := by
  constructor
  · intro hp
    obtain ⟨U, hUopen, hpU⟩ := isGδ_iff_eq_iInter_nat.mp hp
    let V : ℕ → Set (ωSequence α) := fun n => ⋂ k ∈ Finset.range (n + 1), U k
    have hVopen : ∀ n, IsOpen (V n) := fun n =>
      isOpen_biInter_finset fun k _ => hUopen k
    have hVanti : ∀ {a b}, a ≤ b → V b ⊆ V a := fun hab s hs => by
      simp only [V, mem_iInter, Finset.mem_range] at hs ⊢
      exact fun k hk => hs k (by omega)
    have hVinter : p.toSet = ⋂ n, V n := by
      rw [hpU]
      ext s
      simp only [V, mem_iInter, Finset.mem_range]
      exact ⟨fun h _ k _ => h k, fun h k => h k k (Nat.lt_succ_self k)⟩
    let l : Language α := {w | ∃ n ≤ w.length, (∀ y, w ++ω y ∈ V n) ∧
      ∀ k, n ≤ k → k < w.length → ¬ ∀ y, w.take k ++ω y ∈ V n}
    refine ⟨l, mem_ext fun s => ?_⟩
    rw [mem_def, hVinter, mem_iInter, mem_omegaLim, frequently_atTop]
    constructor
    · intro hs N
      obtain ⟨r, hr⟩ := (ωSequence.isOpen_iff (V N)).mp (hVopen N) s (hs N)
      have hex : ∃ d : ℕ, ∀ y, s.take (N + d) ++ω y ∈ V N := ⟨r, fun y => by
        have hsplit : s.take (N + r) ++ω y = s.take r ++ω ((s.drop r).take N ++ω y) := by
          rw [← append_append_ωSequence, ← take_add, Nat.add_comm]
        rw [hsplit]
        exact hr _⟩
      classical
      let d := Nat.find hex
      refine ⟨N + d, Nat.le_add_right N d, N, by simp only [length_extract, Nat.sub_zero,
        Nat.le_add_right], ?_, ?_⟩
      · simpa only [extract_eq_take] using Nat.find_spec hex
      · intro k hNk hklt htake
        simp only [length_extract, Nat.sub_zero] at hklt
        rw [extract_eq_take, take_take, Nat.min_eq_right (le_of_lt hklt)] at htake
        have hkd : k - N < d := by omega
        have hfind : ∀ y, s.take (N + (k - N)) ++ω y ∈ V N := by
          simpa only [show N + (k - N) = k by omega] using htake
        exact Nat.find_min hex hkd hfind
    · intro hinf N
      let witnessSet (n : Fin N) : Set ℕ :=
        {m | n.val ≤ m ∧ (∀ y, s.take m ++ω y ∈ V n.val) ∧
          ∀ k, n.val ≤ k → k < m → ¬ ∀ y, s.take k ++ω y ∈ V n.val}
      have hsub : ∀ n : Fin N, (witnessSet n).Subsingleton := by
        intro n m₁ hm₁ m₂ hm₂
        rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
        · exact (hm₂.2.2 m₁ hm₁.1 hlt hm₁.2.1).elim
        · exact heq
        · exact (hm₁.2.2 m₂ hm₂.1 hgt hm₂.2.1).elim
      have hfin : (⋃ n : Fin N, witnessSet n).Finite :=
        finite_iUnion fun n => (hsub n).finite
      obtain ⟨B, hB⟩ := hfin.bddAbove
      obtain ⟨m, hmB, n, hnm, hVm, hmin⟩ := hinf (B + 1)
      simp only [extract_eq_take, length_take] at hnm hVm hmin
      have hNn : N ≤ n := by
        by_contra hlt
        have hnN : n < N := not_le.mp hlt
        have hmem : m ∈ ⋃ i : Fin N, witnessSet i := by
          refine mem_iUnion.mpr ⟨⟨n, hnN⟩, hnm, hVm, fun k hnk hkm hVk => ?_⟩
          have htk : (s.take m).take k = s.take k := by
            rw [take_take, Nat.min_eq_right (le_of_lt hkm)]
          exact hmin k hnk hkm (htk.symm ▸ hVk)
        have hle : m ≤ B := hB hmem
        omega
      have hsm : s ∈ V n := by
        simpa only [append_take_drop] using hVm (s.drop m)
      exact hVanti hNn hsm
  · rintro ⟨l, rfl⟩
    exact isGδ_omegaLim l

/-! ### Part 3: Letter-map and ω-power algebra -/

@[simp]
theorem map_bot (f : α → β) : (⊥ : ωLanguage α).map f = ⊥ := by
  ext : 1
  exact image_empty _

theorem map_sup (f : α → β) (p q : ωLanguage α) : (p ⊔ q).map f = p.map f ⊔ q.map f := by
  ext : 1
  exact image_union _ _ _

theorem map_iSup {ι : Sort*} (f : α → β) (p : ι → ωLanguage α) :
    (⨆ i, p i).map f = ⨆ i, (p i).map f := by
  ext : 1
  simp only [map_def, iSup_def]
  exact image_iUnion

/-- Letter maps distribute over finite-word concatenation `l * p`. -/
theorem map_hmul (f : α → β) (l : Language α) (p : ωLanguage α) :
    (l * p).map f = l.map f * p.map f := by
  apply mem_ext
  intro s
  change (∃ t ∈ l * p, t.map f = s) ↔ s ∈ l.map f * p.map f
  rw [mem_hmul]
  constructor
  · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩
    exact ⟨x.map f, ⟨x, hx, rfl⟩, t.map f, ⟨t, ht, rfl⟩, (map_append_ωSequence f x t).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨x ++ω t, ⟨x, hx, t, ht, rfl⟩, map_append_ωSequence f x t⟩

/-- Letter maps distribute over ω-powers [Staiger1997]. -/
theorem map_omegaPow [Inhabited α] [Inhabited β] (f : α → β) (l : Language α) :
    (l^ω).map f = (l.map f)^ω := by
  apply mem_ext
  intro s
  change (∃ t ∈ l^ω, t.map f = s) ↔ s ∈ (l.map f)^ω
  simp only [omegaPow_seq_prop, mem_def, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨g, hg, hg0, ht⟩, rfl⟩
    refine ⟨g, hg, hg0, fun m => ⟨t.extract (g m) (g (m + 1)), ht m, ?_⟩⟩
    rw [extract_eq_drop_take, extract_eq_drop_take, drop_map, map_take]
  · rintro ⟨g, hg, hg0, hs⟩
    have hex : ∀ m, ∃ u ∈ l, u.map f = s.extract (g m) (g (m + 1)) := hs
    choose u hu hmap using hex
    let us : ωSequence (List α) := ⟨u⟩
    have hlen : ∀ m, (us m).length = g (m + 1) - g m := fun m => by
      have h := congrArg List.length (hmap m)
      simpa only [us, get_fun, List.length_map, length_extract] using h
    have hpos : ∀ m, 0 < (us m).length := fun m => by
      rw [hlen m]
      have hlt : g m < g (m + 1) := hg (Nat.lt_add_one m)
      omega
    have hcum : us.cumLen = g := by
      ext m
      induction m with
      | zero => exact hg0.symm
      | succ m ih =>
        rw [cumLen_succ, ih, hlen m]
        have hlt : g m < g (m + 1) := hg (Nat.lt_add_one m)
        omega
    refine ⟨us.flatten, ⟨g, hg, hg0, fun m => ?_⟩, ?_⟩
    · rw [← hcum, extract_flatten hpos m]
      exact hu m
    · apply take_theorem
      intro n
      have hle : n ≤ g (n + 1) := le_trans (Nat.le_succ n) (hg.id_le (n + 1))
      have hpre : ∀ k, (us.flatten.map f).take (g k) = s.take (g k) := by
        intro k
        induction k with
        | zero => simp only [hg0, take_zero]
        | succ k ih =>
          have hgk : g k ≤ g (k + 1) := le_of_lt (hg (Nat.lt_add_one k))
          have h1 : (us.flatten.map f).take (g (k + 1)) =
              (us.flatten.map f).take (g k) ++ (us.flatten.map f).extract (g k) (g (k + 1)) := by
            rw [← extract_eq_take, ← extract_eq_take, append_extract_extract (Nat.zero_le _) hgk]
          have h2 : s.take (g (k + 1)) = s.take (g k) ++ s.extract (g k) (g (k + 1)) := by
            rw [← extract_eq_take, ← extract_eq_take, append_extract_extract (Nat.zero_le _) hgk]
          rw [h1, h2, ih]
          congr 1
          rw [extract_eq_drop_take, drop_map, ← map_take, ← extract_eq_drop_take, ← hcum,
            extract_flatten hpos k, hcum]
          exact hmap k
      have h := congrArg (List.take n) (hpre (n + 1))
      simpa only [take_take, Nat.min_eq_right hle] using h

private theorem mem_omegaPow_of_mono [Inhabited α] {l : Language α} {s : ωSequence α}
    (g : ℕ → ℕ) (hmono : Monotone g) (hg0 : g 0 = 0) (hunb : ∀ M, ∃ k, M < g k)
    (hstep : ∀ k, g k < g (k + 1) → s.extract (g k) (g (k + 1)) ∈ l) : s ∈ l^ω := by
  classical
  let nxt : ℕ → ℕ := fun n => Nat.find (hunb (g n))
  have hnxt_gt : ∀ n, g n < g (nxt n) := fun n => Nat.find_spec (hunb (g n))
  have hnxt_mem : ∀ n, s.extract (g n) (g (nxt n)) ∈ l := fun n => by
    have hpos : 0 < nxt n := by
      by_contra h0
      have heq : nxt n = 0 := by omega
      have hgt := hnxt_gt n
      rw [heq, hg0] at hgt
      omega
    obtain ⟨j, hj⟩ : ∃ j, nxt n = j + 1 := ⟨nxt n - 1, by omega⟩
    have hle : g j ≤ g n := not_lt.mp (Nat.find_min (hunb (g n)) (by change j < nxt n; omega))
    have hnj : n ≤ j := by
      by_contra hlt
      have h1 := hmono (show j + 1 ≤ n by omega)
      have h2 := hnxt_gt n
      rw [hj] at h2
      omega
    have hgj : g j = g n := le_antisymm hle (hmono hnj)
    rw [← hgj, hj]
    exact hstep j (by rw [hgj, ← hj]; exact hnxt_gt n)
  let f : ℕ → ℕ := fun m => g (nxt^[m] 0)
  rw [omegaPow_seq_prop]
  refine ⟨f, strictMono_nat_of_lt_succ fun m => ?_, by simp only [f, Function.iterate_zero, id_eq,
    hg0], fun m => ?_⟩
  · simpa only [f, Function.iterate_succ_apply'] using hnxt_gt (nxt^[m] 0)
  · simpa only [f, Function.iterate_succ_apply'] using hnxt_mem (nxt^[m] 0)

private theorem extract_cross_mul {l₁ l₂ : Language α} {t : ωSequence α} {f : ℕ → ℕ}
    (hf : StrictMono f) {a b : ℕ → List α} (ha : ∀ k, a k ∈ l₁) (hb : ∀ k, b k ∈ l₂)
    (hab : ∀ k, a k ++ b k = t.extract (f k) (f (k + 1))) (k : ℕ) :
    t.extract (f k + (a k).length) (f (k + 1) + (a (k + 1)).length) ∈ l₂ * l₁ := by
  have hlen : ∀ j, (a j).length + (b j).length = f (j + 1) - f j := fun j => by
    have h := congrArg List.length (hab j)
    simpa only [List.length_append, length_extract] using h
  have hfk : f k < f (k + 1) := hf (Nat.lt_add_one k)
  have hfk1 : f (k + 1) < f (k + 2) := hf (Nat.lt_add_one (k + 1))
  have hlk := hlen k
  have hlk1 : (a (k + 1)).length + (b (k + 1)).length = f (k + 2) - f (k + 1) := hlen (k + 1)
  rw [← append_extract_extract (m := f (k + 1)) (by omega) (Nat.le_add_right _ _)]
  have hbk : t.extract (f k + (a k).length) (f (k + 1)) = b k := by
    have h1 : (t.extract (f k) (f (k + 1))).drop (a k).length = b k := by
      rw [← hab k, List.drop_left]
    rwa [drop_extract (by omega)] at h1
  have hak1 : t.extract (f (k + 1)) (f (k + 1) + (a (k + 1)).length) = a (k + 1) := by
    have h1 : (t.extract (f (k + 1)) (f (k + 2))).take (a (k + 1)).length = a (k + 1) := by
      rw [← hab (k + 1), List.take_left]
    rwa [take_extract (by omega)] at h1
  rw [hbk, hak1]
  exact Language.append_mem_mul (hb k) (ha (k + 1))

/-- Unconditional ω-power rotation law `l * (m * l)^ω = (l * m)^ω` [Staiger1997]. -/
theorem hmul_mul_omegaPow [Inhabited α] (l m : Language α) :
    l * (m * l)^ω = (l * m)^ω := by
  apply le_antisymm
  · rintro s ⟨u, hu, t, ht, rfl⟩
    rw [omegaPow_seq_prop] at ht
    obtain ⟨f, hf, hf0, hmem⟩ := ht
    have hsplit : ∀ k, ∃ v ∈ m, ∃ w ∈ l, v ++ w = t.extract (f k) (f (k + 1)) := fun k =>
      Language.mem_mul.mp (hmem k)
    choose v hv w hw hvw using hsplit
    have hlen : ∀ k, (v k).length + (w k).length = f (k + 1) - f k := fun k => by
      have h := congrArg List.length (hvw k)
      simpa only [List.length_append, length_extract] using h
    let g : ℕ → ℕ := fun
      | 0 => 0
      | k + 1 => u.length + f k + (v k).length
    have hmono : Monotone g := monotone_nat_of_le_succ fun k => by
      cases k with
      | zero => simp only [g, Nat.zero_le]
      | succ k =>
        have hfk : f k < f (k + 1) := hf (Nat.lt_add_one k)
        have hlk := hlen k
        dsimp only [g]
        omega
    have hunb : ∀ M, ∃ k, M < g k := fun M => ⟨M + 2, by
      have hle : M + 1 ≤ f (M + 1) := hf.id_le (M + 1)
      dsimp only [g]
      omega⟩
    refine mem_omegaPow_of_mono g hmono rfl hunb fun k _ => ?_
    cases k with
    | zero =>
      dsimp only [g]
      rw [hf0, Nat.add_zero, extract_append_zero_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      have htv : t.extract 0 (v 0).length = v 0 := by
        have h1 : (t.extract (f 0) (f 1)).take (v 0).length = v 0 := by
          rw [← hvw 0, List.take_left]
        have hl0 : (v 0).length + (w 0).length = f 1 - f 0 := hlen 0
        have hf01 : f 0 < f 1 := hf Nat.zero_lt_one
        rwa [take_extract (by omega), hf0, Nat.zero_add] at h1
      rw [htv]
      exact Language.append_mem_mul hu (hv 0)
    | succ k =>
      dsimp only [g]
      have hge : u.length ≤ u.length + f k + (v k).length := by omega
      rw [extract_append_right_right hge]
      have hsub1 : u.length + f k + (v k).length - u.length = f k + (v k).length := by omega
      have hsub2 : u.length + f (k + 1) + (v (k + 1)).length - u.length =
          f (k + 1) + (v (k + 1)).length := by omega
      rw [hsub1, hsub2]
      exact extract_cross_mul hf hv hw hvw k
  · intro s hs
    rw [omegaPow_seq_prop] at hs
    obtain ⟨f, hf, hf0, hmem⟩ := hs
    have hsplit : ∀ k, ∃ u ∈ l, ∃ v ∈ m, u ++ v = s.extract (f k) (f (k + 1)) := fun k =>
      Language.mem_mul.mp (hmem k)
    choose u hu v hv huv using hsplit
    have hlen : ∀ k, (u k).length + (v k).length = f (k + 1) - f k := fun k => by
      have h := congrArg List.length (huv k)
      simpa only [List.length_append, length_extract] using h
    have hu0 : s.take (u 0).length = u 0 := by
      have h1 : (s.extract (f 0) (f 1)).take (u 0).length = u 0 := by
        rw [← huv 0, List.take_left]
      have hl0 : (u 0).length + (v 0).length = f 1 - f 0 := hlen 0
      have hf01 : f 0 < f 1 := hf Nat.zero_lt_one
      rwa [take_extract (by omega), hf0, Nat.zero_add, extract_eq_take] at h1
    refine ⟨u 0, hu 0, s.drop (u 0).length, ?_, ?_⟩
    · have hge0 : ∀ k, (u 0).length ≤ f k + (u k).length := fun k => by
        cases k with
        | zero => simp only [hf0, Nat.zero_add, le_refl]
        | succ k =>
          have hl0 : (u 0).length + (v 0).length = f 1 - f 0 := hlen 0
          have hf01 : f 0 < f 1 := hf Nat.zero_lt_one
          have h2 : f 1 ≤ f (k + 1) := hf.monotone (Nat.succ_le_succ (Nat.zero_le k))
          omega
      let g : ℕ → ℕ := fun k => f k + (u k).length - (u 0).length
      have hmono : Monotone g := monotone_nat_of_le_succ fun k => by
        have hfk : f k < f (k + 1) := hf (Nat.lt_add_one k)
        have hlk := hlen k
        dsimp only [g]
        omega
      have hunb : ∀ M, ∃ k, M < g k := fun M => ⟨M + (u 0).length + 1, by
        have hle : M + (u 0).length + 1 ≤ f (M + (u 0).length + 1) := hf.id_le _
        dsimp only [g]
        omega⟩
      refine mem_omegaPow_of_mono g hmono (by simp only [g, hf0, Nat.zero_add, Nat.sub_self])
        hunb fun k _ => ?_
      rw [extract_drop]
      have ha : (u 0).length + g k = f k + (u k).length := Nat.add_sub_of_le (hge0 k)
      have hb : (u 0).length + g (k + 1) = f (k + 1) + (u (k + 1)).length :=
        Nat.add_sub_of_le (hge0 (k + 1))
      rw [ha, hb]
      exact extract_cross_mul hf hu hv huv k
    · change u 0 ++ω s.drop (u 0).length = s
      nth_rw 1 [← hu0]
      exact append_take_drop (u 0).length s

private theorem extract_mem_pow_of_mono {l : Language α} {s : ωSequence α} {f : ℕ → ℕ}
    (hf : StrictMono f) (hmem : ∀ k, s.extract (f k) (f (k + 1)) ∈ l) (a : ℕ) :
    ∀ d, s.extract (f a) (f (a + d)) ∈ l ^ d
  | 0 => by simp only [Nat.add_zero, extract_eq_nil, pow_zero, Language.mem_one]
  | d + 1 => by
    rw [pow_succ, ← Nat.add_assoc,
      ← append_extract_extract (hf.monotone (Nat.le_add_right a d))
        (le_of_lt (hf (Nat.lt_add_one (a + d))))]
    exact Language.append_mem_mul (extract_mem_pow_of_mono hf hmem a d) (hmem (a + d))

/-- Positive-power invariance of ω-powers: `(l ^ n)^ω = l^ω` for `0 < n` [Staiger1997]. -/
theorem pow_omegaPow [Inhabited α] (l : Language α) {n : ℕ} (hn : 0 < n) :
    (l ^ n)^ω = l^ω := by
  apply le_antisymm
  · have hle : l ^ n ≤ l∗ := by
      rw [Language.kstar_eq_iSup_pow]
      exact le_iSup (fun i => l ^ i) n
    calc (l ^ n)^ω ≤ (l∗)^ω := le_omegaPow_congr hle
      _ = l^ω := kstar_omegaPow_eq_omegaPow l
  · intro s hs
    rw [omegaPow_seq_prop] at hs ⊢
    obtain ⟨f, hf, hf0, hmem⟩ := hs
    refine ⟨fun m => f (m * n), fun a b hab => hf (Nat.mul_lt_mul_of_pos_right hab hn),
      by simp only [Nat.zero_mul, hf0], fun m => ?_⟩
    simpa only [Nat.add_mul, Nat.one_mul] using extract_mem_pow_of_mono hf hmem (m * n) n

private theorem extract_mem_kstar_of_range {l : Language α} {s : ωSequence α} {f : ℕ → ℕ}
    (hf : StrictMono f) {a b : ℕ} (hab : a ≤ b)
    (hmem : ∀ k, a ≤ k → k < b → s.extract (f k) (f (k + 1)) ∈ l) :
    s.extract (f a) (f b) ∈ l∗ := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp only [extract_eq_nil, Language.nil_mem_kstar]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [← append_extract_extract (hf.monotone h) (le_of_lt (hf (Nat.lt_add_one b)))]
      have hmul : s.extract (f a) (f b) ++ s.extract (f b) (f (b + 1)) ∈ l∗ * l :=
        Language.append_mem_mul (ih h fun k hk1 hk2 => hmem k hk1 (by omega))
          (hmem b h (Nat.lt_add_one b))
      rw [← Language.one_add_kstar_mul_self_eq_kstar l]
      exact Or.inr hmul
    · obtain rfl : a = b + 1 := by omega
      simp only [extract_eq_nil, Language.nil_mem_kstar]

/-- ω-power sum denesting `(l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω` [Staiger1997]. -/
theorem add_omegaPow [Inhabited α] (l m : Language α) :
    (l + m)^ω = (l∗ * m)^ω ⊔ (l + m)∗ * l^ω := by
  apply le_antisymm
  · intro s hs
    rw [omegaPow_seq_prop] at hs
    obtain ⟨f, hf, hf0, hmem⟩ := hs
    by_cases hinf : ∃ᶠ k in atTop, s.extract (f k) (f (k + 1)) ∈ m
    · left
      rw [omegaPow_seq_prop]
      classical
      have hex0 : ∃ k, s.extract (f k) (f (k + 1)) ∈ m := by
        obtain ⟨k, -, hk⟩ := frequently_atTop.mp hinf 0
        exact ⟨k, hk⟩
      have hexNext : ∀ a, ∃ k, a < k ∧ s.extract (f k) (f (k + 1)) ∈ m := fun a => by
        obtain ⟨k, hk, hkm⟩ := frequently_atTop.mp hinf (a + 1)
        exact ⟨k, by omega, hkm⟩
      let step (a : ℕ) : ℕ := Nat.find (hexNext a)
      have hstep_gt : ∀ a, a < step a := fun a => (Nat.find_spec (hexNext a)).1
      have hstep_m : ∀ a, s.extract (f (step a)) (f (step a + 1)) ∈ m := fun a =>
        (Nat.find_spec (hexNext a)).2
      have hstep_min : ∀ a k, a < k → k < step a → s.extract (f k) (f (k + 1)) ∉ m :=
        fun a k h1 h2 hkm => Nat.find_min (hexNext a) h2 ⟨h1, hkm⟩
      let idx : ℕ → ℕ := Nat.rec (Nat.find hex0) fun _ prev => step prev
      have hidx_m : ∀ r, s.extract (f (idx r)) (f (idx r + 1)) ∈ m := fun r =>
        match r with
        | 0 => Nat.find_spec hex0
        | r + 1 => hstep_m (idx r)
      have hidx_lt : ∀ r, idx r < idx (r + 1) := fun r => hstep_gt (idx r)
      have hidx_min : ∀ r k, idx r < k → k < idx (r + 1) →
          s.extract (f k) (f (k + 1)) ∉ m := fun r k h1 h2 => hstep_min (idx r) k h1 h2
      let g : ℕ → ℕ := fun
        | 0 => 0
        | r + 1 => f (idx r + 1)
      have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun r => by
        cases r with
        | zero =>
          dsimp only [g]
          rw [← hf0]
          exact hf (Nat.zero_lt_succ _)
        | succ r =>
          dsimp only [g]
          exact hf (Nat.succ_lt_succ (hidx_lt r))
      refine ⟨g, hg_mono, rfl, fun r => ?_⟩
      cases r with
      | zero =>
        dsimp only [g]
        nth_rw 1 [← hf0]
        rw [← append_extract_extract (hf.monotone (Nat.zero_le _))
          (le_of_lt (hf (Nat.lt_add_one _)))]
        refine Language.append_mem_mul ?_ (hidx_m 0)
        refine extract_mem_kstar_of_range hf (Nat.zero_le _) fun k _ hk => ?_
        have hnot : s.extract (f k) (f (k + 1)) ∉ m := Nat.find_min hex0 hk
        exact (hmem k).resolve_right hnot
      | succ r =>
        dsimp only [g]
        have hle : idx r + 1 ≤ idx (r + 1) := hidx_lt r
        rw [← append_extract_extract (hf.monotone hle) (le_of_lt (hf (Nat.lt_add_one _)))]
        refine Language.append_mem_mul ?_ (hidx_m (r + 1))
        refine extract_mem_kstar_of_range hf hle fun k hk1 hk2 => ?_
        exact (hmem k).resolve_right (hidx_min r k (by omega) hk2)
    · right
      rw [Filter.not_frequently, eventually_atTop] at hinf
      obtain ⟨N, hN⟩ := hinf
      refine ⟨s.take (f N), ?_, s.drop (f N), ?_, append_take_drop (f N) s⟩
      · rw [← extract_eq_take, ← hf0]
        exact extract_mem_kstar_of_range hf (Nat.zero_le N) fun k _ _ => hmem k
      · rw [omegaPow_seq_prop]
        refine ⟨fun k => f (N + k) - f N, fun a b hab => ?_, Nat.sub_self _, fun k => ?_⟩
        · have h1 : f N ≤ f (N + a) := hf.monotone (Nat.le_add_right N a)
          have h2 : f (N + a) < f (N + b) := hf (Nat.add_lt_add_left hab N)
          dsimp only
          omega
        · rw [extract_drop, Nat.add_sub_of_le (hf.monotone (Nat.le_add_right N k)),
            Nat.add_sub_of_le (hf.monotone (Nat.le_add_right N (k + 1))), ← Nat.add_assoc]
          exact (hmem (N + k)).resolve_right (hN (N + k) (Nat.le_add_right N k))
  · refine sup_le ?_ ?_
    · have hle : l∗ * m ≤ (l + m)∗ := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        rw [← Language.one_add_kstar_mul_self_eq_kstar (l + m)]
        refine Or.inr (Language.append_mem_mul ?_ (Or.inr hb))
        obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp ha
        exact Language.mem_kstar.mpr ⟨L, rfl, fun y hy => Or.inl (hL y hy)⟩
      calc (l∗ * m)^ω ≤ ((l + m)∗)^ω := le_omegaPow_congr hle
        _ = (l + m)^ω := kstar_omegaPow_eq_omegaPow (l + m)
    · calc (l + m)∗ * l^ω ≤ (l + m)∗ * (l + m)^ω :=
            le_hmul_congr le_rfl (le_omegaPow_congr le_sup_left)
        _ = (l + m)^ω := kstar_hmul_omegaPow_eq_omegaPow (l + m)

/-! ### Boundary and non-vacuity witnesses -/

private example : IsOpen (⊥ : ωLanguage Empty).toSet :=
  (isOpen_iff_exists_hmul_top ⊥).mpr ⟨0, by simp only [zero_hmul]⟩

private example :
    (({[], [true]} : Language Bool) * (({[false]} : Language Bool) * {[], [true]})^ω) =
    (({[], [true]} : Language Bool) * ({[false]} : Language Bool))^ω :=
  hmul_mul_omegaPow _ _

private example : (({[true]} : Language Bool) ^ 2)^ω = ({[true]} : Language Bool)^ω :=
  pow_omegaPow _ (by decide)

end Cslib.ωLanguage
