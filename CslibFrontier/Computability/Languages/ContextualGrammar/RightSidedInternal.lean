/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.OneSided
public import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep
public import CslibFrontier.Computability.Languages.LinearPumping

/-!
# Internal one-sided contextual languages without choice are context-free

Theorem 4.3, item 3 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] states,
without proof, that `rIC = rlIC ⊂ CF ∩ IC`. An internal grammar without choice and with right
contexts `$v` inserts a context word `v` at any position of the current word. Starting from an
axiom `a₁ ⋯ aₙ`, the words obtained are exactly the words `x₀a₁x₁ ⋯ aₙxₙ` in which every `xᵢ`
is obtained from the empty word. Those form the language of the nonterminal `X` with the rules
`X → λ` and `X → X v₁ X ⋯ vₖ X` for every context word `v = v₁ ⋯ vₖ`.

## Main results

* `Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_isRightSided`:
  `rIC ⊆ CF`.
* `Cslib.ContextualGrammar.isContextFree_language_internal_withoutChoice_of_oneSided`:
  `rlIC ⊆ CF`, using `rlIC = rIC`.
* `Cslib.exists_rightSided_internal_of_isRegular`: `REG ⊆ rICC` (Theorem 4.3,
  item 6, first inclusion; the proof of Lemma 2.10 uses right contexts only).
* `Cslib.Language.insertAB_mem_rightSided_not_isRegular`: the inclusion is strict, already for
  `rIC`: inserting `ab` anywhere, starting from the empty word, gives a non-regular language.
* `Cslib.Language.insertAB_mem_rightSided_not_isLinear`: `rlIC - LIN ≠ ∅` (Theorem 4.3, item 3).
  The same language, the Dyck language over `a, b`, is not linear: pumping `aᴺbᴺaᴺbᴺ` with
  `ContextFreeGrammar.IsLinear.pumping` shortens the first `a`-block and the last `b`-block, which
  produces a prefix with more `b`s than `a`s.
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

variable {B : List (List T)} {cs : List (WordContext T)}

/-- Internal derivations are compatible with adding a prefix and a suffix. -/
theorem Derives.internal_append {G : ContextualGrammar T} {u w : List T}
    (h : G.Derives .internal u w) (p s : List T) :
    G.Derives .internal (p ++ u ++ s) (p ++ w ++ s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    obtain ⟨p', x, s', rfl, r, hr, hx, rfl⟩ := (internalStep_iff G).mp hstep
    exact (internalStep_iff G).mpr ⟨p ++ p', x, s' ++ s, by simp, r, hr, hx, by simp⟩

/-- In an internal grammar without choice, a right context `$v` inserts `v` at any position. -/
theorem derives_internal_withoutChoice_insert {c : WordContext T} (hc : c ∈ cs)
    (hl : c.left = []) (y z : List T) :
    (withoutChoice B cs).Derives .internal (y ++ z) (y ++ c.right ++ z) :=
  Relation.ReflTransGen.single ((internalStep_iff _).mpr
    ⟨y, [], z, by simp, ContextualRule.unrestricted c, List.mem_map_of_mem hc, trivial, by
      simp [ContextualRule.unrestricted, WordContext.adjoin, hl]⟩)

/-- The padding `X a₁ X a₂ ⋯ X aₙ X` of a word, with `X` the nonterminal `false`. -/
private def pad (w : List T) : List (Symbol T Bool) :=
  .nonterminal false :: w.flatMap fun a => [.terminal a, .nonterminal false]

private theorem pad_append (y z : List T) :
    pad (y ++ z) = pad y ++ z.flatMap fun a => [.terminal a, .nonterminal false] := by
  simp [pad]

private theorem pad_cons (a : T) (w : List T) :
    pad (a :: w) = .nonterminal false :: .terminal a :: pad w := by
  simp [pad]

private theorem exists_pad_eq_concat (y : List T) :
    ∃ pre, pad y = pre ++ [.nonterminal false] := by
  induction y with
  | nil => exact ⟨[], rfl⟩
  | cons a y ih =>
    obtain ⟨pre, hpre⟩ := ih
    exact ⟨.nonterminal false :: .terminal a :: pre, by rw [pad_cons, hpre]; rfl⟩

/-- **Theorem 4.3, item 3** (`rIC ⊆ CF`) [EhrenfeuchtPaunRozenberg1997]: an internal grammar
without choice and with right contexts only generates a context-free language. -/
theorem isContextFree_language_internal_withoutChoice_of_isRightSided
    (hcs : ∀ c ∈ cs, c.left = []) :
    ((withoutChoice B cs).language .internal).IsContextFree := by
  classical
  set G := withoutChoice B cs
  let rulesList : List (ContextFreeRule T Bool) :=
    ⟨false, []⟩ :: (cs.map fun c => ⟨false, pad c.right⟩) ++ B.map fun w => ⟨true, pad w⟩
  let g : ContextFreeGrammar T := ⟨Bool, true, rulesList.toFinset⟩
  have hnil : (⟨false, []⟩ : ContextFreeRule T Bool) ∈ g.rules :=
    List.mem_toFinset.mpr (by simp [rulesList])
  have hctx : ∀ c ∈ cs, (⟨false, pad c.right⟩ : ContextFreeRule T Bool) ∈ g.rules := by
    intro c hc
    refine List.mem_toFinset.mpr ?_
    simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨c, hc, rfl⟩)
  have hax : ∀ w ∈ B, (⟨true, pad w⟩ : ContextFreeRule T Bool) ∈ g.rules := by
    intro w hw
    refine List.mem_toFinset.mpr ?_
    simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr ⟨w, hw, rfl⟩
  have hstep (r : ContextFreeRule T Bool) (hr : r ∈ g.rules) (p s : List (Symbol T Bool)) :
      g.Derives (p ++ [.nonterminal r.input] ++ s) (p ++ r.output ++ s) :=
    Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p s⟩
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · -- Soundness: evaluate `X` as the words derived from `λ`, and the start symbol as `L`.
    let Sem : Bool → _root_.Language T := fun b =>
      if b then G.language .internal else {x | G.Derives .internal [] x}
    let evalSym : Symbol T Bool → _root_.Language T
      | .terminal t => {[t]}
      | .nonterminal b => Sem b
    let eval (u : List (Symbol T Bool)) : _root_.Language T := (u.map evalSym).prod
    have heval_term (x : List T) : eval (x.map Symbol.terminal) = {x} := by
      induction x with
      | nil => rfl
      | cons t xs ih =>
        change ({[t]} : _root_.Language T) * eval (xs.map Symbol.terminal) = {t :: xs}
        rw [ih, _root_.Language.mul_def]
        exact Set.image2_singleton
    have hpad : ∀ (u z : List T), z ∈ eval (pad u) → G.Derives .internal u z := by
      intro u
      induction u with
      | nil =>
        intro z hz
        have hz' : z ∈ Sem false * 1 := hz
        rw [mul_one] at hz'
        exact hz'
      | cons a u ih =>
        intro z hz
        rw [pad_cons] at hz
        change z ∈ Sem false * ({[a]} * eval (pad u)) at hz
        obtain ⟨x₀, hx₀, _, ⟨_, rfl, z', hz', rfl⟩, rfl⟩ := hz
        have h1 := (ih z' hz').internal_append [a] []
        have h2 := (show G.Derives .internal [] x₀ from hx₀).internal_append [] (a :: z')
        simp only [List.nil_append, List.append_nil, List.singleton_append] at h1 h2
        exact h1.trans h2
    have hrule : ∀ r ∈ g.rules, eval r.output ≤ Sem r.input := by
      intro r hr
      have hr' := List.mem_toFinset.mp hr
      simp only [rulesList, List.mem_cons, List.mem_append, List.mem_map] at hr'
      rcases hr' with (rfl | ⟨c, hc, rfl⟩) | ⟨u, hu, rfl⟩
      · rintro _ rfl
        exact Relation.ReflTransGen.refl
      · intro z hz
        have hv := derives_internal_withoutChoice_insert (B := B) hc (hcs c hc) [] []
        simp only [List.nil_append, List.append_nil] at hv
        exact hv.trans (hpad _ z hz)
      · intro z hz
        exact ⟨u, hu, hpad u z hz⟩
    have hsound {u v} (h : g.Derives u v) : eval v ≤ eval u := by
      induction h with
      | refl => exact le_rfl
      | tail _ hp ih =>
        obtain ⟨r, hr, hrw⟩ := hp
        obtain ⟨pre, suf, rfl, rfl⟩ := hrw.exists_parts
        refine le_trans ?_ ih
        simp only [eval, List.map_append, List.prod_append, List.map_singleton, List.prod_cons,
          List.prod_nil, mul_one]
        exact Set.image2_subset (Set.image2_subset le_rfl (hrule r hr)) le_rfl
    intro hder
    have hmem : w ∈ eval [Symbol.nonterminal g.initial] :=
      hsound hder (heval_term w ▸ Set.mem_singleton w)
    simpa [eval, evalSym, Sem, g] using hmem
  · -- Completeness: the start symbol derives the padding of every word of `L`.
    intro hw
    have herase : ∀ u : List T, g.Derives (pad u) (u.map Symbol.terminal) := by
      intro u
      induction u with
      | nil => simpa [pad] using hstep _ hnil [] []
      | cons a u ih =>
        rw [pad_cons]
        have h1 := hstep _ hnil [] (.terminal a :: pad u)
        simp only [List.nil_append] at h1
        exact h1.trans (by simpa using ih.append_left [Symbol.terminal a])
    have hpadder : g.Derives [.nonterminal true] (pad w) := by
      refine G.language_ind (P := fun w => g.Derives [.nonterminal true] (pad w))
        (fun a ha => ?_) (fun u v _ hst ih => ?_) hw
      · simpa using hstep _ (hax a ha) [] []
      · obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ := (internalStep_iff G).mp hst
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
        obtain ⟨pre, hpre⟩ := exists_pad_eq_concat (p ++ x)
        have h1 := hstep _ (hctx c hc) pre
          (s.flatMap fun a => [.terminal a, .nonterminal false])
        refine ih.trans ?_
        have e1 : pad (p ++ x ++ s) = pre ++ [.nonterminal false] ++
            s.flatMap fun a => [.terminal a, .nonterminal false] := by
          rw [pad_append, hpre]
        have e2 : pad (p ++ (ContextualRule.unrestricted c).context.adjoin x ++ s) =
            pre ++ pad c.right ++ s.flatMap fun a => [.terminal a, .nonterminal false] := by
          simp only [ContextualRule.unrestricted, WordContext.adjoin, hcs c hc, List.nil_append]
          rw [← List.append_assoc p x c.right, pad_append (p ++ x ++ c.right) s,
            pad_append (p ++ x) c.right, hpre]
          simp [pad]
        rw [e1, e2]
        exact h1
    exact hpadder.trans (herase w)

/-- **Theorem 4.3, item 3** (`rlIC ⊆ CF`) [EhrenfeuchtPaunRozenberg1997]: an internal grammar
without choice whose contexts are one-sided generates a context-free language. -/
theorem isContextFree_language_internal_withoutChoice_of_oneSided
    (hcs : ∀ c ∈ cs, c.left = [] ∨ c.right = []) :
    ((withoutChoice B cs).language .internal).IsContextFree := by
  rw [← language_internal_withoutChoice_rightSided hcs]
  refine isContextFree_language_internal_withoutChoice_of_isRightSided fun c hc => ?_
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp hc
  rfl

end ContextualGrammar

namespace Language

/-- The internal grammar without choice with axiom `λ` and the right context `$ab`. -/
def insertABGrammar (a b : T) : ContextualGrammar T :=
  ContextualGrammar.withoutChoice [[]] [⟨[], [a, b]⟩]

theorem replicate_mem_insertABGrammar (a b : T) (k : ℕ) :
    List.replicate k a ++ List.replicate k b ∈ (insertABGrammar a b).language .internal := by
  induction k with
  | zero => exact ContextualGrammar.mem_language_of_mem_axioms _ (by simp [insertABGrammar,
      ContextualGrammar.withoutChoice])
  | succ k ih =>
    obtain ⟨w, hw, hder⟩ := ih
    refine ⟨w, hw, hder.trans ?_⟩
    have h := ContextualGrammar.derives_internal_withoutChoice_insert (B := [[]])
      (cs := [⟨[], [a, b]⟩]) (c := ⟨[], [a, b]⟩) List.mem_cons_self rfl
      (List.replicate k a) (List.replicate k b)
    have e : List.replicate (k + 1) a ++ List.replicate (k + 1) b =
        List.replicate k a ++ [a, b] ++ List.replicate k b := by
      rw [List.replicate_succ', List.replicate_succ]
      simp
    rw [e]
    exact h

theorem count_of_mem_insertABGrammar [DecidableEq T] {a b : T} (hab : a ≠ b) {w : List T}
    (hw : w ∈ (insertABGrammar a b).language .internal) : w.count a = w.count b := by
  refine (insertABGrammar a b).language_ind (P := fun w => w.count a = w.count b)
    (fun u hu => ?_) (fun u v _ hstep ih => ?_) hw
  · simp only [insertABGrammar, ContextualGrammar.withoutChoice, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    subst hu
    rfl
  · obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ :=
      (ContextualGrammar.internalStep_iff _).mp hstep
    simp only [insertABGrammar, ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
      List.mem_singleton] at hr
    subst hr
    simp only [ContextualRule.unrestricted, WordContext.adjoin, List.count_append] at ih ⊢
    simp [hab, hab.symm]
    omega

/-- **Theorem 4.3, item 6, strictness of the first inclusion** (`REG ⊂ rICC`)
[EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, the internal grammar without choice with axiom `λ`
and right context `$ab` generates a non-regular language. -/
theorem insertAB_mem_rightSided_not_isRegular {a b : T} (hab : a ≠ b) :
    (insertABGrammar a b).IsRightSided ∧
      ¬ ((insertABGrammar a b).language .internal).IsRegular := by
  classical
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [insertABGrammar, ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
      List.mem_singleton] at hr
    subst hr
    rfl
  refine Cslib.Language.IsRegular.not_of_distinguishing (ι := ℕ)
    (fun k => List.replicate k a) (fun k => List.replicate k b)
    (replicate_mem_insertABGrammar a b) (fun k j hkj h => ?_)
  have := count_of_mem_insertABGrammar hab h
  simp [List.count_replicate, hab, hab.symm] at this
  omega

private theorem prefix_count_insert [DecidableEq T] {a b : T} (hab : a ≠ b) {q s : List T}
    (h : ∀ y z, q ++ s = y ++ z → y.count b ≤ y.count a) :
    ∀ y z, q ++ [a, b] ++ s = y ++ z → y.count b ≤ y.count a := by
  intro y z hyz
  rw [List.append_assoc] at hyz
  rcases List.append_eq_append_iff.mp hyz with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
  · rcases c with _ | ⟨c₁, _ | ⟨c₂, c⟩⟩
    · simpa using h q s rfl
    · simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      have := h q s rfl
      simp [List.count_append, hab]
      omega
    · simp only [List.cons_append, List.cons.injEq, List.nil_append] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      have := h (q ++ c) z (by simp)
      simp only [List.count_append, List.count_cons] at this ⊢
      simp [hab, hab.symm]
      omega
  · exact h y (c ++ s) (by simp)

/-- Every prefix of a word generated by inserting `ab` has at least as many `a`s as `b`s. -/
theorem prefix_count_of_mem_insertABGrammar [DecidableEq T] {a b : T} (hab : a ≠ b)
    {w : List T} (hw : w ∈ (insertABGrammar a b).language .internal) :
    ∀ y z, w = y ++ z → y.count b ≤ y.count a := by
  refine (insertABGrammar a b).language_ind
    (P := fun w => ∀ y z, w = y ++ z → y.count b ≤ y.count a)
    (fun u hu => ?_) (fun u v _ hstep ih => ?_) hw
  · simp only [insertABGrammar, ContextualGrammar.withoutChoice, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    subst hu
    intro y z h
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp h.symm
    simp
  · obtain ⟨p, x, s, rfl, r, hr, -, rfl⟩ :=
      (ContextualGrammar.internalStep_iff _).mp hstep
    simp only [insertABGrammar, ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
      List.mem_singleton] at hr
    subst hr
    simp only [ContextualRule.unrestricted, WordContext.adjoin] at ih ⊢
    have := prefix_count_insert hab (q := p ++ x) (s := s) (by simpa [List.append_assoc] using ih)
    simpa [List.append_assoc] using this

private theorem eq_of_mem_of_append_eq_replicate {l₁ l₂ r : List T} {c : T} {N : ℕ}
    (h : l₁ ++ l₂ = List.replicate N c ++ r) (hl : l₁.length ≤ N) : ∀ d ∈ l₁, d = c := by
  have := congrArg (List.take l₁.length) h
  rw [List.take_left', List.take_append_of_le_length (by simpa using hl),
    List.take_replicate] at this
  · intro d hd
    rw [this] at hd
    exact List.eq_of_mem_replicate hd
  · rfl

/-- **Theorem 4.3, item 3, second part** (`rlIC - LIN ≠ ∅`) [EhrenfeuchtPaunRozenberg1997]: for
`a ≠ b`, the internal grammar without choice with axiom `λ` and right context `$ab` generates a
language that no linear context-free grammar generates. -/
theorem insertAB_mem_rightSided_not_isLinear {a b : T} (hab : a ≠ b) :
    (insertABGrammar a b).IsRightSided ∧
      ¬ ∃ g : ContextFreeGrammar T, g.IsLinear ∧
        g.language = (insertABGrammar a b).language .internal := by
  classical
  refine ⟨(insertAB_mem_rightSided_not_isRegular hab).1, ?_⟩
  rintro ⟨g, hlin, hg⟩
  obtain ⟨P, hP⟩ := hlin.pumping
  set N := P + 1 with hN
  set A := List.replicate N a ++ List.replicate N b with hA
  have hAmem : A ∈ (insertABGrammar a b).language .internal := replicate_mem_insertABGrammar a b N
  have hAAmem : A ++ A ∈ (insertABGrammar a b).language .internal := by
    obtain ⟨w₀, hw₀, hder⟩ := hAmem
    have hw₀' : w₀ = [] := by
      simpa [insertABGrammar, ContextualGrammar.withoutChoice] using hw₀
    subst hw₀'
    refine ⟨[], hw₀, hder.trans ?_⟩
    have h := hder.internal_append A []
    simp only [List.append_nil] at h
    exact h
  have hAlen : A.length = 2 * N := by simp [hA]; omega
  obtain ⟨u, v, x, y, z, hw, hlen, hvy, hpump⟩ :=
    hP (A ++ A) (hg ▸ hAAmem) (by simp only [List.length_append, hAlen]; omega)
  have h0 := hg ▸ hpump 0
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at h0
  simp only [List.length_append] at hlen
  -- `v` consists of `a`s and `y` of `b`s
  have hv : ∀ d ∈ v, d = a := by
    have e : u ++ v ++ (x ++ y ++ z) = List.replicate N a ++ (List.replicate N b ++ A) := by
      rw [show u ++ v ++ (x ++ y ++ z) = A ++ A by rw [hw]; simp [List.append_assoc]]
      simp only [hA, List.append_assoc]
    have := eq_of_mem_of_append_eq_replicate e (by simp; omega)
    exact fun d hd => this d (by simp [hd])
  have hy : ∀ d ∈ y, d = b := by
    have e : u ++ v ++ x ++ (y ++ z) = A ++ List.replicate N a ++ List.replicate N b := by
      rw [show u ++ v ++ x ++ (y ++ z) = A ++ A by rw [hw]; simp [List.append_assoc]]
      simp only [hA, List.append_assoc]
    have e' : (y ++ z).reverse ++ (u ++ v ++ x).reverse =
        List.replicate N b ++ (A ++ List.replicate N a).reverse := by
      rw [← List.reverse_append, e, List.reverse_append, List.reverse_replicate]
    have := eq_of_mem_of_append_eq_replicate e' (by simp; omega)
    exact fun d hd => this d (by simp [hd])
  have hva : v.count a = v.length := List.count_eq_length.mpr fun d hd => (hv d hd).symm
  have hvb : v.count b = 0 := List.count_eq_zero.mpr fun hb => hab (hv b hb).symm
  have hyb : y.count b = y.length := List.count_eq_length.mpr fun d hd => (hy d hd).symm
  have hya : y.count a = 0 := List.count_eq_zero.mpr fun ha => hab (hy a ha)
  -- pumping down keeps the numbers of `a`s and `b`s equal, so `|v| = |y|`
  have hcount := count_of_mem_insertABGrammar hab h0
  have hcA : A.count a = N ∧ A.count b = N := by
    simp [hA, List.count_replicate, hab, hab.symm]
  have hcw := congrArg (List.count a) hw
  have hcw' := congrArg (List.count b) hw
  simp only [List.count_append] at hcw hcw' hcount
  -- the prefix of `A` before `x`
  have hk : (u ++ v).length ≤ A.length := by simp; omega
  have hA' : A = u ++ v ++ A.drop (u ++ v).length := by
    have : (A ++ A).take (u ++ v).length = u ++ v := by
      rw [show A ++ A = u ++ v ++ (x ++ y ++ z) by rw [hw]; simp [List.append_assoc]]
      exact List.take_left ..
    rw [List.take_append_of_le_length hk] at this
    conv_lhs => rw [← List.take_append_drop (u ++ v).length A, this]
  set x₁ := A.drop (u ++ v).length
  have hx₁ : x₁ ++ A = x ++ (y ++ z) := by
    have : u ++ v ++ (x₁ ++ A) = u ++ v ++ (x ++ (y ++ z)) := by
      rw [← List.append_assoc, ← hA', hw]
      simp [List.append_assoc]
    exact List.append_cancel_left this
  have hx₁len : x₁.length ≤ x.length := by
    have := congrArg List.length hx₁
    simp only [List.length_append, hAlen] at this
    have : x₁.length ≤ 2 * N := by simp [x₁, hAlen]
    omega
  have hxsplit : x = x₁ ++ x.drop x₁.length := by
    have := congrArg (List.take x₁.length) hx₁
    rw [List.take_left, List.take_append_of_le_length hx₁len] at this
    exact (List.take_append_drop x₁.length x).symm.trans (by rw [← this])
  have hpre := prefix_count_of_mem_insertABGrammar hab h0 (u ++ x₁) (x.drop x₁.length ++ z)
    (by (conv_lhs => rw [hxsplit]); simp only [List.append_assoc])
  have hcA' := congrArg (List.count a) hA'
  have hcA'' := congrArg (List.count b) hA'
  simp only [List.count_append] at hcA' hcA'' hpre
  have hv0 : v.length = 0 := by omega
  have hy0 : y.length = 0 := by omega
  rw [List.eq_nil_of_length_eq_zero hv0, List.eq_nil_of_length_eq_zero hy0] at hvy
  exact hvy rfl

end Language

end Cslib
