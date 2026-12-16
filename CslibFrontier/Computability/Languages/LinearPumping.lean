/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ControlledGrammar.Parallel
import Mathlib.Data.Finset.Lattice.Fold

/-!
# A pumping lemma for linear context-free languages

A context-free grammar is linear when every right-hand side contains at most one nonterminal
(`ContextFreeGrammar.IsLinear`). A derivation in such a grammar is a chain of rules
`A₀ → u₁A₁v₁, A₁ → u₂A₂v₂, …` closed by a terminal rule `Aₖ → x`, generating
`u₁ ⋯ uₖ x vₖ ⋯ v₁`. A repeated nonterminal among the first steps of a shortest such chain gives
the classical pumping lemma for linear languages: both pumped factors lie within a bounded
distance of the two ends of the word.

## Main results

* `ContextFreeGrammar.IsLinear.pumping`: for a linear grammar there is a constant `p` such that
  every word `w` of length at least `p` in the language factors as `w = uvxyz` with
  `|uvyz| ≤ p`, `vy ≠ λ` and `uvⁿxyⁿz` in the language for every `n`.

## References

* [Ehrenfeucht, Păun, and Rozenberg][EhrenfeuchtPaunRozenberg1997]: Theorem 4.3, item 3, uses
  that internal one-sided contextual languages need not be linear.
-/

public section

namespace ContextFreeGrammar

variable {T : Type*}

open Cslib.Language (nonterminalCount nonterminalCount_map_terminal)

/-- One step `src → left dst right` of a linear derivation chain. -/
private structure LStep (T N : Type*) where
  src : N
  left : List T
  dst : N
  right : List T

private def LStep.rule {N : Type*} (s : LStep T N) : ContextFreeRule T N :=
  ⟨s.src, s.left.map .terminal ++ [.nonterminal s.dst] ++ s.right.map .terminal⟩

/-- A chain of steps from `A` to `B`, each given by a rule of `g`. -/
private def Valid (g : ContextFreeGrammar T) : g.NT → List (LStep T g.NT) → g.NT → Prop
  | A, [], B => A = B
  | A, s :: p, B => s.src = A ∧ s.rule ∈ g.rules ∧ Valid g s.dst p B

/-- The nonterminal reached at the end of a chain. -/
private def endpoint {N : Type*} : N → List (LStep T N) → N
  | A, [] => A
  | _, s :: p => endpoint s.dst p

private def outL {N : Type*} (p : List (LStep T N)) : List T := (p.map LStep.left).flatten

private def outR {N : Type*} (p : List (LStep T N)) : List T :=
  (p.reverse.map LStep.right).flatten

variable {g : ContextFreeGrammar T}

private theorem outL_append {N : Type*} (p q : List (LStep T N)) :
    outL (p ++ q) = outL p ++ outL q := by
  simp [outL]

private theorem outR_append {N : Type*} (p q : List (LStep T N)) :
    outR (p ++ q) = outR q ++ outR p := by
  simp [outR]

private theorem endpoint_append {N : Type*} (A : N) (p q : List (LStep T N)) :
    endpoint A (p ++ q) = endpoint (endpoint A p) q := by
  induction p generalizing A with
  | nil => rfl
  | cons s p ih => exact ih s.dst

private theorem valid_append {A C : g.NT} {p q : List (LStep T g.NT)} :
    Valid g A (p ++ q) C ↔ ∃ B, Valid g A p B ∧ Valid g B q C := by
  induction p generalizing A with
  | nil => simp [Valid]
  | cons s p ih =>
    simp only [List.cons_append, Valid, ih]
    constructor
    · rintro ⟨h1, h2, B, h3, h4⟩
      exact ⟨B, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨B, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, B, h3, h4⟩

private theorem Valid.endpoint_eq {A B : g.NT} {p : List (LStep T g.NT)} (h : Valid g A p B) :
    endpoint A p = B := by
  induction p generalizing A with
  | nil => exact h
  | cons s p ih => exact ih h.2.2

private theorem valid_replicate {A : g.NT} {p : List (LStep T g.NT)} (h : Valid g A p A)
    (n : ℕ) : Valid g A (List.replicate n p).flatten A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact valid_append.mpr ⟨A, h, ih⟩

private theorem outL_replicate {N : Type*} (p : List (LStep T N)) (n : ℕ) :
    outL (List.replicate n p).flatten = (List.replicate n (outL p)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, outL_append, ih]; rfl

private theorem outR_replicate {N : Type*} (p : List (LStep T N)) (n : ℕ) :
    outR (List.replicate n p).flatten = (List.replicate n (outR p)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, outR_append, ih, List.replicate_succ',
      List.flatten_append]
    simp

/-- A chain is a derivation of the corresponding sentential form. -/
private theorem Valid.derives {A B : g.NT} {p : List (LStep T g.NT)} (h : Valid g A p B) :
    g.Derives [.nonterminal A]
      ((outL p).map .terminal ++ [.nonterminal B] ++ (outR p).map .terminal) := by
  induction p generalizing A with
  | nil =>
    cases h
    simp only [outL, outR, List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append,
      List.append_nil]
    exact Relation.ReflTransGen.refl
  | cons s p ih =>
    obtain ⟨rfl, hr, hp⟩ := h
    have hstep : g.Produces [.nonterminal s.src] s.rule.output :=
      ⟨s.rule, hr, ContextFreeRule.Rewrites.input_output⟩
    refine hstep.trans_derives ?_
    have := ((ih hp).append_left (s.left.map .terminal)).append_right (s.right.map .terminal)
    simpa [LStep.rule, outL, outR, List.append_assoc] using this

private theorem mem_language_of_valid {B : g.NT} {p : List (LStep T g.NT)} {x : List T}
    (h : Valid g g.initial p B) (hx : ⟨B, x.map .terminal⟩ ∈ g.rules) :
    outL p ++ x ++ outR p ∈ g.language := by
  have hfin : g.Produces [.nonterminal B] (x.map .terminal) :=
    ⟨_, hx, ContextFreeRule.Rewrites.input_output⟩
  have := ((hfin.single.append_left ((outL p).map .terminal)).append_right
    ((outR p).map .terminal))
  simpa [List.append_assoc] using h.derives.trans (by simpa [List.append_assoc] using this)

/-- A sentential form with at most one nonterminal is terminal or has exactly one nonterminal. -/
private theorem shape_of_nonterminalCount_le_one {N : Type*} :
    ∀ l : List (Symbol T N), nonterminalCount l ≤ 1 →
      (∃ x : List T, l = x.map .terminal) ∨
        ∃ (u : List T) (C : N) (v : List T), l = u.map .terminal ++ [.nonterminal C] ++
          v.map .terminal
  | [], _ => .inl ⟨[], rfl⟩
  | .terminal a :: l, h => by
    have h' : nonterminalCount l ≤ 1 := by
      rw [← List.singleton_append, Cslib.Language.nonterminalCount_append] at h
      simpa using h
    rcases shape_of_nonterminalCount_le_one l h' with ⟨x, rfl⟩ | ⟨u, C, v, rfl⟩
    · exact .inl ⟨a :: x, rfl⟩
    · exact .inr ⟨a :: u, C, v, by simp⟩
  | .nonterminal C :: l, h => by
    have h' : nonterminalCount l = 0 := by
      rw [← List.singleton_append, Cslib.Language.nonterminalCount_append] at h
      simp at h
      omega
    rcases shape_of_nonterminalCount_le_one l (by omega) with ⟨x, rfl⟩ | ⟨u, C', v, rfl⟩
    · exact .inr ⟨[], C, x, by simp⟩
    · rw [Cslib.Language.nonterminalCount_append, Cslib.Language.nonterminalCount_append,
        nonterminalCount_map_terminal, nonterminalCount_map_terminal,
        Cslib.Language.nonterminalCount_nonterminal] at h'
      omega

/-- The position of the only nonterminal of a sentential form is unique. -/
private theorem eq_of_single_nonterminal {N : Type*} :
    ∀ (pre suf : List T) (B A : N) (p q : List (Symbol T N)),
      pre.map .terminal ++ [.nonterminal B] ++ suf.map .terminal = p ++ [.nonterminal A] ++ q →
        p = pre.map .terminal ∧ A = B ∧ q = suf.map .terminal
  | [], suf, B, A, [], q, h => by
    simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
      Symbol.nonterminal.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  | [], suf, B, A, c :: p, q, h => by
    simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h
    have hmem : Symbol.nonterminal A ∈ suf.map (Symbol.terminal (N := N)) := by
      rw [h.2]; simp
    simp at hmem
  | a :: pre, suf, B, A, [], q, h => by
    simp at h
  | a :: pre, suf, B, A, c :: p, q, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_single_nonterminal pre suf B A p q
      (by simpa [List.append_assoc] using h)
    exact ⟨rfl, rfl, rfl⟩

/-- Sentential forms derived in a linear grammar are given by chains. -/
private theorem form_of_derives (hlin : g.IsLinear) {f : List (Symbol T g.NT)}
    (h : g.Derives [.nonterminal g.initial] f) :
    (∃ p B, Valid g g.initial p B ∧
        f = (outL p).map .terminal ++ [.nonterminal B] ++ (outR p).map .terminal) ∨
      ∃ p B x, Valid g g.initial p B ∧ ⟨B, x.map .terminal⟩ ∈ g.rules ∧
        f = (outL p ++ x ++ outR p).map .terminal := by
  induction h with
  | refl => exact .inl ⟨[], g.initial, rfl, by simp [outL, outR]⟩
  | tail _ hstep ih =>
    obtain ⟨r, hr, hrew⟩ := hstep
    have hmem := hrew.nonterminal_input_mem
    obtain ⟨p', q', hf, hf'⟩ := hrew.exists_parts
    rcases ih with ⟨p, B, hp, rfl⟩ | ⟨p, B, x, -, -, rfl⟩
    · obtain ⟨rfl, hin, rfl⟩ := eq_of_single_nonterminal _ _ _ _ _ _ hf
      subst hf'
      rcases shape_of_nonterminalCount_le_one r.output (hlin r hr) with ⟨x, hx⟩ |
        ⟨u, C, v, hx⟩
      · refine .inr ⟨p, B, x, hp, ?_, by simp [hx]⟩
        obtain ⟨rin, rout⟩ := r
        simp only at hin hx
        subst hin hx
        exact hr
      · have hrule : LStep.rule ⟨B, u, C, v⟩ ∈ g.rules := by
          obtain ⟨rin, rout⟩ := r
          simp only at hin hx
          subst hin hx
          exact hr
        refine .inl ⟨p ++ [⟨B, u, C, v⟩], C, valid_append.mpr ⟨B, hp, by simp [Valid, hrule]⟩,
          ?_⟩
        simp [outL, outR, hx, List.append_assoc]
    · simp at hmem

/-- The words of a linear grammar are exactly the outputs of closed chains. -/
private theorem exists_valid_of_mem_language (hlin : g.IsLinear) {w : List T}
    (hw : w ∈ g.language) :
    ∃ p B x, Valid g g.initial p B ∧ ⟨B, x.map .terminal⟩ ∈ g.rules ∧
      w = outL p ++ x ++ outR p := by
  rcases form_of_derives hlin hw with ⟨p, B, -, hf⟩ | ⟨p, B, x, hp, hx, hf⟩
  · have : Symbol.nonterminal B ∈ w.map (Symbol.terminal (N := g.NT)) := by rw [hf]; simp
    simp at this
  · exact ⟨p, B, x, hp, hx, List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hf⟩

/-- The maximal length of a right-hand side. -/
private noncomputable def maxLen (g : ContextFreeGrammar T) : ℕ :=
  g.rules.sup fun r => r.output.length

private theorem length_le_maxLen {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    r.output.length ≤ maxLen g :=
  Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr

private theorem Valid.length_le {A B : g.NT} {p : List (LStep T g.NT)} (h : Valid g A p B) :
    (outL p).length + (outR p).length ≤ p.length * maxLen g := by
  induction p generalizing A with
  | nil => simp [outL, outR]
  | cons s p ih =>
    have hs := length_le_maxLen h.2.1
    have hp := ih h.2.2
    simp only [LStep.rule, List.length_append, List.length_map, List.length_singleton] at hs
    simp only [outL, outR, List.map_cons, List.flatten_cons, List.reverse_cons, List.map_append,
      List.flatten_append, List.length_append, List.length_cons] at hp ⊢
    simp only [List.map_nil, List.flatten_nil, List.length_nil] at hp ⊢
    rw [Nat.succ_mul]
    omega

private theorem Valid.src_mem [DecidableEq g.NT] {A B : g.NT} {p : List (LStep T g.NT)}
    (h : Valid g A p B) (hp : p ≠ []) : A ∈ g.rules.image ContextFreeRule.input := by
  obtain ⟨s, p, rfl⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨rfl, hr, -⟩ := h
  exact Finset.mem_image_of_mem _ hr

/-- **Pumping lemma for linear languages**: in a linear grammar, every long enough word `w`
factors as `w = uvxyz` with `|uvyz|` bounded, `vy` nonempty, and `uvⁿxyⁿz` in the language for
all `n`. -/
theorem IsLinear.pumping (hlin : g.IsLinear) :
    ∃ P : ℕ, ∀ w ∈ g.language, P ≤ w.length → ∃ u v x y z : List T,
      w = u ++ v ++ x ++ y ++ z ∧ (u ++ v ++ y ++ z).length ≤ P ∧ v ++ y ≠ [] ∧
      ∀ n : ℕ, u ++ (List.replicate n v).flatten ++ x ++ (List.replicate n y).flatten ++ z ∈
        g.language := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, (g.rules.image ContextFreeRule.input).card = M := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, maxLen g = m := ⟨_, rfl⟩
  refine ⟨(M + 1) * m + 1, fun w hw hlen => ?_⟩
  have hex : ∃ n, ∃ p B x, p.length = n ∧ Valid g g.initial p B ∧
      ⟨B, x.map .terminal⟩ ∈ g.rules ∧ w = outL p ++ x ++ outR p := by
    obtain ⟨p, B, x, h⟩ := exists_valid_of_mem_language hlin hw
    exact ⟨_, p, B, x, rfl, h⟩
  obtain ⟨p, B, x, hplen, hp, hx, rfl⟩ := Nat.find_spec hex
  have hmin : ∀ q : List (LStep T g.NT), q.length < p.length → ∀ B' x',
      Valid g g.initial q B' → ⟨B', x'.map .terminal⟩ ∈ g.rules →
        outL p ++ x ++ outR p ≠ outL q ++ x' ++ outR q := by
    intro q hq B' x' hvq hx' heq
    exact Nat.find_min hex (hplen ▸ hq) ⟨q, B', x', rfl, hvq, hx', heq⟩
  -- the chain has more than `M` steps
  have hlong : M + 1 ≤ p.length := by
    by_contra hlt
    have h1 := hp.length_le
    have h2 := length_le_maxLen hx
    rw [hm] at h1 h2
    simp only [List.length_map] at h2
    simp only [List.length_append] at hlen
    have : p.length * m ≤ M * m := Nat.mul_le_mul_right _ (by omega)
    have : (M + 1) * m = M * m + m := Nat.succ_mul _ _
    omega
  -- pigeonhole on the nonterminals reached after `0, …, M` steps
  let f : ℕ → g.NT := fun i => endpoint g.initial (p.take i)
  have hsplit : ∀ i, Valid g g.initial (p.take i) (f i) ∧ Valid g (f i) (p.drop i) B := by
    intro i
    obtain ⟨E, h1, h2⟩ := valid_append.mp ((List.take_append_drop i p).symm ▸ hp)
    rw [show f i = E from h1.endpoint_eq]
    exact ⟨h1, h2⟩
  have hmaps : ∀ i ∈ Finset.range (M + 1), f i ∈ g.rules.image ContextFreeRule.input := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact (hsplit i).2.src_mem (by simp; omega)
  obtain ⟨i₀, hi₀, j₀, hj₀, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hM]) hmaps
  have key : ∀ i j, i < j → j ≤ M → f i = f j → ∃ u v x' y z : List T,
      outL p ++ x ++ outR p = u ++ v ++ x' ++ y ++ z ∧
        (u ++ v ++ y ++ z).length ≤ (M + 1) * m + 1 ∧ v ++ y ≠ [] ∧
        ∀ n : ℕ, u ++ (List.replicate n v).flatten ++ x' ++ (List.replicate n y).flatten ++ z ∈
          g.language := by
    intro i j hij hjM hfij
    obtain ⟨p₁, hp₁⟩ : ∃ q, q = p.take i := ⟨_, rfl⟩
    obtain ⟨mid, hmid⟩ : ∃ q, q = (p.drop i).take (j - i) := ⟨_, rfl⟩
    obtain ⟨p₃, hp₃⟩ : ∃ q, q = (p.drop i).drop (j - i) := ⟨_, rfl⟩
    have hdecomp : p = p₁ ++ (mid ++ p₃) := by
      subst hp₁ hmid hp₃
      simp only [List.take_append_drop]
    have htakej : p.take j = p₁ ++ mid := by
      subst hp₁ hmid
      conv_lhs => rw [show j = i + (j - i) by omega]
      exact List.take_add ..
    obtain ⟨hv1, hv23⟩ := hsplit i
    rw [← hp₁] at hv1
    have hv23' : Valid g (f i) (mid ++ p₃) B := by
      subst hmid hp₃
      rwa [List.take_append_drop]
    obtain ⟨E, hmidv, hp₃v⟩ := valid_append.mp hv23'
    have hE : E = f i := by
      rw [hfij, ← hmidv.endpoint_eq]
      change _ = endpoint g.initial (p.take j)
      rw [htakej, endpoint_append, hp₁]
    subst hE
    have hlenp : M + 1 ≤ p.length := hlong
    have hlen₁ : p₁.length = i := by rw [hp₁, List.length_take]; omega
    have hlenmid : mid.length = j - i := by
      rw [hmid, List.length_take, List.length_drop]; omega
    refine ⟨outL p₁, outL mid, outL p₃ ++ x ++ outR p₃, outR mid, outR p₁, ?_, ?_, ?_, ?_⟩
    · rw [hdecomp]
      simp only [outL_append, outR_append, List.append_assoc]
    · have hb := (valid_append.mpr ⟨_, hv1, hmidv⟩ : Valid g g.initial (p₁ ++ mid) _).length_le
      rw [hm, outL_append, outR_append, List.length_append, List.length_append,
        List.length_append, hlen₁, hlenmid] at hb
      have : (i + (j - i)) * m ≤ M * m := Nat.mul_le_mul_right _ (by omega)
      have : (M + 1) * m = M * m + m := Nat.succ_mul _ _
      simp only [List.length_append]
      omega
    · intro h0
      rw [List.append_eq_nil_iff] at h0
      refine hmin (p₁ ++ p₃) ?_ B x (valid_append.mpr ⟨_, hv1, hp₃v⟩) hx ?_
      · rw [hdecomp]
        simp only [List.length_append]
        omega
      · conv_lhs => rw [hdecomp]
        simp only [outL_append, outR_append, h0.1, h0.2, List.append_nil, List.nil_append]
    · intro n
      have hv := valid_append.mpr ⟨_, hv1, valid_append.mpr ⟨_, valid_replicate hmidv n, hp₃v⟩⟩
      have := mem_language_of_valid hv hx
      simpa only [outL_append, outR_append, outL_replicate, outR_replicate,
        List.append_assoc] using this
  simp only [Finset.mem_range] at hi₀ hj₀
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i₀ j₀ h (by omega) hfeq
  · exact key j₀ i₀ h (by omega) hfeq.symm

end ContextFreeGrammar
