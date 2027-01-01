/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.LazyCompose

/-!
# Lazy Sponge-State Association Table and Evaluation Invariants

Internal helper module defining the lazy sponge-state collision predicate `chCollBad`, table lookup
`lookupTable`, lazy message-absorption program `evalMsgsM`, and their injectivity, query-bound,
equivalence, and latch invariants for
`CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeCollision`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SpongeTable

variable {Ch Block : Type}

/-- Bad-event latch predicate: a fresh chaining query maps to a previously recorded state. -/
@[expose] public def chCollBad [DecidableEq Ch] [DecidableEq Block]
    (seen : List ((Unit ⊕ (Ch × Block)) × Ch))
    (x : Unit ⊕ (Ch × Block)) (s : Ch) (_ : List ((Unit ⊕ (Ch × Block)) × Ch)) : Bool :=
  (lookupG id seen x).isNone && seen.any fun p => decide (p.2 = s)

/-- Replay sponge absorption of `bs` inside the lazy chaining association list `seen`. -/
@[expose] public def lookupTable [DecidableEq Ch] [DecidableEq Block]
    (seen : List ((Unit ⊕ (Ch × Block)) × Ch)) : List Block → Option Ch :=
  fun bs => bs.foldlM (fun s b => lookupG id seen (Sum.inr (s, b))) =<< lookupG id seen (Sum.inl ())

private theorem foldlM_snoc {α β : Type} (f : α → β → Option α) :
    ∀ (l : List β) (b : β) (a : α),
      (l ++ [b]).foldlM f a = (l.foldlM f a >>= fun a' => f a' b)
  | [], _, _ => by simp
  | x :: xs, b, a => by
    simp only [List.cons_append, List.foldlM_cons, bind_assoc]
    exact congrArg (f a x >>= ·) (funext fun a' => foldlM_snoc f xs b a')

private theorem nodup_fst_cons_of_lookupG_none {M Out : Type} [DecidableEq M]
    {seen : List (M × Out)} {x : M} {v : Out}
    (hnd : (seen.map Prod.fst).Nodup) (hv : lookupG id seen x = none) :
    (((x, v) :: seen).map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨fun hm => by
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
    have hnone := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hv) p hp
    simp [hpx] at hnone, hnd⟩

private theorem lookupG_eq_some_iff_mem [DecidableEq Ch] [DecidableEq Block]
    {seen : List ((Unit ⊕ (Ch × Block)) × Ch)} (hnd : (seen.map Prod.fst).Nodup)
    {x : Unit ⊕ (Ch × Block)} {s : Ch} :
    lookupG id seen x = some s ↔ (x, s) ∈ seen := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hx : p.1 = x := by simpa using List.find?_some hp
    exact hx ▸ List.mem_of_find?_eq_some hp
  · intro hmem
    cases hf : seen.find? (fun p => decide (id p.1 = x)) with
    | none => simpa using List.find?_eq_none.mp hf (x, s) hmem
    | some p =>
      have hx : p.1 = x := by simpa using List.find?_some hf
      have hpair : ∀ {l : List ((Unit ⊕ (Ch × Block)) × Ch)}, (l.map Prod.fst).Nodup →
          p ∈ l → (x, s) ∈ l → p = (x, s) := by
        intro l
        induction l with
        | nil => intro _ hp; simp at hp
        | cons q qs ih =>
          intro hnd' hp hxs
          rw [List.map_cons, List.nodup_cons] at hnd'
          rcases List.mem_cons.mp hp with hpq | hp' <;>
            rcases List.mem_cons.mp hxs with hxq | hxs'
          · exact hpq.trans hxq.symm
          · exact absurd (List.mem_map.mpr ⟨(x, s), hxs', by simpa [← hpq] using hx.symm⟩) hnd'.1
          · exact absurd (List.mem_map.mpr ⟨p, hp', by simpa [← hxq] using hx⟩) hnd'.1
          · exact ih hnd'.2 hp' hxs'
      rw [lookupG, hf]
      exact congrArg some (congrArg Prod.snd (hpair hnd (List.mem_of_find?_eq_some hf) hmem))

/-- When both keys and values in `seen` are duplicate-free, `lookupTable seen` is injective. -/
public theorem lookupTable_injective [DecidableEq Ch] [DecidableEq Block]
    {seen : List ((Unit ⊕ (Ch × Block)) × Ch)}
    (hfst : (seen.map Prod.fst).Nodup) (hsnd : (seen.map Prod.snd).Nodup) :
    ∀ {bs₁ bs₂ : List Block} {s : Ch},
      lookupTable seen bs₁ = some s → lookupTable seen bs₂ = some s → bs₁ = bs₂ := by
  have huniq : ∀ {l : List ((Unit ⊕ (Ch × Block)) × Ch)}, (l.map Prod.snd).Nodup →
      ∀ {x₁ x₂ : Unit ⊕ (Ch × Block)} {s : Ch}, (x₁, s) ∈ l → (x₂, s) ∈ l → x₁ = x₂ := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h1; simp at h1
    | cons q qs ih =>
      intro hnd x₁ x₂ s h1 h2
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with hq1 | h1' <;> rcases List.mem_cons.mp h2 with hq2 | h2'
      · exact (congrArg Prod.fst hq1).trans (congrArg Prod.fst hq2).symm
      · exact absurd (List.mem_map.mpr ⟨(x₂, s), h2', by simpa using congrArg Prod.snd hq1⟩) hnd.1
      · exact absurd (List.mem_map.mpr ⟨(x₁, s), h1', by simpa using congrArg Prod.snd hq2⟩) hnd.1
      · exact ih hnd.2 h1' h2'
  have hne_nil (bs : List Block) (b : Block) {s : Ch}
      (h1 : lookupTable seen [] = some s) (h2 : lookupTable seen (bs ++ [b]) = some s) : False := by
    simp only [lookupTable, Option.bind_eq_bind, foldlM_snoc, List.foldlM_nil] at h1 h2
    obtain ⟨s0, h0, hs0⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, _, hstep⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨_, _, hlast⟩ := Option.bind_eq_some_iff.mp hstep
    have := huniq hsnd ((lookupG_eq_some_iff_mem hfst).mp (Option.some.inj hs0 ▸ h0))
      ((lookupG_eq_some_iff_mem hfst).mp hlast)
    simp at this
  intro bs₁
  induction bs₁ using List.reverseRecOn with
  | nil =>
    intro bs₂ _ h1 h2
    cases bs₂ using List.reverseRecOn with
    | nil => rfl
    | append_singleton bs₂' b₂ => exact (hne_nil bs₂' b₂ h1 h2).elim
  | append_singleton bs₁' b₁ ih =>
    intro bs₂ _ h1 h2
    cases bs₂ using List.reverseRecOn with
    | nil => exact (hne_nil bs₁' b₁ h2 h1).elim
    | append_singleton bs₂' b₂ =>
      simp only [lookupTable, Option.bind_eq_bind, foldlM_snoc] at h1 h2
      obtain ⟨s0₁, h0₁, hst₁⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨s₁, hl₁, hlast₁⟩ := Option.bind_eq_some_iff.mp hst₁
      obtain ⟨s0₂, h0₂, hst₂⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨s₂, hl₂, hlast₂⟩ := Option.bind_eq_some_iff.mp hst₂
      cases huniq hsnd ((lookupG_eq_some_iff_mem hfst).mp hlast₁)
        ((lookupG_eq_some_iff_mem hfst).mp hlast₂)
      simp [ih (s := s₁) (by rw [lookupTable, h0₁]; exact hl₁)
        (by rw [lookupTable, h0₂]; exact hl₂)]

/-- Oracle program absorbing a single message block list from chaining state `s`. -/
@[expose] public def evalAbsorbM :
    Ch → List Block → ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) Ch
  | s, [] => pure s
  | s, b :: bs => ProbOracleComp.query (Sum.inr (s, b)) >>= fun s' => evalAbsorbM s' bs

/-- Oracle program evaluating `evalAbsorbM` across a list of messages from initial state `s₀`. -/
@[expose] public def evalMsgsFromM (s₀ : Ch) :
    List (List Block) → ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) (List Ch)
  | [] => pure []
  | bs :: bss => evalAbsorbM s₀ bs >>= fun s => evalMsgsFromM s₀ bss >>= fun ss => pure (s :: ss)

/-- Oracle program evaluating `absorbList` on a list of block sequences. -/
@[expose] public def evalMsgsM :
    List (List Block) → ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) (List Ch)
  | [] => pure []
  | bs :: bss => ProbOracleComp.query (Sum.inl ()) >>= fun s₀ => evalMsgsFromM s₀ (bs :: bss)

private theorem isQueryBounded_evalAbsorbM :
    ∀ (s : Ch) (bs : List Block), (evalAbsorbM s bs).IsQueryBounded bs.length
  | s, [] => .pure s 0
  | s, b :: bs =>
    ((IsQueryBounded.query (spec := fun _ : Unit ⊕ (Ch × Block) => Ch) (Sum.inr (s, b))).bind
      fun s' => isQueryBounded_evalAbsorbM s' bs).mono (by simp [Nat.add_comm])

/-- `evalMsgsM bss` makes at most `bss.length * L + 1` chaining-oracle queries. -/
public theorem isQueryBounded_evalMsgsM {L : ℕ} (bss : List (List Block))
    (hlen : ∀ bs ∈ bss, bs.length ≤ L) :
    (evalMsgsM (Ch := Ch) bss).IsQueryBounded (bss.length * L + 1) := by
  cases bss with
  | nil => exact .pure [] _
  | cons bs rest =>
    have hfrom : ∀ (s₀ : Ch) (ls : List (List Block)), (∀ l ∈ ls, l.length ≤ L) →
        (evalMsgsFromM s₀ ls).IsQueryBounded (ls.length * L) := by
      intro s₀ ls
      induction ls with
      | nil =>
        intro _
        simpa [evalMsgsFromM] using
          (OracleComp.IsCostBounded.pure ([] : List Ch) 0 :
            (pure ([] : List Ch) :
              ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) (List Ch)).IsQueryBounded 0)
      | cons l ls ih =>
        intro hl
        exact (((isQueryBounded_evalAbsorbM s₀ l).mono
          (hl l (List.mem_cons_self ..))).bind fun s =>
          (ih fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')).bind fun ss =>
            .pure (s :: ss) 0).mono (by simp [Nat.add_mul, Nat.add_comm])
    exact ((IsQueryBounded.query (spec := fun _ : Unit ⊕ (Ch × Block) => Ch) (Sum.inl ())).bind
      fun s₀ => hfrom s₀ (bs :: rest) hlen).mono (by simp [Nat.add_comm])

/-- Running `evalMsgsM bss` against a pure oracle `fCh` computes `bss.map (absorbList fCh)`. -/
public theorem run_evalMsgsM (fCh : Unit ⊕ (Ch × Block) → Ch) (bss : List (List Block)) :
    (evalMsgsM bss).run (fun x => pure (fCh x)) = pure (bss.map (absorbList fCh)) := by
  have habs : ∀ (s : Ch) (bs : List Block),
      (evalAbsorbM s bs).run (fun x => pure (fCh x)) =
        pure (bs.foldl (fun st b => fCh (Sum.inr (st, b))) s) := fun s bs => by
    induction bs generalizing s with
    | nil => rfl
    | cons b bs ih =>
      simp only [evalAbsorbM, run_bind, run_query, pure_bind, List.foldl_cons]
      exact ih _
  have hfrom : ∀ (s₀ : Ch) (ls : List (List Block)),
      (evalMsgsFromM s₀ ls).run (fun x => pure (fCh x)) =
        pure (ls.map fun bs => bs.foldl (fun st b => fCh (Sum.inr (st, b))) s₀) := fun s₀ ls => by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [evalMsgsFromM, run_bind, habs, ih, run_pure, pure_bind, List.map_cons]
  cases bss with
  | nil => rfl
  | cons bs rest =>
    simp only [evalMsgsM, run_bind, run_query, pure_bind, hfrom, List.map_cons]
    rfl

private theorem inv_lazyCh_step [DecidableEq Ch] [DecidableEq Block] [Fintype Ch] [Nonempty Ch]
    {α : Type} (prog : ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) α)
    {s₀ s₁ : List ((Unit ⊕ (Ch × Block)) × Ch)} {a : α}
    (hmem : (a, s₁) ∈ (runWith lazyIdH prog s₀).support) :
    (∀ p ∈ s₀, p ∈ s₁) ∧ ((s₀.map Prod.fst).Nodup → (s₁.map Prod.fst).Nodup) := by
  have hm : (a, (s₁, false)) ∈
      (runWith (OracleComp.withLatch lazyIdH (fun _ _ _ _ => false)) prog (s₀, false)).support := by
    obtain ⟨⟨a', s', b⟩, hb, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((runWith_withLatch_map_fst lazyIdH (fun _ _ _ _ => false) prog s₀ false).symm ▸ hmem)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hbf : b = false := runWith_withLatch_invariant lazyIdH (fun _ _ _ _ => false)
      (fun _ fl => fl = false) (fun _ _ _ hfl _ _ _ => by simpa using hfl) prog rfl hb
    exact hbf ▸ hb
  refine runWith_withLatch_invariant lazyIdH (fun _ _ _ _ => false)
    (fun s _ => (∀ p ∈ s₀, p ∈ s) ∧ ((s₀.map Prod.fst).Nodup → (s.map Prod.fst).Nodup))
    (fun x s _ ⟨hsub, hnd⟩ _ s' hs => ?_) prog ⟨fun _ h => h, id⟩ hm
  unfold lazyIdH at hs
  cases hv : lookupG id s x with
  | some _ =>
    simp only [hv, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs
    exact hs.2 ▸ ⟨hsub, hnd⟩
  | none =>
    simp only [hv, PMF.mem_support_map_iff, Prod.mk.injEq] at hs
    obtain ⟨_, _, _, rfl⟩ := hs
    exact ⟨fun p hp => List.mem_cons_of_mem _ (hsub p hp),
      fun h0 => nodup_fst_cons_of_lookupG_none (hnd h0) hv⟩

/-- Along `withLatch lazyIdH chCollBad`, recorded keys are duplicate-free and an unset latch
guarantees duplicate-free values. -/
public theorem inv_lazyCh_flag [DecidableEq Ch] [DecidableEq Block] [Fintype Ch] [Nonempty Ch]
    {α : Type} (prog : ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) α)
    {s : List ((Unit ⊕ (Ch × Block)) × Ch)} {fl : Bool} {a : α}
    (hmem : (a, (s, fl)) ∈
      (runWith (OracleComp.withLatch lazyIdH chCollBad) prog ([], false)).support) :
    (s.map Prod.fst).Nodup ∧ (fl = false → (s.map Prod.snd).Nodup) := by
  refine runWith_withLatch_invariant lazyIdH chCollBad
    (fun st b => (st.map Prod.fst).Nodup ∧ (b = false → (st.map Prod.snd).Nodup))
    (fun x st b ⟨h1, h2⟩ _ st' hs => ?_) prog ⟨by simp, by simp⟩ hmem
  unfold lazyIdH at hs
  cases hv : lookupG id st x with
  | some _ =>
    simp only [hv, PMF.mem_support_pure_iff, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simpa [chCollBad, hv] using ⟨h1, h2⟩
  | none =>
    simp only [hv, PMF.mem_support_map_iff, Prod.mk.injEq] at hs
    obtain ⟨_, _, rfl, rfl⟩ := hs
    refine ⟨nodup_fst_cons_of_lookupG_none h1 hv, fun hf => ?_⟩
    obtain ⟨hb, hany⟩ := Bool.or_eq_false_iff.mp hf
    simp only [chCollBad, hv, Option.isNone_none, Bool.true_and, List.any_eq_false,
      decide_eq_true_eq] at hany
    exact List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨p, hp, hpr⟩ := List.mem_map.mp hm
      exact hany p hp hpr, h2 hb⟩

private theorem evalAbsorbM_mem_table [DecidableEq Ch] [DecidableEq Block]
    [Fintype Ch] [Nonempty Ch] :
    ∀ (st : Ch) (bs : List Block) (s₀ : List ((Unit ⊕ (Ch × Block)) × Ch))
      {sf : Ch} {s₁ : List ((Unit ⊕ (Ch × Block)) × Ch)},
      (s₀.map Prod.fst).Nodup → (sf, s₁) ∈ (runWith lazyIdH (evalAbsorbM st bs) s₀).support →
      bs.foldlM (fun s b => lookupG id s₁ (Sum.inr (s, b))) st = some sf
  | st, [], _, _, _, _, hm => by
    simp only [evalAbsorbM, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    simp [hm.1]
  | st, b :: bs, s₀, _, _, hnd, hm => by
    rw [evalAbsorbM, runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨st', s'⟩, h1, h2⟩ := hm
    have hsub := inv_lazyCh_step (evalAbsorbM st' bs) h2
    have hnd' : (s'.map Prod.fst).Nodup ∧ (Sum.inr (st, b), st') ∈ s' := by
      cases hv : lookupG id s₀ (Sum.inr (st, b)) <;>
        simp only [lazyIdH, hv, PMF.mem_support_pure_iff, PMF.mem_support_map_iff,
          Prod.mk.injEq] at h1
      · obtain ⟨_, _, rfl, rfl⟩ := h1
        exact ⟨nodup_fst_cons_of_lookupG_none hnd hv, List.mem_cons_self ..⟩
      · obtain ⟨rfl, rfl⟩ := h1
        exact ⟨hnd, (lookupG_eq_some_iff_mem hnd).mp hv⟩
    simp only [List.foldlM_cons,
      (lookupG_eq_some_iff_mem (hsub.2 hnd'.1)).mpr (hsub.1 _ hnd'.2)]
    exact evalAbsorbM_mem_table st' bs s' hnd'.1 h2

private theorem evalMsgsFromM_mem_table [DecidableEq Ch] [DecidableEq Block]
    [Fintype Ch] [Nonempty Ch] (s₀ : Ch) :
    ∀ (ls : List (List Block)) (t₀ : List ((Unit ⊕ (Ch × Block)) × Ch))
      {ts : List Ch} {t₁ : List ((Unit ⊕ (Ch × Block)) × Ch)},
      (t₀.map Prod.fst).Nodup → (ts, t₁) ∈ (runWith lazyIdH (evalMsgsFromM s₀ ls) t₀).support →
      ts.length = ls.length ∧
        ∀ p ∈ ls.zip ts, p.1.foldlM (fun s b => lookupG id t₁ (Sum.inr (s, b))) s₀ = some p.2
  | [], _, _, _, _, hm => by
    simp only [evalMsgsFromM, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    simp [hm.1]
  | l :: ls, t₀, _, t1', hnd, hm => by
    rw [evalMsgsFromM, runWith_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨sf, tm⟩, h1, h2⟩ := hm
    rw [runWith_bind, PMF.mem_support_bind_iff] at h2
    obtain ⟨⟨ss', t1''⟩, h2a, h2b⟩ := h2
    simp only [runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at h2b
    obtain ⟨rfl, rfl⟩ := h2b
    have hndm := (inv_lazyCh_step (evalAbsorbM s₀ l) h1).2 hnd
    have htail := evalMsgsFromM_mem_table s₀ ls tm hndm h2a
    have hsub := inv_lazyCh_step (evalMsgsFromM s₀ ls) h2a
    have hmono : ∀ (bs : List Block) (a r : Ch),
        bs.foldlM (fun s b => lookupG id tm (Sum.inr (s, b))) a = some r →
        bs.foldlM (fun s b => lookupG id t1' (Sum.inr (s, b))) a = some r := by
      intro bs
      induction bs with
      | nil => exact fun _ _ h => h
      | cons b bs ihb =>
        intro a r h
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨a', ha', hr⟩ := h
        exact ⟨a', (lookupG_eq_some_iff_mem (hsub.2 hndm)).mpr
          (hsub.1 _ ((lookupG_eq_some_iff_mem hndm).mp ha')), ihb a' r hr⟩
    refine ⟨by simp [htail.1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hmono l s₀ sf (evalAbsorbM_mem_table s₀ l t₀ hnd h1)
    · exact htail.2 p hp'

/-- Every output produced by running `evalMsgsM bss` lazily matches `lookupTable` on the final
association list. -/
public theorem evalMsgsM_mem_table [DecidableEq Ch] [DecidableEq Block] [Fintype Ch] [Nonempty Ch]
    (bss : List (List Block)) {ss : List Ch} {seen : List ((Unit ⊕ (Ch × Block)) × Ch)}
    (hmem : (ss, seen) ∈ (runWith lazyIdH (evalMsgsM bss) []).support) :
    ss.length = bss.length ∧ ∀ p ∈ bss.zip ss, lookupTable seen p.1 = some p.2 := by
  cases bss with
  | nil =>
    simp only [evalMsgsM, runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    simp [hmem.1]
  | cons bs rest =>
    rw [evalMsgsM, runWith_bind, runWith_query, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨_, tm⟩, h1, h2⟩ := hmem
    simp only [lazyIdH, lookupG, List.find?_nil, Option.map_none, PMF.mem_support_map_iff,
      Prod.mk.injEq] at h1
    obtain ⟨s', _, rfl, rfl⟩ := h1
    have hndm : (([(Sum.inl (), s')] : List ((Unit ⊕ (Ch × Block)) × Ch)).map Prod.fst).Nodup := by
      simp
    have hres := evalMsgsFromM_mem_table s' (bs :: rest) [(Sum.inl (), s')] hndm h2
    have hsub := inv_lazyCh_step (evalMsgsFromM s' (bs :: rest)) h2
    have hl0 : lookupG id seen (Sum.inl ()) = some s' :=
      (lookupG_eq_some_iff_mem (hsub.2 hndm)).mpr (hsub.1 _ (List.mem_cons_self ..))
    exact ⟨hres.1, fun p hp => by
      change (lookupG id seen (Sum.inl ()) >>= fun init =>
        p.1.foldlM (fun s b => lookupG id seen (Sum.inr (s, b))) init) = some p.2
      rw [hl0]
      exact hres.2 p hp⟩

end SpongeTable

end Cslib.Crypto.AIROM.SaltedKMAC
