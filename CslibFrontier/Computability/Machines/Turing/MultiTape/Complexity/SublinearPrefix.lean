/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.UnaryBudgetCopy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Reading a prefix of a pair

Projections of `encProd encA encBits (a, v) = delimit (encA a) ++ v` whose bounds do not depend on
the second component. `Turing.MultiTapeTM.ComputableInOWithOutput.fst` and the linear list
operations charge
the whole input instead.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.fstAfterFrame`: the first component, in time and
  charged space
  `O(|encA a|)`.
* `Turing.MultiTapeTM.ComputableInOWithOutput.takeAfterFrame`: `v.take (L a)`, in time
  `O(|encA a| + T_L a)`
  and charged space `O(|encA a| + S_L a)`, where `L` is computed in unary within `T_L` and `S_L`.
-/

public section

namespace Turing.MultiTapeTM

/-- The first component of a pair, in time and charged space linear in its own encoding: the
machine appends what `frameValueReader` reads to a work tape and emits that tape, so the second
component is not scanned. -/
theorem ComputableInOWithOutput.fstAfterFrame {α β : Type} (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) :
    ComputableInOWithOutput (fun p : α × β => p.1) (encProd encA encB) encA
      (fun p => (encA p.1).length) (fun p => (encA p.1).length) := by
  refine ⟨30, ⟨2, _, inferInstance, (appendRead frameValueReader 0).seq
    (emitWord (Function.Embedding.refl (Fin (0 + 2))) true).freezeInput, fun ⟨a, b⟩ => ?_⟩,
    fun ⟨a, _⟩ => by dsimp only; omega⟩
  set u := encA a
  set v := encB b
  have hr : frameValueReader.read frameValueReader.q₀ (delimit u ++ v) =
      (u, (delimit u).length) := read_frameValueReader u v
  have h₁ := (transformsTapesAt_appendRead frameValueReader (0 : Fin 2) (delimit u ++ v)
    ⟨1, by simp⟩ (by simp) []).wordsAt (p := 1) (p' := 1 + (delimit u).length) (ws := fun _ => [])
    (ws' := Function.update (fun _ => []) 0 u) (e := [])
    (fun q hq => ⟨rfl, hq, rfl⟩) (fun _ _ _ _ _ hQ => by
      simpa only [Nat.sub_self, List.drop_zero, hr, List.nil_append] using hQ)
  have h₂ := ((transformsTapes_emitWord (Function.Embedding.refl (Fin (0 + 2))) true u).words
    (ws := Function.update (fun _ => []) 0 u) (ws' := Function.update (fun _ => []) 0 u) (e := u)
    (fun _ => ⟨by simp, by simp⟩) (fun _ _ _ h => h)).freezeInput (delimit u ++ v)
    (1 + (delimit u).length)
  obtain ⟨p', ws', _, hrun, ⟨_, _, _, rfl⟩, hspace⟩ := ((h₁.seq h₂).mono
    (t' := 30 * (u.length + 1)) (s' := 30 * (u.length + 1))
    (by simp only [Nat.sub_self, List.drop_zero, hr, length_delimit]; simp; omega)
    (by simp only [Nat.sub_self, List.drop_zero, hr]; simp; omega)) _ ⟨1, by simp⟩ _ []
    ⟨rfl, rfl, rfl⟩
  obtain ⟨rp, h0, h1, h2, h3⟩ := (exists_runPath_iff_runFrom rfl).mpr
    ⟨by simpa [wordsCfgAt, Cfg.init_eq_wordsCfg] using hrun,
     by simpa [wordsCfgAt, Cfg.init_eq_wordsCfg] using hspace⟩
  exact computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨rp, h0, (congrArg Cfg.Halted h1).mpr rfl, (congrArg Cfg.output h1).trans rfl, h2, h3⟩

private lemma symbol_of_drop {k : ℕ} {State : Type} {w rest : List Bool} {a : Bool} {i : ℕ}
    (hd : w.drop i = a :: rest) (c : Cfg k Bool State w) (hc : c.inputPos.val = i + 1) :
    c.inputSymbol = some a ∧ w.drop (i + 1) = rest := by
  have hi : i < w.length := by by_contra h; simp [List.drop_of_length_le (not_lt.mp h)] at hd
  obtain ⟨ha, hr⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hi).symm.trans hd)
  exact ⟨by rw [inputSymbolInner i (by omega) hi, ha], hr⟩

private def skipFrameTM : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofTr false fun q inp _ =>
    match q, inp with
    | false, some true => ⟨1, fun _ => (none, 0), none, some true⟩
    | true, some _ => ⟨1, fun _ => (none, 0), none, some false⟩
    | false, some false => ⟨1, fun _ => (none, 0), none, none⟩
    | _, none => ⟨0, fun _ => (none, 0), none, none⟩

private noncomputable def copyLenAfterFrameTM : MultiTapeTM 1 Bool (Bool ⊕ Unit) :=
  skipFrameTM.seq (copyWithUnaryBudget Bool)

private def frameCfg (input : List Bool) (st : Option Bool)
    (pos : Fin (input.length + 2)) (w o : List Bool) : Cfg 1 Bool Bool input :=
  ⟨st, pos, fun _ => tapeOfList w, fun _ => 0, o⟩

private theorem runFrom_skipFrame (u rest w Lword : List Bool) (i : ℕ)
    (hw : w.drop i = delimit u ++ rest) (hi : i + 2 * u.length + 2 < w.length + 2) (o : List Bool) :
    skipFrameTM.runFrom
      (frameCfg w (some false) ⟨i + 1, by omega⟩ Lword o) (2 * u.length + 1) =
      frameCfg w none ⟨i + 2 * u.length + 2, hi⟩ Lword o := by
  induction u generalizing i with
  | nil =>
    have h := (symbol_of_drop hw (frameCfg w (some false) ⟨i + 1, by omega⟩ Lword o) rfl).1
    change skipFrameTM.runFrom _ 1 = _
    rw [runFrom_one, step_of_state rfl, h]
    tm_step [frameCfg, skipFrameTM, List.length_nil]
  | cons b u ih =>
    simp only [List.length_cons] at hi
    rw [delimit_cons] at hw
    have h0 := symbol_of_drop hw (frameCfg w (some false) ⟨i + 1, by omega⟩ Lword o) rfl
    have h1 := symbol_of_drop h0.2 (frameCfg w (some true) ⟨i + 2, by omega⟩ Lword o) rfl
    have hs0 : skipFrameTM.step (frameCfg w (some false) ⟨i + 1, by omega⟩ Lword o) =
        frameCfg w (some true) ⟨i + 2, by omega⟩ Lword o := by
      rw [step_of_state rfl, h0.1]
      tm_step [frameCfg, skipFrameTM]
    have hs1 : skipFrameTM.step (frameCfg w (some true) ⟨i + 2, by omega⟩ Lword o) =
        frameCfg w (some false) ⟨i + 2 + 1, by omega⟩ Lword o := by
      rw [step_of_state rfl, h1.1]
      tm_step [frameCfg, skipFrameTM]
    conv_lhs => rw [show 2 * (b :: u).length + 1 = 1 + (1 + (2 * u.length + 1)) by
      simp only [List.length_cons]; omega]
    rw [runFrom_add, runFrom_one, hs0, runFrom_add, runFrom_one, hs1, ih (i + 2) h1.2 (by omega)]
    congr 1
    ext; simp only [List.length_cons]; omega

private theorem exists_runPath_copyLenAfterFrame (u v : List Bool) (L : ℕ) :
    ∃ p : copyLenAfterFrameTM.RunPath (delimit u ++ v),
      p.head = wordsCfg (delimit u ++ v) (some copyLenAfterFrameTM.q₀)
        (fun _ => List.replicate L true) [] ∧
      p.last.Halted ∧ p.last.output = v.take L ∧
      p.time ≤ 2 * u.length + L + 2 ∧ p.space ≤ 2 * u.length + L + 3 := by
  let w := delimit u ++ v
  let budget := List.replicate L true
  let t := min L v.length + 1
  have ht : t ≤ L + 1 := by dsimp only [t]; omega
  have hskip := runFrom_skipFrame u v w budget 0 (by simp [w]) (by simp [w]; omega) []
  simp only [Nat.zero_add] at hskip
  have hcopy := runFrom_copyWithUnaryBudget w budget L (2 * u.length + 1) 0 (by simp [w])
    (by simp [budget]) []
  have hdrop : w.drop (2 * u.length + 1) = v := by
    change (delimit u ++ v).drop (2 * u.length + 1) = v
    rw [← length_delimit u, List.drop_left]
  have hlen : w.length - (2 * u.length + 1) = v.length := by simp [w, length_delimit]
  simp only [hlen, hdrop, Nat.zero_add, List.nil_append] at hcopy
  have hcomb : copyLenAfterFrameTM.runFrom
      (wordsCfg w (some copyLenAfterFrameTM.q₀) (fun _ => budget) []) (2 * u.length + 1 + t) = _ :=
    runFrom_seq hskip rfl hcopy rfl
  let p := MultiTapeNTM.RunPath.ofDeterministic copyLenAfterFrameTM
    (wordsCfg w (some copyLenAfterFrameTM.q₀) (fun _ => budget) []) (2 * u.length + 1 + t)
  refine ⟨p, rfl, ?_, ?_, by change 2 * u.length + 1 + t ≤ _; omega, ?_⟩
  · change (copyLenAfterFrameTM.runFrom _ (2 * u.length + 1 + t)).Halted
    rw [hcomb]; rfl
  · change (copyLenAfterFrameTM.runFrom _ (2 * u.length + 1 + t)).output = v.take L
    rw [hcomb]; rfl
  · have hs := p.space_le_mul_time_add_one
    change p.space ≤ _
    have hpt : p.time = 2 * u.length + 1 + t := rfl
    omega

/-- Extracting `v.take (L a)` from `encProd encA encBits (a, v)`, for a length `L` computed in unary
in time `T_L` and charged space `S_L`. The bounds do not depend on `v`; they cover `L a` itself, as
computing `L a` in unary takes at least that long. -/
theorem ComputableInOWithOutput.takeAfterFrame {α : Type} {encA : α ↪ List Bool}
    {L T_L S_L : α → ℕ} (hL : ComputableInOWithOutput L encA encUnary T_L S_L) :
    ComputableInOWithOutput (fun p : α × List Bool => p.2.take (L p.1))
      (encProd encA encBits) encBits
      (fun p => (encA p.1).length + T_L p.1) (fun p => (encA p.1).length + S_L p.1) := by
  have hcompL : ComputableInOWithOutput (fun p : α × List Bool => L p.1)
      (encProd encA encBits) encUnary
      (fun p => (encA p.1).length + T_L p.1) (fun p => (encA p.1).length + S_L p.1) :=
    hL.comp (ComputableInOWithOutput.fstAfterFrame encA encBits)
  obtain ⟨c, ⟨k, Q, hfin, tmL, htmL⟩, hlen⟩ := Internal.NormalForm.inO hcompL
  let tm := tmL.outputToWord.seq (copyLenAfterFrameTM.extendTapes (tapeEmb (Fin.last k)))
  let C : ℕ := 6 * c + 2 * k + 20
  have hC (n : ℕ) : C * n = 6 * (c * n) + 2 * k * n + 20 * n := by dsimp only [C]; ring
  refine ⟨C, ⟨k + 1, _, inferInstance, tm, fun ⟨a, v⟩ => ?_⟩, fun ⟨a, v⟩ => ?_⟩
  · simp only [encProd_apply, encBits_apply]
    set u := encA a
    have hphase1 := (htmL (a, v)).outputToWord
    obtain ⟨ws₁, em₁, ⟨hws₁, hem₁⟩, p₀, hp₀_head, hp₀_last, hp₀_time, hp₀_space⟩ :=
      hphase1 (delimit u ++ v) (fun _ => []) [] ⟨rfl, rfl⟩
    subst hws₁; subst hem₁
    obtain ⟨p₁, hp₁_head, hp₁_halt, hp₁_out, hp₁_time, hp₁_space⟩ :=
      exists_runPath_copyLenAfterFrame u v (L a)
    let p₁_ext := p₁.map (embedHom copyLenAfterFrameTM (tapeEmb (Fin.last k))
      (fun _ => tapeOfList []) (fun _ => 0))
    have hp₁_ext_head : p₁_ext.head =
        p₀.last.withState (some (copyLenAfterFrameTM.extendTapes (tapeEmb (Fin.last k))).q₀) := by
      simp only [p₁_ext, RelSeries.head_map, hp₁_head, embedHom_apply, extendTapes_q₀, hp₀_last,
        List.append_nil]
      refine (embed_wordsCfg (tapeEmb (Fin.last k))
        (ws' := Function.update (fun _ => []) (Fin.last k) (List.replicate (L a) true))
        (fun j => by simp [Fin.eq_zero j])
        (fun l hl => by
          have hne : l ≠ Fin.last k := fun h => hl ⟨0, by simp [h]⟩
          simp [hne])).trans rfl
    have hp₀_halt : p₀.last.Halted := by rw [hp₀_last]; rfl
    obtain ⟨q, hq_head, hq_last, hq_time, hq_space, -⟩ :=
      exists_runPath_seq (p₀ := p₀) (p₁ := p₁_ext) hp₀_halt hp₁_ext_head
    have hq_init : q.head = tm.initCfg (delimit u ++ v) := by
      rw [hq_head, hp₀_head]
      simp only [Cfg.mapState, handOver, wordsCfg, MultiTapeNTM.initCfg, tapeOfList_nil,
        tm, MultiTapeTM.seq, MultiTapeTM.combine, MultiTapeTM.outputToWord]
      rfl
    have hq_halt : q.last.Halted := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState, Cfg.Halted] using hp₁_halt
    have hq_out : q.last.output = v.take (L a) := by
      rw [hq_last]
      simpa [p₁_ext, embedHom_apply, Cfg.mapState] using hp₁_out
    have hlen_u : (encUnary (L a)).length = L a := by simp
    have hT_le : q.time ≤ C * (u.length + T_L a + 1) := by
      change q.length ≤ _
      change p₀.length ≤ c * (u.length + T_L a + 1) + (encUnary (L a)).length + 2 at hp₀_time
      change p₁.length ≤ 2 * u.length + L a + 2 at hp₁_time
      have hp₁_t : p₁_ext.length = p₁.length := rfl
      rw [hlen_u] at hp₀_time
      have hL1 := (htmL (a, v)).length_output_le
      rw [hlen_u] at hL1
      change L a ≤ c * (u.length + T_L a + 1) at hL1
      have hCeq := hC (u.length + T_L a + 1)
      omega
    have hS_le : q.space ≤ C * (u.length + S_L a + 1) := by
      have hp₁_s : p₁_ext.space ≤ p₁.space + ((k + 1) - 1) := space_map_embedHom_le ..
      change p₀.space ≤ c * (u.length + S_L a + 1) + 2 * (encUnary (L a)).length + k + 4
        at hp₀_space
      rw [hlen_u] at hp₀_space
      have hL1 := hlen (a, v)
      rw [hlen_u] at hL1
      change L a ≤ c * (u.length + S_L a + 1) at hL1
      have hmulk : 2 * k ≤ 2 * k * (u.length + S_L a + 1) :=
        Nat.le_mul_of_pos_right (2 * k) (by omega)
      have hCeq := hC (u.length + S_L a + 1)
      omega
    have hq_run : tm.runFrom (tm.initCfg (delimit u ++ v)) q.time = q.last := by
      rw [← hq_init]; exact (runPath_last_eq_runFrom q).symm
    refine ⟨⟨q.time, by rw [hq_run]; exact hq_halt, by rw [hq_run]; exact hq_out⟩, ?_, ?_⟩
    · refine runsInTime_iff_halted.mpr ?_
      have hrunT : tm.runFrom (tm.initCfg (delimit u ++ v))
          (C * (u.length + T_L a + 1)) = q.last := by
        rw [← hq_init]; exact runFrom_eq_of_runPath hq_halt hT_le
      rw [hrunT]; exact hq_halt
    · exact runsInSpace_of_runPath hq_init hq_halt hS_le
  · have hL1 := hlen (a, v)
    rw [encUnary_apply, List.length_replicate] at hL1
    rw [encBits_apply]
    refine (List.length_take_le _ _).trans (hL1.trans (Nat.mul_le_mul_right _ ?_))
    dsimp only [C]; omega

end Turing.MultiTapeTM
