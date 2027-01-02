/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Internal.LazyOracle

/-!
# Coupling Invariant for Secret-IV Salted Merkle-Damgard

Internal proof module defining the until-bad coupling invariant `Good` between `RealSt` and
`IdealSt` together with its preservation lemmas under adversary queries, prefix evaluation, and
length-block finalization.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

section CouplingInv

variable {Salt CV B : Type} {L : ℕ}
  [DecidableEq Salt] [DecidableEq CV] [DecidableEq B]

/-- Coupling invariant relating `RealSt` and `IdealSt` while `bad = false`. -/
public structure Good (a : Salt) (k : CV) (r : RealSt Salt CV B L)
    (s : IdealSt Salt CV B L) : Prop where
  /-- Real bad flag is unset. -/
  rbad : r.bad = false
  /-- Ideal bad flag is unset. -/
  sbad : s.bad = false
  /-- Output caches agree. -/
  outEq : r.outTbl = s.outTbl
  /-- Prefix chaining-value caches agree. -/
  dataEq : r.dataTbl = s.dataTbl
  /-- Seen secret-CV lists agree. -/
  seenEq : r.seen = s.seen
  /-- Adversary CV sets agree. -/
  advEq : r.advCVs = s.advCVs
  /-- Empty prefix maps to the secret IV `k`. -/
  rootEq : s.dataTbl [] = some k
  /-- Recorded secret CVs are duplicate-free. -/
  nodup : s.seen.Nodup
  /-- Every cached prefix CV belongs to `seen`. -/
  dataMem : ∀ p cv, s.dataTbl p = some cv → cv ∈ s.seen
  /-- Cached prefix CVs are injective. -/
  dataInj : ∀ p₁ p₂ cv, s.dataTbl p₁ = some cv → s.dataTbl p₂ = some cv → p₁ = p₂
  /-- Cached prefix domain is prefix-closed. -/
  dataPrefix : ∀ p b, (s.dataTbl (p ++ [b])).isSome → (s.dataTbl p).isSome
  /-- Every cached output message has a cached prefix CV. -/
  outDom : ∀ m, (s.outTbl m).isSome → (s.dataTbl m.val).isSome
  /-- Oracle tables agree away from `(a, seen)`. -/
  tblAgree : ∀ q, (let (qa, (cv, _)) := q; qa ≠ a ∨ cv ∉ s.seen) → r.tbl q = s.advTbl q
  /-- Every salt-`a` adversary-table entry is recorded in `advCVs`. -/
  advAvoid : ∀ q, (s.advTbl q).isSome → (let (qa, (cv, _)) := q; qa = a → cv ∈ s.advCVs)
  /-- Secret CVs and adversary CVs are disjoint. -/
  disjoint : ∀ cv ∈ s.seen, cv ∉ s.advCVs
  /-- Data-block transitions in `r.tbl` agree with `dataTbl`. -/
  tblData : ∀ p b cv, s.dataTbl p = some cv → r.tbl (a, (cv, .data b)) = s.dataTbl (p ++ [b])
  /-- Length-block finalizations in `r.tbl` agree with `outTbl`. -/
  tblOut : ∀ m cv, s.dataTbl m.val = some cv →
    r.tbl (a, (cv, .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) = s.outTbl m

omit [DecidableEq B] in
/-- Preserves `Good` when recording an adversary CV for a query away from `(a, seen)`. -/
public theorem good_adv_update {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) (q : OracleDom Salt CV B L)
    (hfresh : let (qa, (cv, _)) := q; qa ≠ a ∨ cv ∉ s.seen) :
    Good a k { r with advCVs := updAdv a q r.advCVs } { s with advCVs := updAdv a q s.advCVs } :=
  { hg with
    advEq := by rw [hg.advEq]
    advAvoid := fun x hx hxa => by
      have h := hg.advAvoid x hx hxa
      unfold updAdv
      rcases q with ⟨qa, cv, blk⟩
      dsimp only
      split_ifs
      · exact Finset.mem_insert_of_mem h
      · exact h
    disjoint := fun cv hcv => by
      rcases q with ⟨qa, qcv, blk⟩
      dsimp only at hfresh
      unfold updAdv
      dsimp only
      split_ifs with hqa
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hfresh.elim (fun h => h hqa) (fun h => h hcv)
        · exact hg.disjoint cv hcv hm'
      · exact hg.disjoint cv hcv }

/-- Preserves `Good` when populating a fresh adversary table entry away from `(a, seen)`. -/
public theorem good_adv_update_tbl {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) (q : OracleDom Salt CV B L) (v : CV)
    (hfresh : let (qa, (cv, _)) := q; qa ≠ a ∨ cv ∉ s.seen) :
    Good a k { r with tbl := Function.update r.tbl q (some v), advCVs := updAdv a q r.advCVs }
      { s with advTbl := Function.update s.advTbl q (some v), advCVs := updAdv a q s.advCVs } :=
  let hb := good_adv_update hg q hfresh
  { hb with
    tblAgree := fun x hx => by
      by_cases hxq : x = q
      · subst hxq
        simp
      · simpa [Function.update_of_ne hxq] using hg.tblAgree x hx
    advAvoid := fun x hx hxa => by
      by_cases hxq : x = q
      · subst hxq
        rcases x with ⟨qa, qcv, blk⟩
        dsimp only at hxa
        simp [updAdv, hxa]
      · exact hb.advAvoid x (by simpa [Function.update_of_ne hxq] using hx) hxa
    tblData := fun p b cv hp => by
      rcases q with ⟨qa, qcv, blk⟩
      dsimp only at hfresh
      have hne : (a, (cv, MDBlock.data b)) ≠ (qa, (qcv, blk)) := fun he => by
        cases he
        exact hfresh.elim (fun h => h rfl) (fun h => h (hg.dataMem p cv hp))
      simpa [Function.update_of_ne hne] using hg.tblData p b cv hp
    tblOut := fun m cv hm => by
      rcases q with ⟨qa, qcv, blk⟩
      dsimp only at hfresh
      have hne : (a, (cv, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) ≠
          (qa, (qcv, blk)) := fun he => by
        cases he
        exact hfresh.elim (fun h => h rfl) (fun h => h (hg.dataMem m.val cv hm))
      simpa [Function.update_of_ne hne] using hg.tblOut m cv hm }

omit [DecidableEq Salt] [DecidableEq CV] [DecidableEq B] in
private theorem advTbl_none_of_notMem {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {cv' : CV} (hcv'a : cv' ∉ s.advCVs)
    (blk : MDBlock B L) : s.advTbl (a, (cv', blk)) = none := by
  cases ha : s.advTbl (a, (cv', blk)) with
  | none => rfl
  | some _ =>
    exact absurd (hg.advAvoid _ (by
      rw [ha]
      rfl) rfl) hcv'a

private theorem good_pref_tblData {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {p : List B} {b : B} {cv cv' : CV}
    (hp : s.dataTbl p = some cv) (hpn : s.dataTbl (p ++ [b]) = none)
    (hcv's : cv' ∉ s.seen) (hcv'a : cv' ∉ s.advCVs) (p₀ : List B) (b₀ : B) (c₀ : CV)
    (h₀ : Function.update s.dataTbl (p ++ [b]) (some cv') p₀ = some c₀) :
    Function.update r.tbl (a, (cv, .data b)) (some cv') (a, (c₀, .data b₀)) =
      Function.update s.dataTbl (p ++ [b]) (some cv') (p₀ ++ [b₀]) := by
  by_cases he : p₀ = p ++ [b]
  · subst he
    simp only [Function.update_self, Option.some.injEq] at h₀
    subst h₀
    have hne : (a, (cv', @MDBlock.data B L b₀)) ≠ (a, (cv, .data b)) := by
      rintro ⟨⟩
      exact hcv's (hg.dataMem p cv hp)
    have hpn2 : s.dataTbl ((p ++ [b]) ++ [b₀]) = none := by
      cases h2 : s.dataTbl ((p ++ [b]) ++ [b₀]) with
      | none => rfl
      | some _ =>
        have h2s : (s.dataTbl ((p ++ [b]) ++ [b₀])).isSome = true := by
          rw [h2]
          rfl
        exact absurd (hg.dataPrefix (p ++ [b]) b₀ h2s) (by simp [hpn])
    have hne2 : (p ++ [b]) ++ [b₀] ≠ p ++ [b] := fun e => by
      simpa using congrArg List.length e
    rw [Function.update_of_ne hne, hg.tblAgree _ (Or.inr hcv's),
      advTbl_none_of_notMem hg hcv'a (.data b₀), Function.update_of_ne hne2, hpn2]
  · have hp₀ : s.dataTbl p₀ = some c₀ := by simpa [Function.update_of_ne he] using h₀
    by_cases hpb : p₀ = p ∧ b₀ = b
    · obtain ⟨rfl, rfl⟩ := hpb
      cases Option.some.inj (hp₀.symm.trans hp)
      simp
    · have hne : (a, (c₀, @MDBlock.data B L b₀)) ≠ (a, (cv, .data b)) := by
        rintro ⟨⟩
        exact hpb ⟨hg.dataInj p₀ p cv hp₀ hp, rfl⟩
      have hne2 : p₀ ++ [b₀] ≠ p ++ [b] := fun e =>
        hpb ⟨List.append_inj_left' e rfl, by simpa using List.append_inj_right' e rfl⟩
      rw [Function.update_of_ne hne, Function.update_of_ne hne2, hg.tblData p₀ b₀ c₀ hp₀]

private theorem good_pref_tblOut {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {p : List B} {b : B} {cv cv' : CV}
    (hpn : s.dataTbl (p ++ [b]) = none) (hcv's : cv' ∉ s.seen) (hcv'a : cv' ∉ s.advCVs)
    (m : MDMsg B L) (c₀ : CV)
    (h₀ : Function.update s.dataTbl (p ++ [b]) (some cv') m.val = some c₀) :
    Function.update r.tbl (a, (cv, .data b)) (some cv')
        (a, (c₀, .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) = s.outTbl m := by
  have hne (c : CV) : (a, (c, MDBlock.len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) ≠
      (a, (cv, .data b)) := by simp
  by_cases he : m.val = p ++ [b]
  · rw [he] at h₀
    simp only [Function.update_self, Option.some.injEq] at h₀
    subst h₀
    have hom : s.outTbl m = none := by
      cases ho : s.outTbl m with
      | none => rfl
      | some _ => exact absurd (hg.outDom m (by simp [ho])) (by simp [he, hpn])
    rw [Function.update_of_ne (hne cv'), hg.tblAgree _ (Or.inr hcv's),
      advTbl_none_of_notMem hg hcv'a _, hom]
  · rw [Function.update_of_ne (hne c₀),
      hg.tblOut m c₀ (by simpa [Function.update_of_ne he] using h₀)]

omit [DecidableEq Salt] [DecidableEq CV] in
private theorem good_pref_dataInj {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {p : List B} {b : B} {cv' : CV}
    (hcv's : cv' ∉ s.seen) (p₁ p₂ : List B) (c₀ : CV)
    (h₁ : Function.update s.dataTbl (p ++ [b]) (some cv') p₁ = some c₀)
    (h₂ : Function.update s.dataTbl (p ++ [b]) (some cv') p₂ = some c₀) : p₁ = p₂ := by
  by_cases h1 : p₁ = p ++ [b] <;> by_cases h2 : p₂ = p ++ [b]
  · exact h1.trans h2.symm
  · subst h1
    exact absurd ((Option.some.inj (by simpa using h₁)) ▸
      hg.dataMem p₂ c₀ (by simpa [Function.update_of_ne h2] using h₂)) hcv's
  · subst h2
    exact absurd ((Option.some.inj (by simpa using h₂)) ▸
      hg.dataMem p₁ c₀ (by simpa [Function.update_of_ne h1] using h₁)) hcv's
  · exact hg.dataInj p₁ p₂ c₀ (by simpa [Function.update_of_ne h1] using h₁)
      (by simpa [Function.update_of_ne h2] using h₂)

omit [DecidableEq Salt] [DecidableEq CV] in
private theorem good_pref_dataPrefix {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {p : List B} {b : B} {cv cv' : CV}
    (hp : s.dataTbl p = some cv) (p₀ : List B) (b₀ : B)
    (h : (Function.update s.dataTbl (p ++ [b]) (some cv') (p₀ ++ [b₀])).isSome) :
    (Function.update s.dataTbl (p ++ [b]) (some cv') p₀).isSome := by
  by_cases he : p₀ ++ [b₀] = p ++ [b]
  · have hp₀ : p₀ = p := List.append_inj_left' he rfl
    subst hp₀
    simp [hp]
  · have ho := hg.dataPrefix p₀ b₀ (by simpa [Function.update_of_ne he] using h)
    by_cases hp₀ : p₀ = p ++ [b] <;> simp_all

/-- Preserves `Good` when extending the cached prefix table with a fresh chaining value. -/
public theorem good_pref_step {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {p : List B} {b : B} {cv cv' : CV}
    (hp : s.dataTbl p = some cv) (hpn : s.dataTbl (p ++ [b]) = none)
    (hcv's : cv' ∉ s.seen) (hcv'a : cv' ∉ s.advCVs) :
    Good a k
      { r with
        tbl := Function.update r.tbl (a, (cv, .data b)) (some cv')
        dataTbl := Function.update r.dataTbl (p ++ [b]) (some cv')
        seen := cv' :: r.seen }
      { s with
        dataTbl := Function.update s.dataTbl (p ++ [b]) (some cv')
        seen := cv' :: s.seen } :=
  { rbad := hg.rbad, sbad := hg.sbad, outEq := hg.outEq
    dataEq := by simp [hg.dataEq], seenEq := by simp [hg.seenEq], advEq := hg.advEq
    rootEq := by
      simpa [Function.update_of_ne (by simp : ([] : List B) ≠ p ++ [b])] using hg.rootEq
    nodup := List.nodup_cons.mpr ⟨hcv's, hg.nodup⟩
    dataMem := fun p₀ c₀ h => by
      by_cases he : p₀ = p ++ [b]
      · subst he
        exact List.mem_cons.mpr (Or.inl (Option.some.inj (by simpa using h)).symm)
      · exact List.mem_cons_of_mem _
          (hg.dataMem p₀ c₀ (by simpa [Function.update_of_ne he] using h))
    dataInj := good_pref_dataInj hg hcv's
    dataPrefix := good_pref_dataPrefix hg hp
    outDom := fun m hm => by
      have ho := hg.outDom m hm
      by_cases hm' : m.val = p ++ [b] <;> simp_all
    tblAgree := fun q hq => by
      have hne : q ≠ (a, (cv, .data b)) := by
        rintro rfl
        exact hq.elim (fun h => h rfl) (fun h => h (List.mem_cons_of_mem _ (hg.dataMem p cv hp)))
      dsimp only
      rw [Function.update_of_ne hne]
      exact hg.tblAgree q (by
        rcases q with ⟨qa, qcv, blk⟩
        exact hq.elim Or.inl fun hn => Or.inr fun hm => hn (List.mem_cons_of_mem _ hm))
    advAvoid := hg.advAvoid
    disjoint := fun c hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hcv'a) (hg.disjoint c)
    tblData := good_pref_tblData hg hp hpn hcv's hcv'a
    tblOut := good_pref_tblOut hg hpn hcv's hcv'a }

/-- Preserves `Good` when recording a length-block finalization output. -/
public theorem good_out_update {a : Salt} {k : CV} {r : RealSt Salt CV B L}
    {s : IdealSt Salt CV B L} (hg : Good a k r s) {m : MDMsg B L} {cv y : CV}
    (hm : s.dataTbl m.val = some cv) :
    Good a k
      { r with
        tbl := Function.update r.tbl
          (a, (cv, .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩)) (some y)
        outTbl := Function.update r.outTbl m (some y) }
      { s with outTbl := Function.update s.outTbl m (some y) } :=
  let blk : MDBlock B L := .len ⟨m.val.length, Nat.lt_succ_of_le m.property⟩
  { rbad := hg.rbad, sbad := hg.sbad, outEq := by simp [hg.outEq]
    dataEq := hg.dataEq, seenEq := hg.seenEq, advEq := hg.advEq, rootEq := hg.rootEq
    nodup := hg.nodup, dataMem := hg.dataMem, dataInj := hg.dataInj, dataPrefix := hg.dataPrefix
    outDom := fun m₀ h => by
      by_cases he : m₀ = m
      · subst he
        simp [hm]
      · exact hg.outDom m₀ (by simpa [Function.update_of_ne he] using h)
    tblAgree := fun q hq => by
      have hne : q ≠ (a, (cv, blk)) := fun e => by
        subst e
        exact hq.elim (fun h => h rfl) (fun h => h (hg.dataMem m.val cv hm))
      dsimp only
      rw [Function.update_of_ne hne, hg.tblAgree q hq]
    advAvoid := hg.advAvoid, disjoint := hg.disjoint
    tblData := fun p b c₀ hp => by
      have hne : (a, (c₀, MDBlock.data b)) ≠ (a, (cv, blk)) := fun e => by
        simp [blk] at e
      dsimp only
      rw [Function.update_of_ne hne, hg.tblData p b c₀ hp]
    tblOut := fun m₀ c₀ h₀ => by
      by_cases he : m₀ = m
      · subst he
        have hc : c₀ = cv := Option.some.inj (h₀.symm.trans hm)
        subst hc
        simp
      · have hne : (a, (c₀, MDBlock.len ⟨m₀.val.length, Nat.lt_succ_of_le m₀.property⟩)) ≠
            (a, (cv, blk)) := fun e =>
          he (Subtype.ext (hg.dataInj m₀.val m.val c₀ h₀ ((Prod.mk.inj (Prod.mk.inj e).2).1 ▸ hm)))
        dsimp only
        rw [Function.update_of_ne hne, Function.update_of_ne he, hg.tblOut m₀ c₀ h₀] }

/-- Initial lazy real state seeded from a `BitFixingOracle` `O`, salt `a`, and secret IV `k`. -/
@[expose] public def initReal {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) : RealSt Salt CV B L :=
  { tbl := oracleToOpt O, outTbl := fun _ => none
    dataTbl := Function.update (fun _ => none) [] (some k)
    seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }

/-- Initial coupled ideal state seeded from `O`, salt `a`, and secret IV `k`. -/
@[expose] public def initIdeal {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) : IdealSt Salt CV B L :=
  { advTbl := oracleToOpt O, outTbl := fun _ => none
    dataTbl := Function.update (fun _ => none) [] (some k)
    seen := [k], advCVs := fixedCVs O a, bad := decide (k ∈ fixedCVs O a) }

/-- `initReal` and `initIdeal` satisfy `Good` whenever the secret IV `k` avoids `fixedCVs O a`. -/
public theorem initGood {P : ℕ} (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (a : Salt) (k : CV) (hk : k ∉ fixedCVs O a) :
    Good a k (initReal O a k) (initIdeal O a k) := by
  have hnone (blk : MDBlock B L) : oracleToOpt O (a, (k, blk)) = none := by
    simp only [oracleToOpt]
    split_ifs with hf
    · have hm : k ∈ fixedCVs O a :=
        Finset.mem_image.mpr ⟨(a, (k, blk)), Finset.mem_filter.mpr ⟨hf, rfl⟩, rfl⟩
      exact absurd hm hk
    · rfl
  refine
    { rbad := decide_eq_false hk, sbad := decide_eq_false hk, outEq := rfl, dataEq := rfl
      seenEq := rfl, advEq := rfl, rootEq := by simp [initIdeal], nodup := List.nodup_singleton k
      dataMem := fun p _ h => by by_cases hp : p = [] <;> simp_all [initIdeal]
      dataInj := fun p₁ p₂ _ _ _ => by
        by_cases h1 : p₁ = [] <;> by_cases h2 : p₂ = [] <;> simp_all [initIdeal]
      dataPrefix := fun _ _ h => by simp [initIdeal] at h
      outDom := fun _ h => by simp [initIdeal] at h
      tblAgree := fun _ _ => rfl, disjoint := fun _ hc => (List.mem_singleton.mp hc) ▸ hk
      advAvoid := fun q hq hqa => by
        simp only [initIdeal, oracleToOpt] at hq
        split_ifs at hq with hf
        · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hf, hqa⟩, rfl⟩
        · simp at hq
      tblData := fun p _ _ hp => by by_cases h0 : p = [] <;> simp_all [initReal, initIdeal]
      tblOut := fun m _ hm => by
        by_cases h0 : m.val = []
        · rw [h0] at hm
          exact (Option.some.inj (by simpa [initIdeal] using hm)) ▸ hnone _
        · simp_all [initIdeal] }

end CouplingInv

end Cslib.Crypto.AIROM.SaltedMD
