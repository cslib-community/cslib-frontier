/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.SemEquiv
public import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.AVL
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Width-Uniform Realization Contracts and `Memory.Prog` Bridge for `CostedIR`

Defines the width-uniform Word-RAM realization contracts consumed by whole-expression `CostedIR`
compilation (`UniformOpsRealization`, `MapOpsRealization`), the structural AVL map-validity
invariant (`ValMapValid`) aligning compiled map representations with `MapAVL.Valid` and
`MapAVL.Rep` (`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/AVL.lean`), deterministic
`.rand`-stripping (`stripRandCode`), and the `Memory.Prog` / `by realize` bridge
(`UniformOpsRealization.ofRealizes`, `UniformOpsRealization.ofRealizesExact`).

## Main definitions

- `stripRandCode`: deterministic `.rand`-stripping transform on structured `Code`.
- `ListMapValid`, `ValMapValid`: structural `MapAVL.Valid` / `MapAVL.Rep` invariant lifted across
  represented `CostedIR` values, vacuous on `Ty.mapFree` types and preserved by `PrefixFrame`.
- `UniformOpsRealization`, `UniformOpsRealization.ofOpsRealization`,
  `UniformOpsRealization.empty`, `UniformOpsRealization.rename`: width-uniform atomic-operation
  realizations sharing one fixed `Code .standard r` across all word widths.
- `MapOpsRealization`, `MapOpsRealization.empty`, `MapOpsRealization.rename`: width-uniform
  Word-RAM realization contract for persistent map lookup (`mGet`) and update (`mSet`) modulo
  `SemEquiv` and preserving `ValMapValid`.

## Main results

- `fits_of_bitLength_le`: `RAM.bitLength n ≤ w → Fits w n`.
- `stripRandCode_isRandFree`, `stripRandCode_not_readsWidth`, `stripRandCode_preserves`,
  `exec_stripRandCode`, `execWithin_stripRandCode`: invariants and transfer for `stripRandCode`.
- `ListMapValid.frame`, `ValMapValid.of_mapFree`, `ValMapValid.frame`, `ValMapValid.mEmpty`,
  `ValMapValid.allocWords_some`, `ValMapValid.allocWords_pair`, `ValMapValid.allocSum_inl`,
  `ValMapValid.allocSum_inr`, `ValMapValid.allocCons`, `ValMapValid.load_offset1`:
  frame preservation, map-free triviality, empty-map validity, and constructor/destructor
  execution certificates preserving `ValMapValid`.
- `UniformOpsRealization.ofRealizes`, `UniformOpsRealization.ofRealizesExact`: lift finite
  families of `WordRAM.Realization.Realizes .standard` / `.exact` certificates (such as routines
  synthesized by `by realize`) directly into `UniformOpsRealization`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## 1. Bit-Width Conversion and Deterministic `.rand`-Stripping -/

/-- Any natural number whose `RAM.bitLength` fits within `w` bits satisfies `Fits w`. -/
theorem fits_of_bitLength_le {w n : ℕ} (h : RAM.bitLength n ≤ w) : Fits w n := by
  rcases eq_or_ne n 0 with rfl | _
  · exact fits_zero w
  · simp only [RAM.bitLength] at h
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) n) (Nat.pow_le_pow_right (by omega) h)

/-- Replace unreachable `.rand` nodes in structured `Code` with `.skip`, preserving deterministic
`ExecWithin`, register preservation, and width-blindness. -/
@[expose] def stripRandCode {B : Basis} {r : ℕ} : Code B r → Code B r
  | .skip => .skip
  | .op o => .op o
  | .rand _ _ => .skip
  | .seq c₁ c₂ => .seq (stripRandCode c₁) (stripRandCode c₂)
  | .branch cond c₁ c₂ => .branch cond (stripRandCode c₁) (stripRandCode c₂)
  | .loop cond body => .loop cond (stripRandCode body)
  | .loopUntil cond body => .loopUntil cond (stripRandCode body)

/-- `stripRandCode c` contains no `.rand` instructions. -/
theorem stripRandCode_isRandFree {B : Basis} {r : ℕ} (c : Code B r) :
    (stripRandCode c).IsRandFree := by
  induction c using Code.induct with
  | skip | op | rand => trivial
  | seq _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih

/-- `stripRandCode` preserves width-blindness (`¬Code.ReadsWidth`). -/
theorem stripRandCode_not_readsWidth {B : Basis} {r : ℕ} {c : Code B r} (h : ¬c.ReadsWidth) :
    ¬(stripRandCode c).ReadsWidth := by
  induction c using Code.induct with
  | skip | rand => simp [stripRandCode, Code.ReadsWidth]
  | op _ => simpa [stripRandCode, Code.ReadsWidth] using h
  | seq _ _ ih1 ih2 =>
    simp only [stripRandCode, Code.ReadsWidth, not_or] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 =>
    simp only [stripRandCode, Code.ReadsWidth, not_or] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [stripRandCode, Code.ReadsWidth] at h ⊢
    exact ih h

/-- `stripRandCode` preserves every register preserved by `c`. -/
theorem stripRandCode_preserves {B : Basis} {r : ℕ} {c : Code B r} {j : Fin r}
    (h : c.Preserves j) : (stripRandCode c).Preserves j := by
  induction c using Code.induct with
  | skip | rand => trivial
  | op _ => exact h
  | seq _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-- Deterministic `Exec` transfers verbatim to `stripRandCode c`. -/
theorem exec_stripRandCode {B : Basis} {r w n : ℕ} {c : Code B r} {x y : Data r}
    (h : Exec w c x y n) : Exec w (stripRandCode c) x y n := by
  induction h with
  | skip => exact .skip
  | op ho => exact Exec.op ho
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_exit hc => exact .loopUntil_exit hc
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl

/-- Deterministic `ExecWithin` transfers verbatim to `stripRandCode c`. -/
theorem execWithin_stripRandCode {B : Basis} {r w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) : ExecWithin w (stripRandCode c) x y T :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn, exec_stripRandCode he⟩

/-! ## 2. Structural AVL Map-Validity Invariant (`ListMapValid`, `ValMapValid`) -/

/-- Lift an element-pointer predicate `P` along the 3-word `[head, tail, length]` cons chain of a
represented list in `mem`. -/
@[expose] def ListMapValid {α : Type} (mem : ℕ → ℕ) (P : α → ℕ → Prop) : List α → ℕ → Prop
  | [], _ => True
  | a :: xs, ptr => P a (mem ptr) ∧ ListMapValid mem P xs (mem (ptr + 1))

/-- If `P` holds everywhere, `ListMapValid` holds for every list and pointer. -/
theorem ListMapValid.of_forall {α : Type} {mem : ℕ → ℕ} {P : α → ℕ → Prop}
    (hP : ∀ a p, P a p) : ∀ (xs : List α) (ptr : ℕ), ListMapValid mem P xs ptr
  | [], _ => trivial
  | _ :: xs, _ => ⟨hP _ _, ListMapValid.of_forall hP xs _⟩

/-- `ListMapValid` is preserved across append-only prefix frames and monotone element predicates on
any `ListRep`-represented list. -/
theorem ListMapValid.frame {α : Type} {w hp hp' : ℕ} {mem mem' : ℕ → ℕ}
    {R : α → ℕ → Prop} {P P' : α → ℕ → Prop}
    (hext : PrefixFrame hp hp hp' mem mem')
    (hP : ∀ a p, R a p → P a p → P' a p) :
    ∀ {xs : List α} {ptr : ℕ},
      ListRep w hp mem R xs ptr → ListMapValid mem P xs ptr → ListMapValid mem' P' xs ptr
  | _, _, .nil, _ => trivial
  | _, ptr, .cons (hdW := hdW) (tlPtr := tlPtr) _ hbound _ _ hcell hhd htl, ⟨ha, hxs⟩ => by
    have ⟨_, _, hmem⟩ := hext
    have hm0 : mem' ptr = mem ptr := hmem ptr (by omega)
    have hm1 : mem' (ptr + 1) = mem (ptr + 1) := hmem (ptr + 1) (by omega)
    have h0 : mem ptr = hdW := by simpa [Block.Realizes, Block.read] using hcell 0
    have h1 : mem (ptr + 1) = tlPtr := by simpa [Block.Realizes, Block.read] using hcell 1
    exact ⟨by rw [hm0]; exact hP _ _ (h0 ▸ hhd) ha,
      by rw [hm1]; exact ListMapValid.frame hext hP (h1 ▸ htl) hxs⟩

/-- Structural `MapAVL.Valid` / `MapAVL.Rep` invariant for represented `CostedIR` values under
registered key comparators `keyOrd`. Vacuous on all `Ty.mapFree` types (`ValMapValid.of_mapFree`);
at `.map cap k v`, asserts that `ptr` represents a balanced, BST-ordered `MapAVL` within `cap`
whose in-order traversal is `l`, matching
`CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/Get.lean` (`mGet_execWithin`) and
balanced persistent `mSet` realizations. -/
@[expose] def ValMapValid {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (keyOrd : (k : Ty B) → Option (MapKeyOrd O k))
    {w : ℕ} (BRep : BaseRepr S w) (hp : ℕ) (mem : ℕ → ℕ) :
    (t : Ty B) → t.denote S → ℕ → Prop
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => True
  | .opt _, none, _ => True
  | .opt t, some a, ptr => ValMapValid OI keyOrd BRep hp mem t a (mem ptr)
  | .prod t u, (a, b), ptr =>
      ValMapValid OI keyOrd BRep hp mem t a (mem ptr) ∧
      ValMapValid OI keyOrd BRep hp mem u b (mem (ptr + 1))
  | .sum t _, .inl a, ptr => ValMapValid OI keyOrd BRep hp mem t a (mem (ptr + 1))
  | .sum _ u, .inr b, ptr => ValMapValid OI keyOrd BRep hp mem u b (mem (ptr + 1))
  | .list t, xs, ptr => ListMapValid mem (ValMapValid OI keyOrd BRep hp mem t) xs ptr
  | .map cap k v, l, ptr =>
      ∃ ko, keyOrd k = some ko ∧
        ∃ t : MapAVL (k.denote S) (v.denote S),
          MapAVL.Valid OI ko.ltE t ∧ t.numNodes ≤ cap ∧
          MapAVL.Rep w hp mem (ValRep BRep hp mem k) (ValRep BRep hp mem v) t ptr ∧
          MapAVL.toList t = l

/-- Every value of a map-free type automatically satisfies `ValMapValid`. -/
theorem ValMapValid.of_mapFree {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w : ℕ} {BRep : BaseRepr S w} {hp : ℕ} {mem : ℕ → ℕ} :
    ∀ {t : Ty B}, t.mapFree = true → ∀ (x : t.denote S) (ptr : ℕ),
      ValMapValid OI keyOrd BRep hp mem t x ptr
  | .base _, _, _, _ | .unit, _, (), _ | .bool, _, _, _ | .nat, _, _, _ => trivial
  | .opt _, _, none, _ => trivial
  | .opt t, hmf, some a, ptr => by
    simp only [Ty.mapFree] at hmf
    exact ValMapValid.of_mapFree hmf a (mem ptr)
  | .prod t u, hmf, (a, b), ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ⟨ValMapValid.of_mapFree hmf.1 a (mem ptr), ValMapValid.of_mapFree hmf.2 b (mem (ptr + 1))⟩
  | .sum t u, hmf, .inl a, ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValMapValid.of_mapFree hmf.1 a (mem (ptr + 1))
  | .sum t u, hmf, .inr b, ptr => by
    simp only [Ty.mapFree, Bool.and_eq_true] at hmf
    exact ValMapValid.of_mapFree hmf.2 b (mem (ptr + 1))
  | .list t, hmf, xs, ptr => by
    simp only [Ty.mapFree] at hmf
    exact ListMapValid.of_forall (ValMapValid.of_mapFree hmf) xs ptr
  | .map _ _ _, hmf, _, _ => by simp [Ty.mapFree] at hmf

/-- `ValMapValid` is preserved across append-only prefix frames on `ValRep`-represented values. -/
theorem ValMapValid.frame {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w hp hp' : ℕ} {mem mem' : ℕ → ℕ} {BRep : BaseRepr S w}
    (hext : PrefixFrame hp hp hp' mem mem') :
    ∀ {t : Ty B} {x : t.denote S} {ptr : ℕ},
      ValRep BRep hp mem t x ptr →
      ValMapValid OI keyOrd BRep hp mem t x ptr →
      ValMapValid OI keyOrd BRep hp' mem' t x ptr
  | .base _, _, _, _, _ | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ => trivial
  | .opt _, none, _, _, _ => trivial
  | .opt t, some a, ptr, hrep, hval => by
    have ⟨_, _, hmem⟩ := hext
    obtain ⟨_, hb, _, aW, hcell, ha⟩ := hrep
    have hm0 : mem' ptr = mem ptr := hmem ptr (by omega)
    have h0 : mem ptr = aW := by simpa [Block.Realizes, Block.read] using hcell 0
    dsimp only [ValMapValid] at hval ⊢
    rw [hm0]; exact ValMapValid.frame hext (h0 ▸ ha) hval
  | .prod t u, (a, b), ptr, hrep, ⟨hva, hvb⟩ => by
    have ⟨_, _, hmem⟩ := hext
    obtain ⟨_, hb, _, aW, bW, hcell, ha, hbr⟩ := hrep
    have hm0 : mem' ptr = mem ptr := hmem ptr (by omega)
    have hm1 : mem' (ptr + 1) = mem (ptr + 1) := hmem (ptr + 1) (by omega)
    have h0 : mem ptr = aW := by simpa [Block.Realizes, Block.read] using hcell 0
    have h1 : mem (ptr + 1) = bW := by simpa [Block.Realizes, Block.read] using hcell 1
    dsimp only [ValMapValid]
    exact ⟨by rw [hm0]; exact ValMapValid.frame hext (h0 ▸ ha) hva,
      by rw [hm1]; exact ValMapValid.frame hext (h1 ▸ hbr) hvb⟩
  | .sum t _, .inl a, ptr, hrep, hval => by
    have ⟨_, _, hmem⟩ := hext
    obtain ⟨_, hb, _, aW, hcell, ha⟩ := hrep
    have hm1 : mem' (ptr + 1) = mem (ptr + 1) := hmem (ptr + 1) (by omega)
    have h1 : mem (ptr + 1) = aW := by simpa [Block.Realizes, Block.read] using hcell 1
    dsimp only [ValMapValid] at hval ⊢
    rw [hm1]; exact ValMapValid.frame hext (h1 ▸ ha) hval
  | .sum _ u, .inr b, ptr, hrep, hval => by
    have ⟨_, _, hmem⟩ := hext
    obtain ⟨_, hb, _, bW, hcell, hbr⟩ := hrep
    have hm1 : mem' (ptr + 1) = mem (ptr + 1) := hmem (ptr + 1) (by omega)
    have h1 : mem (ptr + 1) = bW := by simpa [Block.Realizes, Block.read] using hcell 1
    dsimp only [ValMapValid] at hval ⊢
    rw [hm1]; exact ValMapValid.frame hext (h1 ▸ hbr) hval
  | .list t, xs, ptr, hrep, hval =>
    ListMapValid.frame hext (fun _ _ h => ValMapValid.frame hext h) hrep hval
  | .map _ _ _, _, _, _, ⟨ko, hko, t, hvt, hcap, htRep, hlist⟩ =>
    ⟨ko, hko, t, hvt, hcap,
      htRep.frame hext (fun _ _ => ValRep.frame hext) (fun _ _ => ValRep.frame hext), hlist⟩

/-- The empty map `[]` represented at `0` satisfies `ValMapValid` whenever `keyOrd k = some ko`. -/
theorem ValMapValid.mEmpty {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w : ℕ} {BRep : BaseRepr S w} {hp cap : ℕ} {mem : ℕ → ℕ} {k v : Ty B}
    {ko : MapKeyOrd O k} (hko : keyOrd k = some ko) :
    ValMapValid OI keyOrd BRep hp mem (.map cap k v) [] 0 :=
  ⟨ko, hko, .nil, ⟨trivial, trivial, trivial⟩, Nat.zero_le cap, .nil, rfl⟩

/-- Execute `readAt cursor dst ptr one` in `2` exact instructions, returning the exact word
`x.mem (x.regs ptr + 1)` in `dst` with unchanged memory and frame. -/
theorem ValMapValid.load_offset1 {r w : ℕ} (dst ptr cursor one : Fin r) (x : Data r)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs ptr + 1)) :
    ∃ y, Exec w (readAt cursor dst ptr one) x y 2 ∧
      y.mem = x.mem ∧
      y.regs dst = x.mem (x.regs ptr + 1) ∧
      ∀ j, j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  have hfit' : Fits w (x.regs ptr + x.regs one) := by simpa only [hone] using hfit
  refine ⟨(x.set cursor (x.regs ptr + x.regs one)).set dst (x.mem (x.regs ptr + x.regs one)),
    readAt_exec hfit', rfl, ?_, fun j hj_dst hj_cur => ?_⟩
  · simp only [Data.set_regs, Function.update_self, hone]
  · simp only [Data.set_regs, Function.update_of_ne hj_dst, Function.update_of_ne hj_cur]

/-- Allocate `some a` via `allocWords` in `5` exact instructions, preserving both `ValRep` and
`ValMapValid`. -/
theorem ValMapValid.allocWords_some {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t : Ty B} {a : t.denote S}
    (hp dst cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (hsrc_cur : src ≠ cursor) (hdst_cur : dst ≠ cursor)
    (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![src]) x y 5 ∧
      y.regs hp = x.regs hp + 1 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.opt t) (some a) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.opt t) (some a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![src] x hone_ne
      (fun i => by fin_cases i; exact hsrc_cur) hdst_cur hdst_one hdst_hp hhp_cur hone hfit
  have hcell' : (Block.mk (y.regs dst) 1).Realizes y.mem ![x.regs src] := fun i => by
    fin_cases i; exact hcell 0
  have h0 : y.mem (y.regs dst) = x.regs src := by
    simpa [Block.Realizes, Block.read] using hcell' 0
  exact ⟨y, hy, hyhp, hext,
    ⟨hydst ▸ hpos, by omega, hydst ▸ hfit.of_le (by omega), x.regs src, hcell',
      ValRep.frame hext ha⟩,
    by simpa only [ValMapValid, h0] using ValMapValid.frame hext ha hva, hyregs⟩

/-- Allocate `(a, b)` via `allocWords` in `7` exact instructions, preserving both `ValRep` and
`ValMapValid`. -/
theorem ValMapValid.allocWords_pair {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {a : t.denote S} {b : u.denote S}
    (hp dst cursor one srcA srcB : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (hA_cur : srcA ≠ cursor) (hB_cur : srcB ≠ cursor)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs srcA))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs srcB))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs srcA))
    (hvb : ValMapValid OI keyOrd BRep (x.regs hp) x.mem u b (x.regs srcB)) :
    ∃ y, Exec w (allocWords hp dst cursor one ![srcA, srcB]) x y 7 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.prod t u) (a, b) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.prod t u) (a, b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![srcA, srcB] x hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hone hfit
  have hcell' : (Block.mk (y.regs dst) 2).Realizes y.mem ![x.regs srcA, x.regs srcB] := fun i => by
    fin_cases i
    · exact hcell 0
    · exact hcell 1
  have h0 : y.mem (y.regs dst) = x.regs srcA := by
    simpa [Block.Realizes, Block.read] using hcell' 0
  have h1 : y.mem (y.regs dst + 1) = x.regs srcB := by
    simpa [Block.Realizes, Block.read] using hcell' 1
  exact ⟨y, hy, hyhp, hext,
    ⟨hydst ▸ hpos, by omega, hydst ▸ hfit.of_le (by omega), x.regs srcA, x.regs srcB, hcell',
      ValRep.frame hext ha, ValRep.frame hext hb⟩,
    ⟨by simpa only [h0] using ValMapValid.frame hext ha hva,
     by simpa only [h1] using ValMapValid.frame hext hb hvb⟩, hyregs⟩

/-- Allocate `Sum.inl a` via `allocSum false` in `8` exact instructions, preserving both `ValRep`
and `ValMapValid`. -/
theorem ValMapValid.allocSum_inl {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {a : t.denote S}
    (hp dst tag cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs src))
    (hva : ValMapValid OI keyOrd BRep (x.regs hp) x.mem t a (x.regs src)) :
    ∃ y, Exec w (allocSum false hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inl a) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.sum t u) (.inl a) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  set x₁ := x.set tag 0
  have he1 : Exec (B := .standard) w (.op (.const tag 0)) x x₁ 1 := Exec.const (fits_zero w)
  have hx₁hp : x₁.regs hp = x.regs hp := by simp [x₁, Function.update_of_ne htag_hp.symm]
  have hx₁one : x₁.regs one = 1 := by simp [x₁, Function.update_of_ne htag_one.symm, hone]
  have hx₁src : x₁.regs src = x.regs src := by simp [x₁, Function.update_of_ne htag_src.symm]
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![tag, src] x₁ hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hx₁one
      (hx₁hp ▸ hfit)
  have hcell' : (Block.mk (y.regs dst) 2).Realizes y.mem ![0, x.regs src] := by
    intro i; fin_cases i
    · simpa [x₁, Block.Realizes, Block.read] using hcell 0
    · simpa [hx₁src, Block.Realizes, Block.read] using hcell 1
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem := hx₁hp ▸ hext
  have h1 : y.mem (y.regs dst + 1) = x.regs src := by
    simpa [Block.Realizes, Block.read] using hcell' 1
  refine ⟨y, he1.seq hy, hyhp.trans (by rw [hx₁hp]), hext',
    ⟨hydst ▸ hx₁hp ▸ hpos, by omega, hydst ▸ hx₁hp ▸ hfit.of_le (by omega), x.regs src, hcell',
      ValRep.frame hext' ha⟩,
    by simpa only [ValMapValid, h1] using ValMapValid.frame hext' ha hva,
    fun j hj_hp hj_dst hj_tag hj_cur => ?_⟩
  rw [hyregs j hj_hp hj_dst hj_cur]; simp [x₁, Function.update_of_ne hj_tag]

/-- Allocate `Sum.inr b` via `allocSum true` in `8` exact instructions, preserving both `ValRep`
and `ValMapValid`. -/
theorem ValMapValid.allocSum_inr {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)}
    {w r : ℕ} {BRep : BaseRepr S w} {t u : Ty B} {b : u.denote S}
    (hp dst tag cursor one src : Fin r) (x : Data r) (hpos : 1 ≤ x.regs hp)
    (hone_ne : one ≠ cursor) (htag_cur : tag ≠ cursor) (hsrc_cur : src ≠ cursor)
    (htag_one : tag ≠ one) (htag_hp : tag ≠ hp) (htag_src : tag ≠ src)
    (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one) (hdst_hp : dst ≠ hp) (hhp_cur : hp ≠ cursor)
    (hone : x.regs one = 1) (hfit : Fits w (x.regs hp + 2))
    (hb : ValRep BRep (x.regs hp) x.mem u b (x.regs src))
    (hvb : ValMapValid OI keyOrd BRep (x.regs hp) x.mem u b (x.regs src)) :
    ∃ y, Exec w (allocSum true hp dst tag cursor one src) x y 8 ∧
      y.regs hp = x.regs hp + 2 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.sum t u) (.inr b) (y.regs dst) ∧
      ValMapValid OI keyOrd BRep (y.regs hp) y.mem (.sum t u) (.inr b) (y.regs dst) ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ tag → j ≠ cursor → y.regs j = x.regs j := by
  set x₁ := x.set tag 1
  have he1 : Exec (B := .standard) w (.op (.const tag 1)) x x₁ 1 :=
    Exec.const (hfit.of_le (by omega))
  have hx₁hp : x₁.regs hp = x.regs hp := by simp [x₁, Function.update_of_ne htag_hp.symm]
  have hx₁one : x₁.regs one = 1 := by simp [x₁, Function.update_of_ne htag_one.symm, hone]
  have hx₁src : x₁.regs src = x.regs src := by simp [x₁, Function.update_of_ne htag_src.symm]
  obtain ⟨y, hy, hydst, hyhp, -, hext, hcell, hyregs⟩ :=
    allocWords_exec hp dst cursor one ![tag, src] x₁ hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hx₁one
      (hx₁hp ▸ hfit)
  have hcell' : (Block.mk (y.regs dst) 2).Realizes y.mem ![1, x.regs src] := by
    intro i; fin_cases i
    · simpa [x₁, Block.Realizes, Block.read] using hcell 0
    · simpa [hx₁src, Block.Realizes, Block.read] using hcell 1
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem := hx₁hp ▸ hext
  have h1 : y.mem (y.regs dst + 1) = x.regs src := by
    simpa [Block.Realizes, Block.read] using hcell' 1
  refine ⟨y, he1.seq hy, hyhp.trans (by rw [hx₁hp]), hext',
    ⟨hydst ▸ hx₁hp ▸ hpos, by omega, hydst ▸ hx₁hp ▸ hfit.of_le (by omega), x.regs src, hcell',
      ValRep.frame hext' hb⟩,
    by simpa only [ValMapValid, h1] using ValMapValid.frame hext' hb hvb,
    fun j hj_hp hj_dst hj_tag hj_cur => ?_⟩
  rw [hyregs j hj_hp hj_dst hj_cur]; simp [x₁, Function.update_of_ne hj_tag]

/-- Execute `allocCons` within `15` instructions, exposing the allocated cell values `y.mem (y.regs
dst) = x.regs hd` and `y.mem (y.regs dst + 1) = x.regs tl` so any prefix-frame-monotone element
invariant (including `ListMapValid` / `ValMapValid`) is preserved across list consing. -/
theorem ValMapValid.allocCons {B : Type} {S : SortInterp B} {w r : ℕ} {BRep : BaseRepr S w}
    {t : Ty B} {a : t.denote S} {xs : List (t.denote S)}
    (hp dst len cursor zero one hd tl : Fin r) (x : Data r)
    (hpos : 1 ≤ x.regs hp) (hone_ne : one ≠ cursor) (hone_len : one ≠ len)
    (hhp_cur : hp ≠ cursor) (hhp_len : hp ≠ len) (hdst_cur : dst ≠ cursor) (hdst_one : dst ≠ one)
    (hdst_hp : dst ≠ hp) (hhd_cur : hd ≠ cursor) (hhd_len : hd ≠ len) (htl_cur : tl ≠ cursor)
    (htl_len : tl ≠ len) (hlen_cur : len ≠ cursor)
    (hzero : x.regs zero = 0) (hone : x.regs one = 1)
    (hfitHp : Fits w (x.regs hp + 3)) (hfitLen : Fits w (xs.length + 1))
    (ha : ValRep BRep (x.regs hp) x.mem t a (x.regs hd))
    (hxs : ValRep BRep (x.regs hp) x.mem (.list t) xs (x.regs tl)) :
    ∃ y, ExecWithin w (allocCons hp dst len cursor zero one hd tl) x y 15 ∧
      y.regs hp = x.regs hp + 3 ∧
      PrefixFrame (x.regs hp) (x.regs hp) (y.regs hp) x.mem y.mem ∧
      ValRep BRep (y.regs hp) y.mem (.list t) (a :: xs) (y.regs dst) ∧
      y.mem (y.regs dst) = x.regs hd ∧
      y.mem (y.regs dst + 1) = x.regs tl ∧
      ∀ j, j ≠ hp → j ≠ dst → j ≠ len → j ≠ cursor → y.regs j = x.regs j := by
  obtain ⟨y₁, hy₁, hy₁len, hy₁mem, hy₁regs⟩ :=
    ValRep.listLen_execWithin len tl cursor zero x htl_cur hzero (hfitHp.of_le (by omega)) hxs
  have hy₁one : y₁.regs one = 1 := by rw [hy₁regs one hone_len hone_ne, hone]
  have hadd : Fits w (BinOp.add.eval (y₁.regs len) (y₁.regs one)) := by
    simpa only [BinOp.eval, hy₁len, hy₁one] using hfitLen
  set y₂ := y₁.set len (BinOp.add.eval (y₁.regs len) (y₁.regs one))
  have hy₂hp : y₂.regs hp = x.regs hp := by
    simp [y₂, Function.update_of_ne hhp_len, hy₁regs hp hhp_len hhp_cur]
  have hy₂one : y₂.regs one = 1 := by simp [y₂, Function.update_of_ne hone_len, hy₁one]
  have hy₂hd : y₂.regs hd = x.regs hd := by
    simp [y₂, Function.update_of_ne hhd_len, hy₁regs hd hhd_len hhd_cur]
  have hy₂tl : y₂.regs tl = x.regs tl := by
    simp [y₂, Function.update_of_ne htl_len, hy₁regs tl htl_len htl_cur]
  have hy₂len : y₂.regs len = xs.length + 1 := by simp [y₂, BinOp.eval, hy₁len, hy₁one]
  obtain ⟨y₃, hy₃, hy₃dst, hy₃hp, -, hext, hcell, hy₃regs⟩ :=
    allocWords_exec hp dst cursor one ![hd, tl, len] y₂ hone_ne
      (fun i => by fin_cases i <;> assumption) hdst_cur hdst_one hdst_hp hhp_cur hy₂one
      (hy₂hp ▸ hfitHp)
  have hcell' : (Block.mk (y₃.regs dst) 3).Realizes y₃.mem
      ![x.regs hd, x.regs tl, xs.length + 1] := by
    intro i; fin_cases i
    · simpa [hy₂hd, Block.Realizes, Block.read] using hcell 0
    · simpa [hy₂tl, Block.Realizes, Block.read] using hcell 1
    · simpa [hy₂len, Block.Realizes, Block.read] using hcell 2
  have hext' : PrefixFrame (x.regs hp) (x.regs hp) (y₃.regs hp) x.mem y₃.mem := by
    simpa only [hy₂hp, y₂, Data.set_mem, hy₁mem] using hext
  refine ⟨y₃, hy₁.seq ((Exec.bin (f := .add) (d := len) hadd).within.seq hy₃.within),
    hy₃hp.trans (by rw [hy₂hp]), hext',
    .cons (by omega) (by omega) (by rw [hy₃dst, hy₂hp]; exact hfitHp.of_le (by omega)) hfitLen
      hcell' (ValRep.frame hext' ha) (ValRep.frame hext' hxs),
    by simpa [Block.Realizes, Block.read] using hcell' 0,
    by simpa [Block.Realizes, Block.read] using hcell' 1,
    fun j hj_hp hj_dst hj_len hj_cur => ?_⟩
  rw [hy₃regs j hj_hp hj_dst hj_cur]
  simp [y₂, Function.update_of_ne hj_len, hy₁regs j hj_len hj_cur]

/-! ## 3. Width-Uniform Atomic Operation Realization (`UniformOpsRealization`) -/

/-- Width-uniform Word-RAM realization of an atomic operation signature `O : OpSig B`: one fixed
`code : O.Op → Code .standard r`, one `timeFactor`, and one `spaceFactor` valid across every word
width `w` on `Data.Bounded w` states. This is the uniform contract consumed by `CostedIR`
compilation to flat Word-RAM programs and multi-tape Turing machines, and populated from
`WordRAM.Realization.Realizes` via `UniformOpsRealization.ofRealizes` /
`UniformOpsRealization.ofRealizesExact`. -/
structure UniformOpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) (r : ℕ) where
  /-- Register holding the input argument word. -/
  argReg : Fin r
  /-- Register receiving the output result word. -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Input registers `[argReg, hpReg, oneReg]` are pairwise distinct. -/
  inputRegs_nodup : List.Nodup [argReg, hpReg, oneReg]
  /-- Linear instruction-count multiplier per unit of `O.cost o + 1`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier per unit of `O.cost o + 1`. -/
  spaceFactor : ℕ
  /-- Fixed width-independent Word-RAM routine for each atomic operation tag. -/
  code : O.Op → Code .standard r
  /-- Every routine is deterministic (`rand`-free). -/
  isRandFree : ∀ o, (code o).IsRandFree
  /-- Every routine is independent of the physical word width `w`. -/
  not_readsWidth : ∀ o, ¬(code o).ReadsWidth
  /-- Execution certificate valid uniformly across all widths `w` on bounded data `x`. -/
  exec : ∀ (w : ℕ) (o : O.Op) (x : Data r) (a : (O.dom o).denote S) (W : ℕ),
    x.Bounded w →
    1 ≤ x.regs hpReg →
    x.regs oneReg = 1 →
    (O.dom o).Fits S W a →
    W + O.cost o ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (O.dom o) a (x.regs argReg) →
    Fits w (x.regs hpReg + spaceFactor * (O.cost o + 1)) →
    ∃ y,
      ExecWithin w (code o) x y (timeFactor * (O.cost o + 1)) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (O.cod o) (OI.eval o a) (y.regs resReg)

/-- Lift a width-uniform family of `OpsRealization`s sharing fixed code and linear factors into
`UniformOpsRealization`. -/
@[expose] def UniformOpsRealization.ofOpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} {r : ℕ}
    (argReg resReg hpReg oneReg : Fin r) (hnodup : List.Nodup [argReg, hpReg, oneReg])
    (timeFactor spaceFactor : ℕ)
    (code : O.Op → Code .standard r)
    (R : ∀ w, OpsRealization OI (BRep w) r)
    (harg : ∀ w, (R w).argReg = argReg) (hres : ∀ w, (R w).resReg = resReg)
    (hhp : ∀ w, (R w).hpReg = hpReg) (hone : ∀ w, (R w).oneReg = oneReg)
    (ht : ∀ w, (R w).timeFactor = timeFactor) (hs : ∀ w, (R w).spaceFactor = spaceFactor)
    (hc : ∀ w, (R w).code = code) : UniformOpsRealization OI BRep r where
  argReg := argReg
  resReg := resReg
  hpReg := hpReg
  oneReg := oneReg
  inputRegs_nodup := hnodup
  timeFactor := timeFactor
  spaceFactor := spaceFactor
  code := code
  isRandFree o := by rw [← hc 0]; exact (R 0).isRandFree o
  not_readsWidth o := by rw [← hc 0]; exact (R 0).not_readsWidth o
  exec w o x a W _ hpos honeW haFits hW haRep hSpace := by
    have h := (R w).exec o x a W (by rw [hhp w]; exact hpos) (by rw [hone w]; exact honeW)
      haFits hW (by rw [hhp w, harg w]; exact haRep)
      (by rw [hhp w, hs w]; exact hSpace)
    simpa only [hc w, ht w, hs w, hhp w, hres w] using h

/-- Trivial `UniformOpsRealization` for an empty atomic-operation signature (`IsEmpty O.Op`). -/
@[expose] def UniformOpsRealization.empty {B : Type} {S : SortInterp B}
    {O : OpSig B} (hE : IsEmpty O.Op) (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    UniformOpsRealization OI BRep 4 where
  argReg := 0
  resReg := 1
  hpReg := 2
  oneReg := 3
  inputRegs_nodup := by decide
  timeFactor := 1
  spaceFactor := 0
  code o := hE.elim o
  isRandFree o := hE.elim o
  not_readsWidth o := hE.elim o
  exec _ o := hE.elim o

/-- Embed a `UniformOpsRealization` into a larger register file along an injective map `f`. -/
@[expose] def UniformOpsRealization.rename {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w} {r r' : ℕ}
    (R : UniformOpsRealization OI BRep r) (f : Fin r → Fin r') (hf : f.Injective) :
    UniformOpsRealization OI BRep r' where
  argReg := f R.argReg
  resReg := f R.resReg
  hpReg := f R.hpReg
  oneReg := f R.oneReg
  inputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using R.inputRegs_nodup.map hf
  timeFactor := R.timeFactor
  spaceFactor := R.spaceFactor
  code o := (R.code o).rename f
  isRandFree o := by exact Code.isRandFree_rename f (R.isRandFree o)
  not_readsWidth o := by exact mt (Code.readsWidth_rename f (R.code o)).mp (R.not_readsWidth o)
  exec w o x a W hbdd hpos hone haFits hW haRep hSpace := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, hy, hext, hsp, hres⟩ :=
      R.exec w o (x.comap f) a W hbdd' hpos hone haFits hW haRep hSpace
    refine ⟨y.extend f x, hy.rename hf, ?_, ?_, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x R.hpReg (f R.hpReg) rfl,
        Data.extend_regs_of_eq hf y x R.resReg (f R.resReg) rfl, Data.extend_mem] using hres

/-- Lift a finite family of `WordRAM.Realization.Realizes .standard` certificates (for example,
`Memory.Prog` operations certified with `by realize`) into a width-uniform
`CostedIR.UniformOpsRealization` over one shared register file. -/
theorem UniformOpsRealization.ofRealizes {B : Type} {S : SortInterp B} {O : OpSig B}
    [Finite O.Op] (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (prog : O.Op → ℕ → Memory.Prog ℕ)
    (safe : O.Op → ℕ → ℕ → Memory.State → Prop)
    (work : O.Op → ℕ → Memory.State → ℕ)
    (costFactor spaceFactor : ℕ)
    (hreal : ∀ o, Realizes .standard (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)) (safe o) (work o))
    (hspec : ∀ (w : ℕ) (o : O.Op) (s : Memory.State) (ptr : ℕ) (a : (O.dom o).denote S) (W : ℕ),
      Memory.WellFormed w s →
      1 ≤ s.frontier →
      (O.dom o).Fits S W a →
      W + O.cost o ≤ w →
      ValRep (BRep w) s.frontier s.mem (O.dom o) a ptr →
      Fits w (s.frontier + spaceFactor * (O.cost o + 1)) →
      safe o w ptr s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog o ptr)) ∧
      memoryCost (prog o ptr) s + work o ptr s + 1 ≤ costFactor * (O.cost o + 1) ∧
      let s' := (Memory.spec w).clientState s (prog o ptr)
      let res := (Memory.spec w).clientResult s (prog o ptr)
      PrefixFrame s.frontier s.frontier s'.frontier s.mem s'.mem ∧
      s'.frontier ≤ s.frontier + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) s'.frontier s'.mem (O.cod o) (OI.eval o a) res) :
    ∃ r, Nonempty (UniformOpsRealization OI BRep r) := by
  classical
  have : Fintype O.Op := Fintype.ofFinite O.Op
  choose n C emit hEmit using hreal
  let nMax : ℕ := Finset.univ.sup n
  let cMax : ℕ := Finset.univ.sup C
  let r : ℕ := 5 + nMax
  let argR : Fin r := ⟨0, by omega⟩
  let hpR : Fin r := ⟨1, by omega⟩
  let oneR : Fin r := ⟨2, by omega⟩
  let resR : Fin r := ⟨3, by omega⟩
  let tmp (o : O.Op) : Fin (1 + n o + 1) → Fin r := fun j =>
    ⟨3 + j.val, by
      have hle : n o ≤ nMax := Finset.le_sup (f := n) (Finset.mem_univ o)
      have := j.isLt; omega⟩
  have htmpInj (o : O.Op) : Function.Injective (tmp o) := fun i j h => by
    have := congrArg Fin.val h; simp only [tmp] at this; exact Fin.ext (by omega)
  have hsrcTmp (o : O.Op) : ∀ i j, (![argR] : Fin 1 → Fin r) i ≠ tmp o j := fun i j h => by
    fin_cases i; have := congrArg Fin.val h; simp [argR, tmp] at this; omega
  have htmpHp (o : O.Op) : ∀ j, tmp o j ≠ hpR := fun j h => by
    have := congrArg Fin.val h; simp [hpR, tmp] at this; omega
  have hsrcHp : ∀ i, (![argR] : Fin 1 → Fin r) i ≠ hpR := fun i h => by
    fin_cases i; have := congrArg Fin.val h; simp [argR, hpR] at this
  refine ⟨r, ⟨{
    argReg := argR, resReg := resR, hpReg := hpR, oneReg := oneR
    inputRegs_nodup := by simp [argR, hpR, oneR, List.nodup_cons, Fin.ext_iff]
    timeFactor := cMax * costFactor, spaceFactor := spaceFactor
    code := fun o => stripRandCode (emit o hpR ![argR] (tmp o))
    isRandFree := fun o => stripRandCode_isRandFree _
    not_readsWidth := fun o =>
      stripRandCode_not_readsWidth (hEmit o hpR ![argR] (tmp o)
        (htmpInj o) (hsrcTmp o) (htmpHp o) hsrcHp).1
    exec := fun w o x a W hbdd hpos _ haFits hW haRep hSpace => by
      have hwf := wellFormed_memoryState (frontier := hpR) hbdd
      obtain ⟨hsafe, hvh, hcost, hext, hsp, hval⟩ :=
        hspec w o (memoryState hpR x) (x.regs argR) a W hwf hpos haFits hW haRep hSpace
      have hsrc : x.regs ∘ (![argR] : Fin 1 → Fin r) =
          WordEncoding.encode (α := ℕ) (x.regs argR) := by
        funext i; fin_cases i; rfl
      obtain ⟨y, hy, hmem, hres, -⟩ :=
        (hEmit o hpR ![argR] (tmp o) (htmpInj o) (hsrcTmp o) (htmpHp o) hsrcHp).2
          w (x.regs argR) x hbdd hsrc hsafe hvh
      have hC : C o ≤ cMax := Finset.le_sup (f := C) (Finset.mem_univ o)
      have htime : C o * (memoryCost (prog o (x.regs argR)) (memoryState hpR x) +
          work o (x.regs argR) (memoryState hpR x) + 1) ≤
          cMax * costFactor * (O.cost o + 1) := by
        calc _ ≤ cMax * (costFactor * (O.cost o + 1)) := Nat.mul_le_mul hC hcost
          _ = cMax * costFactor * (O.cost o + 1) := (Nat.mul_assoc ..).symm
      have hyHp : y.regs hpR = ((Memory.spec w).clientState (memoryState hpR x)
          (prog o (x.regs argR))).frontier := congrArg Memory.State.frontier hmem
      have hyMem : y.mem = ((Memory.spec w).clientState (memoryState hpR x)
          (prog o (x.regs argR))).mem := congrArg Memory.State.mem hmem
      have hyRes : y.regs resR = (Memory.spec w).clientResult (memoryState hpR x)
          (prog o (x.regs argR)) := by
        simpa [tmp, resR, WordEncoding.encode] using hres 0
      exact ⟨y, (execWithin_stripRandCode hy).mono htime, hyHp ▸ hyMem ▸ hext, hyHp ▸ hsp,
        hyHp ▸ hyMem ▸ hyRes ▸ hval⟩ }⟩⟩

/-- Lift a finite family of `Realizes .exact` certificates (as produced directly by `by realize`
on allocating `Memory.Prog` routines) into `CostedIR.UniformOpsRealization` via
`Realizes.mapSimulates Basis.Simulates.exactStandard`. -/
theorem UniformOpsRealization.ofRealizesExact {B : Type} {S : SortInterp B} {O : OpSig B}
    [Finite O.Op] (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (prog : O.Op → ℕ → Memory.Prog ℕ)
    (safe : O.Op → ℕ → ℕ → Memory.State → Prop)
    (work : O.Op → ℕ → Memory.State → ℕ)
    (costFactor spaceFactor : ℕ)
    (hreal : ∀ o, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ)) (safe o) (work o))
    (hspec : ∀ (w : ℕ) (o : O.Op) (s : Memory.State) (ptr : ℕ) (a : (O.dom o).denote S) (W : ℕ),
      Memory.WellFormed w s →
      1 ≤ s.frontier →
      (O.dom o).Fits S W a →
      W + O.cost o ≤ w →
      ValRep (BRep w) s.frontier s.mem (O.dom o) a ptr →
      Fits w (s.frontier + spaceFactor * (O.cost o + 1)) →
      safe o w ptr s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog o ptr)) ∧
      memoryCost (prog o ptr) s + work o ptr s + 1 ≤ costFactor * (O.cost o + 1) ∧
      let s' := (Memory.spec w).clientState s (prog o ptr)
      let res := (Memory.spec w).clientResult s (prog o ptr)
      PrefixFrame s.frontier s.frontier s'.frontier s.mem s'.mem ∧
      s'.frontier ≤ s.frontier + spaceFactor * (O.cost o + 1) ∧
      ValRep (BRep w) s'.frontier s'.mem (O.cod o) (OI.eval o a) res) :
    ∃ r, Nonempty (UniformOpsRealization OI BRep r) :=
  UniformOpsRealization.ofRealizes OI BRep prog safe work costFactor spaceFactor
    (fun o => (hreal o).mapSimulates .exactStandard) hspec

/-! ## 4. Width-Uniform Persistent Map Realization (`MapOpsRealization`) -/

/-- Width-uniform Word-RAM realization contract for persistent map lookup (`mGet`) and update
(`mSet`) under registered key comparators `keyOrd : (k : Ty B) → Option (MapKeyOrd O k)`
(`CslibFrontier/Computability/CostedIR/SemEquiv.lean`). Compiled lookup and update routines assume
map-free keys/values and `ValMapValid` (exposing `MapAVL.Valid` and `MapAVL.Rep` for persistent
AVL realizations such as `CslibFrontier/Computability/CostedIR/WordRAM/PersistentMap/Get.lean`),
respect `SemEquiv` and `WellFormedVal`, and execute within linear multiples of `mapGetOverhead` and
`mapSetOverhead`. -/
structure MapOpsRealization {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w)
    (keyOrd : (k : Ty B) → Option (MapKeyOrd O k)) (r : ℕ) where
  /-- Register holding the input map root pointer. -/
  mapReg : Fin r
  /-- Register holding the input key word. -/
  keyReg : Fin r
  /-- Register holding the input value word (for `mSet`). -/
  valReg : Fin r
  /-- Register receiving the output word (`Option v` for `mGet`, new map root for `mSet`). -/
  resReg : Fin r
  /-- Register holding the append-only arena frontier `hp`. -/
  hpReg : Fin r
  /-- Register holding constant `0`. -/
  zeroReg : Fin r
  /-- Register holding constant `1`. -/
  oneReg : Fin r
  /-- Input registers `[mapReg, keyReg, valReg, hpReg, zeroReg, oneReg]` are pairwise distinct. -/
  inputRegs_nodup : List.Nodup [mapReg, keyReg, valReg, hpReg, zeroReg, oneReg]
  /-- Linear instruction multiplier on `mapGetOverhead` / `mapSetOverhead`. -/
  timeFactor : ℕ
  /-- Linear arena-word multiplier on `mapGetOverhead` / `mapSetOverhead`. -/
  spaceFactor : ℕ
  /-- Compiled lookup routine for `.map cap k v` when `keyOrd k = some ord`. -/
  getCode : (cap : ℕ) → (k v : Ty B) → (ord : MapKeyOrd O k) →
    keyOrd k = some ord → Code .standard r
  /-- Compiled update routine for `.map cap k v` when `keyOrd k = some ord`. -/
  setCode : (cap : ℕ) → (k v : Ty B) → (ord : MapKeyOrd O k) →
    keyOrd k = some ord → Code .standard r
  /-- Lookup routines are deterministic (`rand`-free). -/
  get_isRandFree : ∀ cap k v ord h, (getCode cap k v ord h).IsRandFree
  /-- Update routines are deterministic (`rand`-free). -/
  set_isRandFree : ∀ cap k v ord h, (setCode cap k v ord h).IsRandFree
  /-- Lookup routines never read the physical word width `w`. -/
  get_not_readsWidth : ∀ cap k v ord h, ¬(getCode cap k v ord h).ReadsWidth
  /-- Update routines never read the physical word width `w`. -/
  set_not_readsWidth : ∀ cap k v ord h, ¬(setCode cap k v ord h).ReadsWidth
  /-- Lookup execution certificate up to `SemEquiv` on `ValMapValid` maps. -/
  get_exec : ∀ (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
      (x : Data r) (l : List (k.denote S × v.denote S)) (key : k.denote S) (W : ℕ),
    k.mapFree = true → v.mapFree = true →
    x.Bounded w → 1 ≤ x.regs hpReg → x.regs zeroReg = 0 → x.regs oneReg = 1 →
    WellFormedVal OI keyOrd (.map cap k v) l →
    (Ty.map cap k v).Fits S W l → k.Fits S W key →
    W + mapGetOverhead cap ord.eqE.cost ord.ltE.cost ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValMapValid OI keyOrd (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem k key (x.regs keyReg) →
    Fits w (x.regs hpReg + spaceFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost) →
    ∃ y res,
      ExecWithin w (getCode cap k v ord h) x y
        (timeFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * mapGetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.opt v) res ∧
      SemEquiv OI keyOrd (.opt v) res (mapLookup OI ord.eqE (l.take cap) key) ∧
      (Ty.opt v).Fits S (W + mapGetOverhead cap ord.eqE.cost ord.ltE.cost) res ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (.opt v) res (y.regs resReg)
  /-- Update execution certificate up to `SemEquiv`, preserving `ValMapValid`. -/
  set_exec : ∀ (w cap : ℕ) (k v : Ty B) (ord : MapKeyOrd O k) (h : keyOrd k = some ord)
      (x : Data r) (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S)
      (W : ℕ),
    k.mapFree = true → v.mapFree = true →
    x.Bounded w → 1 ≤ x.regs hpReg → x.regs zeroReg = 0 → x.regs oneReg = 1 →
    WellFormedVal OI keyOrd (.map cap k v) l →
    (Ty.map cap k v).Fits S W l → k.Fits S W key → v.Fits S W val →
    W + mapSetOverhead cap ord.eqE.cost ord.ltE.cost ≤ w →
    ValRep (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValMapValid OI keyOrd (BRep w) (x.regs hpReg) x.mem (.map cap k v) l (x.regs mapReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem k key (x.regs keyReg) →
    ValRep (BRep w) (x.regs hpReg) x.mem v val (x.regs valReg) →
    Fits w (x.regs hpReg + spaceFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost) →
    ∃ y res,
      ExecWithin w (setCode cap k v ord h) x y
        (timeFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost) ∧
      PrefixFrame (x.regs hpReg) (x.regs hpReg) (y.regs hpReg) x.mem y.mem ∧
      y.regs hpReg ≤ x.regs hpReg + spaceFactor * mapSetOverhead cap ord.eqE.cost ord.ltE.cost ∧
      WellFormedVal OI keyOrd (.map cap k v) res ∧
      SemEquiv OI keyOrd (.map cap k v) res (mSetVal OI cap ord.eqE l key val) ∧
      (Ty.map cap k v).Fits S (W + mapSetOverhead cap ord.eqE.cost ord.ltE.cost) res ∧
      ValRep (BRep w) (y.regs hpReg) y.mem (.map cap k v) res (y.regs resReg) ∧
      ValMapValid OI keyOrd (BRep w) (y.regs hpReg) y.mem (.map cap k v) res (y.regs resReg)

/-- Empty `MapOpsRealization` for comparator-free (`keyOrd := fun _ => none`) map-free programs. -/
@[expose] def MapOpsRealization.empty {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) (BRep : ∀ w, BaseRepr S w) :
    MapOpsRealization OI BRep (fun _ => none) 7 where
  mapReg := 0; keyReg := 1; valReg := 2; resReg := 3; hpReg := 4; zeroReg := 5; oneReg := 6
  inputRegs_nodup := by decide
  timeFactor := 1; spaceFactor := 0
  getCode _ _ _ _ h := absurd h (by simp)
  setCode _ _ _ _ h := absurd h (by simp)
  get_isRandFree _ _ _ _ h := absurd h (by simp)
  set_isRandFree _ _ _ _ h := absurd h (by simp)
  get_not_readsWidth _ _ _ _ h := absurd h (by simp)
  set_not_readsWidth _ _ _ _ h := absurd h (by simp)
  get_exec _ _ _ _ _ h := absurd h (by simp)
  set_exec _ _ _ _ _ h := absurd h (by simp)

/-- Embed a `MapOpsRealization` into a larger register file along an injective map `f`. -/
@[expose] def MapOpsRealization.rename {B : Type} {S : SortInterp B} {O : OpSig B}
    {OI : OpsInterp S O} {BRep : ∀ w, BaseRepr S w}
    {keyOrd : (k : Ty B) → Option (MapKeyOrd O k)} {r r' : ℕ}
    (M : MapOpsRealization OI BRep keyOrd r) (f : Fin r → Fin r') (hf : f.Injective) :
    MapOpsRealization OI BRep keyOrd r' where
  mapReg := f M.mapReg
  keyReg := f M.keyReg
  valReg := f M.valReg
  resReg := f M.resReg
  hpReg := f M.hpReg
  zeroReg := f M.zeroReg
  oneReg := f M.oneReg
  inputRegs_nodup := by
    simpa only [List.map_cons, List.map_nil] using M.inputRegs_nodup.map hf
  timeFactor := M.timeFactor
  spaceFactor := M.spaceFactor
  getCode cap k v ord h := (M.getCode cap k v ord h).rename f
  setCode cap k v ord h := (M.setCode cap k v ord h).rename f
  get_isRandFree cap k v ord h := by exact Code.isRandFree_rename f (M.get_isRandFree cap k v ord h)
  set_isRandFree cap k v ord h := by exact Code.isRandFree_rename f (M.set_isRandFree cap k v ord h)
  get_not_readsWidth cap k v ord h := by
    exact mt (Code.readsWidth_rename f (M.getCode cap k v ord h)).mp
      (M.get_not_readsWidth cap k v ord h)
  set_not_readsWidth cap k v ord h := by
    exact mt (Code.readsWidth_rename f (M.setCode cap k v ord h)).mp
      (M.set_not_readsWidth cap k v ord h)
  get_exec w cap k v ord h x l key W hkm hvm hbdd hpos hzero hone hwfL hlF hkF hW
      hlR hlV hkR hSp := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, res, hy, hext, hsp, hwfR, heqR, hfitR, hrepR⟩ :=
      M.get_exec w cap k v ord h (x.comap f) l key W hkm hvm hbdd' hpos hzero hone hwfL
        hlF hkF hW hlR hlV hkR hSp
    refine ⟨y.extend f x, res, hy.rename hf, ?_, ?_, hwfR, heqR, hfitR, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hrepR
  set_exec w cap k v ord h x l key val W hkm hvm hbdd hpos hzero hone hwfL hlF hkF hvF hW
      hlR hlV hkR hvR hSp := by
    have hbdd' : (x.comap f).Bounded w := ⟨fun i => hbdd.1 (f i), hbdd.2⟩
    obtain ⟨y, res, hy, hext, hsp, hwfR, heqR, hfitR, hrepR, hvalR⟩ :=
      M.set_exec w cap k v ord h (x.comap f) l key val W hkm hvm hbdd' hpos hzero hone hwfL
        hlF hkF hvF hW hlR hlV hkR hvR hSp
    refine ⟨y.extend f x, res, hy.rename hf, ?_, ?_, hwfR, heqR, hfitR, ?_, ?_⟩
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.extend_mem,
        Data.comap_regs, Data.comap_mem] using hext
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl, Data.comap_regs] using hsp
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hrepR
    · simpa only [Data.extend_regs_of_eq hf y x M.hpReg (f M.hpReg) rfl,
        Data.extend_regs_of_eq hf y x M.resReg (f M.resReg) rfl, Data.extend_mem] using hvalR

end Cslib.Computability.CostedIR
