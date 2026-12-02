/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.LampChain
public import CslibFrontier.Probability.MarkovChain.PathLaw

/-!
# The lazy physical walk as a schedule of moves

A step of the lazy physical walk of [OpenAI2026HamiltonianPermanent, proof of Theorem 5.1] draws
a *move* independently of the state, from the law `Cslib.Probability.MarkovChain.Lamp.moveLaw`
(a hold with probability `1/2`, otherwise a uniform triple), and then applies it
(`Cslib.Probability.MarkovChain.Lamp.applyMove`): a hold, a move of one cell by `P`, or the
addition of the hash to one lamp (`Cslib.Probability.MarkovChain.Lamp.lazy_physWalk_eq`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.MarkovChain

variable {V : Type*} (T : ℕ)

/-- The index `min n T` of `Fin (T + 1)`. -/
@[expose] def idx (n : ℕ) : Fin (T + 1) := ⟨min n T, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- A path of length `n + 1` inside the horizon `T`: entries beyond `n` repeat the first. -/
@[expose] def embedPath {n : ℕ} (y : Fin (n + 1) → V) : Fin (T + 1) → V :=
  fun k => if h : k.val ≤ n then y ⟨k.val, Nat.lt_succ_of_le h⟩ else y 0

/-- The law of a cell's history after `n` moves, inside the horizon `T`. -/
@[expose] noncomputable def cellLaw (π : PMF V) (P : V → PMF V) (n : ℕ) : PMF (Fin (T + 1) → V) :=
  (pathLaw π P n).map (embedPath T)

theorem embedPath_idx {n : ℕ} (hn : n ≤ T) (y : Fin (n + 1) → V) :
    embedPath T y (idx T n) = y (Fin.last n) := by
  simp [embedPath, idx, min_eq_left hn, Fin.last]

theorem embedPath_snoc {n : ℕ} (hn : n + 1 ≤ T) (y : Fin (n + 1) → V) (v : V) :
    embedPath T (Fin.snoc y v : Fin (n + 2) → V) =
      Function.update (embedPath T y) (idx T (n + 1)) v := by
  funext k
  by_cases hk : k = idx T (n + 1)
  · subst hk
    simp only [Function.update_self, embedPath, idx, min_eq_left hn]
    rw [dite_eq_left le_rfl]
    have : (⟨n + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [this, Fin.snoc_last]
  · rw [Function.update_of_ne hk]
    have hk' : k.val ≠ n + 1 := fun h => hk (Fin.ext (by simp [idx, min_eq_left hn, h]))
    simp only [embedPath]
    by_cases hkn : k.val ≤ n
    · rw [dite_eq_left (by omega), dite_eq_left hkn]
      have : (⟨k.val, by omega⟩ : Fin (n + 2)) =
          (⟨k.val, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    · rw [dite_eq_right (by omega), dite_eq_right hkn]
      have : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]

/-- **One move of a cell**: the history after `n + 1` moves is the history after `n` moves with
entry `n + 1` drawn by `P` from entry `n`. -/
theorem cellLaw_succ (π : PMF V) (P : V → PMF V) {n : ℕ} (hn : n + 1 ≤ T) :
    cellLaw T π P (n + 1) = (cellLaw T π P n).bind fun H =>
      (P (H (idx T n))).map fun v => Function.update H (idx T (n + 1)) v := by
  rw [cellLaw, pathLaw_succ, PMF.map_bind, cellLaw, PMF.bind_map]
  congr 1
  funext y
  simp only [Function.comp_apply, PMF.map_comp, embedPath_idx T (Nat.le_of_succ_le hn)]
  congr 1
  funext v
  exact embedPath_snoc T hn y v

end Cslib.Probability.MarkovChain

namespace Cslib.Probability.MarkovChain.Lamp

variable {V A : Type} [AddCommGroup A] {r m : ℕ}

/-- The law of a move of the lazy walk: a hold (`none`) with probability `1/2`, otherwise a
uniform triple. -/
@[expose] noncomputable def moveLaw (r m : ℕ) [NeZero r] [NeZero m] :
    PMF (Option (Move r m)) :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    if b then (PMF.uniformOfFintype (Move r m)).map some else PMF.pure none

/-- Applying a move: hold, add the hash to lamp `j` (if `k = 0`), or move cell `i` by `P`. -/
@[expose] noncomputable def applyMove (P : V → PMF V) (hash : (Fin r → V) → A) :
    Option (Move r m) → (Fin r → V) × (Fin m → A) →
      PMF ((Fin r → V) × (Fin m → A))
  | none, p => PMF.pure p
  | some t, (u, s) => if t.kind.val = 0 then PMF.pure (u, s + Pi.single t.lamp (hash u))
      else (P (u t.cell)).map fun v => (Function.update u t.cell v, s)

/-- **The lazy physical walk draws a move and applies it.** -/
theorem lazy_physWalk_eq [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A)
    (p : (Fin r → V) × (Fin m → A)) :
    (physWalk P hash).lazy p = (moveLaw r m).bind fun x => applyMove P hash x p := by
  obtain ⟨u, s⟩ := p
  have hstep : (physWalk P hash) (u, s) =
      (PMF.uniformOfFintype (Move r m)).bind fun t =>
        applyMove P hash (some t) (u, s) := by
    change (physStep P hash u).map (shift s) = _
    rw [physStep, PMF.map_bind]
    congr 1
    funext t
    simp only [applyMove]
    split_ifs
    · simp [PMF.pure_map, shift]
    · rw [PMF.map_comp]
      congr 1
      funext v
      simp [shift]
  ext q
  rw [MarkovChain.lazy_apply_eq, moveLaw, PMF.bind_bind, PMF.bind_apply, tsum_fintype,
    Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ite_true,
    Bool.false_eq_true, ite_false, PMF.pure_bind, PMF.bind_map, Function.comp_def, hstep]
  rfl

/-! ### A kernel on one coordinate of a product -/

/-- **A kernel acting on one coordinate of a product law** replaces that coordinate's law by its
bind with the kernel. -/
theorem pi_bind_update_coord {ι W : Type} [Fintype ι] [DecidableEq ι] [Finite W]
    (μ : ι → PMF W) (i : ι) (κ : W → PMF W) :
    (PMF.pi μ).bind (fun H => (κ (H i)).map (Function.update H i)) =
      PMF.pi (Function.update μ i ((μ i).bind κ)) := by
  classical
  have := Fintype.ofFinite W
  ext H'
  rw [PMF.bind_apply, tsum_fintype, PMF.pi_apply]
  have hiff : ∀ (H : ι → W) (w : W),
      H' = Function.update H i w ↔ (∀ k, k ≠ i → H k = H' k) ∧ w = H' i := by
    intro H w
    constructor
    · rintro rfl
      exact ⟨fun k hk => by simp [hk], by simp⟩
    · rintro ⟨h1, rfl⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, h1 k hk]
  have hmap : ∀ H : ι → W, ((κ (H i)).map (Function.update H i)) H' =
      if (∀ k, k ≠ i → H k = H' k) then κ (H i) (H' i) else 0 := by
    intro H
    rw [PMF.map_apply, tsum_fintype]
    simp only [hiff H, ite_and]
    split_ifs with hc
    · simp [sum_ite_eq']
    · simp
  simp only [hmap, PMF.pi_apply, mul_ite, mul_zero]
  -- Only the histories agreeing with `H'` off `i` contribute.
  have hsum : ∑ H : ι → W, (if (∀ k, k ≠ i → H k = H' k) then
      (∏ k, μ k (H k)) * κ (H i) (H' i) else 0) =
      ∑ a, (∏ k, μ k (Function.update H' i a k)) * κ a (H' i) := by
    rw [← sum_filter]
    refine sum_nbij' (fun H => H i) (fun a => Function.update H' i a) ?_ ?_ ?_ ?_ ?_
    · intro H _; exact mem_univ _
    · intro a _
      rw [mem_filter]
      exact ⟨mem_univ _, fun k hk => by simp [hk]⟩
    · intro H hH
      rw [mem_filter] at hH
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hH.2 k hk]
    · intro a _; simp
    · intro H hH
      rw [mem_filter] at hH
      congr 1
      refine prod_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hH.2 k hk]
  rw [hsum]
  rw [← mul_prod_erase univ (fun k => Function.update μ i ((μ i).bind κ) k (H' k)) (mem_univ i)]
  simp only [Function.update_self]
  rw [PMF.bind_apply, tsum_fintype, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_prod_erase univ (fun k => μ k (Function.update H' i a k)) (mem_univ i)]
  simp only [Function.update_self]
  rw [prod_congr rfl fun k hk => (show μ k (Function.update H' i a k) =
    Function.update μ i ((μ i).bind κ) k (H' k) by
      rw [Function.update_of_ne (ne_of_mem_erase hk), Function.update_of_ne (ne_of_mem_erase hk)])]
  ring

/-! ### The walk with histories -/

section History

variable (T : ℕ)

/-- The states of the walk with histories: move counts, cell histories in the horizon `T`, and
the translation of the lamps. -/
abbrev HState (V A : Type) (r m T : ℕ) : Type :=
  (Fin r → ℕ) × (Fin r → Fin (T + 1) → V) × (Fin m → A)

/-- The current reservoir of a state with histories. -/
@[expose] def cur (n : Fin r → ℕ) (H : Fin r → Fin (T + 1) → V) : Fin r → V :=
  fun c => H c (idx T (n c))

/-- Applying a move to a state with histories: a cell move writes the next entry of the cell's
history and counts it. -/
@[expose] noncomputable def histMove (P : V → PMF V) (hash : (Fin r → V) → A) :
    Option (Move r m) → HState V A r m T → PMF (HState V A r m T)
  | none, st => PMF.pure st
  | some t, (n, H, z) => if t.kind.val = 0 then
      PMF.pure (n, H, z + Pi.single t.lamp (hash (cur T n H)))
      else (P (H t.cell (idx T (n t.cell)))).map fun v =>
        (Function.update n t.cell (n t.cell + 1),
          Function.update H t.cell (Function.update (H t.cell) (idx T (n t.cell + 1)) v), z)

/-- Forgetting the histories. -/
@[expose] def project : HState V A r m T → (Fin r → V) × (Fin m → A)
  | (n, H, z) => (cur T n H, z)

theorem cur_update (n : Fin r → ℕ) (H : Fin r → Fin (T + 1) → V) (i : Fin r) (v : V) :
    cur T (Function.update n i (n i + 1))
      (Function.update H i (Function.update (H i) (idx T (n i + 1)) v)) =
      Function.update (cur T n H) i v := by
  funext c
  by_cases hc : c = i
  · subst hc; simp [cur]
  · simp [cur, hc]

/-- **Forgetting the histories after a move** is applying the move. -/
theorem map_project_histMove (P : V → PMF V) (hash : (Fin r → V) → A)
    (x : Option (Move r m)) (st : HState V A r m T) :
    (histMove T P hash x st).map (project T) = applyMove P hash x (project T st) := by
  obtain ⟨n, H, z⟩ := st
  cases x with
  | none => simp [histMove, applyMove, PMF.pure_map]
  | some t =>
    simp only [histMove, applyMove, project]
    split_ifs
    · simp [PMF.pure_map, project]
    · rw [PMF.map_comp]
      congr 1
      funext v
      simp only [Function.comp_apply, project]
      rw [cur_update]

/-- The walk with histories for `t` steps. -/
@[expose] noncomputable def histWalk [NeZero r] [NeZero m] (P : V → PMF V)
    (hash : (Fin r → V) → A) : ℕ → HState V A r m T → PMF (HState V A r m T)
  | 0, st => PMF.pure st
  | t + 1, st => (histWalk P hash t st).bind fun st' =>
      (moveLaw r m).bind fun x => histMove T P hash x st'

/-- **Forgetting the histories along the walk** gives the lazy physical walk. -/
theorem map_project_histWalk [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A)
    (t : ℕ) (st : HState V A r m T) :
    (histWalk T P hash t st).map (project T) = ((physWalk P hash).lazy ^ t) (project T st) := by
  induction t with
  | zero => simp [histWalk, PMF.pure_map]
  | succ t ih =>
    rw [histWalk, PMF.map_bind, MarkovChain.pow_succ_apply, ← ih, PMF.bind_map]
    congr 1
    funext st'
    simp only [Function.comp_apply, PMF.map_bind, map_project_histMove,
      lazy_physWalk_eq]

/-! ### Drawing the schedule first -/

/-- An independent sequence of `t + 1` draws is `t` draws and one more. -/
theorem pi_fin_succ {W : Type} [Finite W] (ν : PMF W) (t : ℕ) :
    PMF.pi (fun _ : Fin (t + 1) => ν) =
      (PMF.pi fun _ : Fin t => ν).bind fun ω => ν.map (Fin.snoc ω) := by
  classical
  have := Fintype.ofFinite W
  ext ω'
  rw [PMF.pi_apply, PMF.bind_apply, tsum_fintype, Fin.prod_univ_castSucc]
  have h : ∀ ω : Fin t → W, (PMF.pi fun _ : Fin t => ν) ω * (ν.map (Fin.snoc ω)) ω' =
      if ω = Fin.init ω' then (∏ i, ν (ω i)) * ν (ω' (Fin.last t)) else 0 := by
    intro ω
    rw [PMF.pi_apply, PMF.map_apply, tsum_fintype]
    split_ifs with hω
    · subst hω
      rw [sum_eq_single (ω' (Fin.last t))]
      · rw [ite_eq_left (Fin.snoc_init_self ω').symm]
      · intro x _ hx
        rw [ite_eq_right]
        intro h
        exact hx (by rw [h]; simp)
      · simp
    · rw [sum_eq_zero fun x _ => ?_, mul_zero]
      rw [ite_eq_right]
      intro h
      exact hω (by rw [h]; simp)
  simp only [h, sum_ite_eq', mem_univ, ite_true]
  rfl

/-- The deterministic schedule `ω` of moves, applied in order. -/
@[expose] noncomputable def detWalk (P : V → PMF V) (hash : (Fin r → V) → A) :
    (t : ℕ) → (Fin t → Option (Move r m)) → HState V A r m T →
      PMF (HState V A r m T)
  | 0, _, st => PMF.pure st
  | t + 1, ω, st => (detWalk P hash t (Fin.init ω) st).bind (histMove T P hash (ω (Fin.last t)))

/-- **The schedule can be drawn first**: the walk with histories is a uniform schedule of moves
applied in order. -/
theorem histWalk_eq [NeZero r] [NeZero m] (P : V → PMF V) (hash : (Fin r → V) → A) (t : ℕ)
    (st : HState V A r m T) :
    histWalk T P hash t st =
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω => detWalk T P hash t ω st := by
  induction t with
  | zero =>
    have : (PMF.pi fun _ : Fin 0 => moveLaw r m) = PMF.pure Fin.elim0 := by
      ext ω
      simp [PMF.pi_apply, PMF.pure_apply, Subsingleton.elim ω Fin.elim0]
    rw [this, PMF.pure_bind]
    rfl
  | succ t ih =>
    rw [histWalk, ih, pi_fin_succ, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext ω
    rw [PMF.bind_comm, PMF.bind_map]
    congr 1
    funext x
    simp only [Function.comp_apply, detWalk, Fin.init_snoc, Fin.snoc_last]

/-! ### Counting moves -/

/-- The cell moved by a move, if any. -/
@[expose] def moveOf : Option (Move r m) → Option (Fin r)
  | some t => if t.kind.val = 0 then none else some t.cell
  | none => none

/-- The number of moves of cell `c` among the first `k` moves of the schedule `ω`. -/
@[expose] def nMovesBefore {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r)
    (k : ℕ) : ℕ :=
  ∑ τ : Fin t, if τ.val < k ∧ moveOf (ω τ) = some c then 1 else 0

/-- The number of moves of cell `c` in the schedule `ω`. -/
@[expose] def nMoves {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r) : ℕ :=
  nMovesBefore ω c t

/-- The increment of the lamps by a move from the reservoir `u`. -/
@[expose] def lampInc (hash : (Fin r → V) → A) :
    Option (Move r m) → (Fin r → V) → Fin m → A
  | some t, u => if t.kind.val = 0 then Pi.single t.lamp (hash u) else 0
  | none, _ => 0

/-- The translation of the lamps by the schedule `ω`, read from the histories `H`. -/
@[expose] def zOf (hash : (Fin r → V) → A) {t : ℕ} (ω : Fin t → Option (Move r m))
    (H : Fin r → Fin (T + 1) → V) : Fin m → A :=
  ∑ τ : Fin t, lampInc hash (ω τ) fun c => H c (idx T (nMovesBefore ω c τ))

theorem nMovesBefore_init {t : ℕ} (ω : Fin (t + 1) → Option (Move r m))
    (c : Fin r) {k : ℕ} (hk : k ≤ t) : nMovesBefore ω c k = nMovesBefore (Fin.init ω) c k := by
  rw [nMovesBefore, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [ite_eq_right (fun h => absurd h.1 (by omega)), add_zero]
  rfl

theorem nMoves_succ {t : ℕ} (ω : Fin (t + 1) → Option (Move r m)) (c : Fin r) :
    nMoves ω c = nMoves (Fin.init ω) c + if moveOf (ω (Fin.last t)) = some c then 1 else 0 := by
  rw [nMoves, nMovesBefore, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_add_one, true_and]
  congr 1
  rw [nMoves, nMovesBefore]
  refine sum_congr rfl fun τ _ => ?_
  have hτ : τ.val < t + 1 := Nat.lt_succ_of_lt τ.isLt
  simp only [hτ, τ.isLt, true_and]
  rfl

theorem zOf_succ (hash : (Fin r → V) → A) {t : ℕ}
    (ω : Fin (t + 1) → Option (Move r m)) (H : Fin r → Fin (T + 1) → V) :
    zOf T hash ω H = zOf T hash (Fin.init ω) H +
      lampInc hash (ω (Fin.last t)) fun c => H c (idx T (nMoves (Fin.init ω) c)) := by
  rw [zOf, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun τ _ => ?_
    simp only [Fin.val_castSucc]
    congr 1
    funext c
    rw [nMovesBefore_init ω c (Nat.le_of_lt τ.isLt)]
  · simp only [Fin.val_last]
    congr 1
    funext c
    rw [nMovesBefore_init ω c le_rfl]
    rfl

theorem nMovesBefore_le_nMoves {t : ℕ} (ω : Fin t → Option (Move r m)) (c : Fin r)
    (k : ℕ) : nMovesBefore ω c k ≤ nMoves ω c := by
  refine sum_le_sum fun τ _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨τ.isLt, h1.2⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

theorem idx_injOn {a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) (h : idx T a = idx T b) : a = b := by
  have := congrArg Fin.val h
  simpa [idx, min_eq_left ha, min_eq_left hb] using this

/-- Writing entry `nMoves ω i + 1` of a history does not change the translation. -/
theorem zOf_update (hash : (Fin r → V) → A) {t : ℕ}
    (ω : Fin t → Option (Move r m)) (H : Fin r → Fin (T + 1) → V) (i : Fin r)
    (hT : nMoves ω i + 1 ≤ T) (v : V) :
    zOf T hash ω (Function.update H i (Function.update (H i) (idx T (nMoves ω i + 1)) v)) =
      zOf T hash ω H := by
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  funext c
  by_cases hc : c = i
  · subst hc
    rw [Function.update_self, Function.update_of_ne]
    intro h
    have hle := nMovesBefore_le_nMoves ω c τ
    have := idx_injOn T (by omega) hT h
    omega
  · rw [Function.update_of_ne hc]

/-! ### Independent histories along a fixed schedule -/

/-- Independent stationary cells, with their histories constant, no moves counted, and no
translation. -/
@[expose] noncomputable def startLaw [Finite V] (π : PMF V) : PMF (HState V A r m T) :=
  (PMF.pi fun _ : Fin r => π).map fun u => (0, fun c _ => u c, 0)

/-- **Along a fixed schedule of at most `T` moves, the histories of the cells are independent
stationary paths** of the lengths of their move counts, and the translation of the lamps is read
from them. -/
theorem startLaw_bind_detWalk [Finite V] (π : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {t : ℕ} (ω : Fin t → Option (Move r m)) (ht : t ≤ T) :
    (startLaw T π).bind (detWalk T P hash t ω) =
      (PMF.pi fun c => cellLaw T π P (nMoves ω c)).map
        fun H => (nMoves ω, H, zOf T hash ω H) := by
  classical
  induction t with
  | zero =>
    have hn : nMoves ω = 0 := by funext c; simp [nMoves, nMovesBefore]
    have hz : ∀ H : Fin r → Fin (T + 1) → V, zOf T hash ω H = 0 := fun H => by simp [zOf]
    have hcell : (fun c : Fin r => cellLaw T π P (nMoves ω c)) =
        fun _ => π.map fun v => fun _ => v := by
      funext c
      rw [hn]
      change ((π.map fun v (_ : Fin 1) => v).map (embedPath T)) = _
      rw [PMF.map_comp]
      congr 1
      funext v k
      simp [embedPath]
    change (startLaw T π).bind PMF.pure = _
    rw [PMF.bind_pure, hcell, Cslib.Probability.PMF.pi_map, PMF.map_comp, startLaw]
    congr 1
  | succ t ih =>
    have hT : t ≤ T := Nat.le_of_succ_le ht
    change (startLaw T π).bind (fun st =>
      (detWalk T P hash t (Fin.init ω) st).bind (histMove T P hash (ω (Fin.last t)))) = _
    rw [← PMF.bind_bind, ih (Fin.init ω) hT, PMF.bind_map]
    have hn0 : ∀ c, nMoves (Fin.init ω) c ≤ t := fun c => by
      unfold nMoves nMovesBefore
      calc ∑ τ : Fin t, (if τ.val < t ∧ moveOf (Fin.init ω τ) = some c then 1 else 0)
          ≤ ∑ _τ : Fin t, 1 := sum_le_sum fun τ _ => by split_ifs <;> norm_num
        _ = t := by simp
    have hnsucc := nMoves_succ ω
    have hzsucc := zOf_succ T hash ω
    rcases hx : ω (Fin.last t) with _ | tr
    · -- A hold.
      have hnn : nMoves ω = nMoves (Fin.init ω) := by
        funext c; rw [hnsucc, hx]; simp [moveOf]
      have hzz : ∀ H, zOf T hash ω H = zOf T hash (Fin.init ω) H := fun H => by
        rw [hzsucc, hx]; simp [lampInc]
      simp only [Function.comp_def, histMove]
      rw [← PMF.bind_pure_comp, hnn]
      congr 1
      funext H
      simp [hzz]
    · by_cases hk : tr.kind.val = 0
      · -- A lamp addition.
        have hnn : nMoves ω = nMoves (Fin.init ω) := by
          funext c; rw [hnsucc, hx]; simp [moveOf, hk]
        have hzz : ∀ H, zOf T hash ω H =
            zOf T hash (Fin.init ω) H + Pi.single tr.lamp (hash (cur T (nMoves (Fin.init ω)) H)) :=
          fun H => by rw [hzsucc, hx]; simp [lampInc, hk]; rfl
        simp only [Function.comp_def, histMove, hk, ite_true]
        rw [← PMF.bind_pure_comp, hnn]
        congr 1
        funext H
        simp [hzz]
      · -- A move of cell `tr.cell`.
        have hnn : nMoves ω = Function.update (nMoves (Fin.init ω)) tr.cell
            (nMoves (Fin.init ω) tr.cell + 1) := by
          funext c
          rw [hnsucc, hx]
          by_cases hc : c = tr.cell
          · subst hc; simp [moveOf, hk]
          · simp [moveOf, hk, hc, Ne.symm hc]
        have hTi : nMoves (Fin.init ω) tr.cell + 1 ≤ T := by have := hn0 tr.cell; omega
        have hzz : ∀ H, zOf T hash ω H = zOf T hash (Fin.init ω) H := fun H => by
          rw [hzsucc, hx]; simp [lampInc, hk]
        have hcell : (fun c => cellLaw T π P (nMoves ω c)) =
            Function.update (fun c => cellLaw T π P (nMoves (Fin.init ω) c)) tr.cell
              ((cellLaw T π P (nMoves (Fin.init ω) tr.cell)).bind fun h =>
                (P (h (idx T (nMoves (Fin.init ω) tr.cell)))).map fun v =>
                  Function.update h (idx T (nMoves (Fin.init ω) tr.cell + 1)) v) := by
          funext c
          by_cases hc : c = tr.cell
          · subst hc
            rw [Function.update_self, hnn, Function.update_self, cellLaw_succ T π P hTi]
          · rw [Function.update_of_ne hc, hnn, Function.update_of_ne hc]
        rw [hcell, ← pi_bind_update_coord, PMF.map_bind]
        congr 1
        funext H
        simp only [Function.comp_apply, histMove, hk, ite_false, PMF.map_comp]
        congr 1
        funext v
        simp only [Function.comp_apply]
        rw [hzz, zOf_update T hash (Fin.init ω) H tr.cell hTi v, hnn]

/-- **The translation of the lamps by the lazy walk** is a uniform schedule followed by
independent stationary histories, read by `zOf`. -/
theorem zLaw_lazy_pow [Finite V] [NeZero r] [NeZero m] (π : PMF V) (P : V → PMF V)
    (hash : (Fin r → V) → A) {t : ℕ} (ht : t ≤ T) :
    zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P hash).lazy ^ t) =
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω =>
        (PMF.pi fun c => cellLaw T π P (nMoves ω c)).map fun H => zOf T hash ω H := by
  have hstart : ∀ u : Fin r → V,
      project T ((0, fun c _ => u c, 0) : HState V A r m T) = (u, 0) := fun u => rfl
  have h1 : zLaw (PMF.pi fun _ : Fin r => π) ((physWalk P hash).lazy ^ t) =
      ((startLaw (A := A) (r := r) (m := m) T π).bind (histWalk T P hash t)).map
        (fun st => (project T st).2) := by
    rw [zLaw, startLaw, PMF.bind_map, PMF.map_bind]
    congr 1
    funext u
    simp only [Function.comp_apply]
    rw [← hstart u, ← map_project_histWalk, PMF.map_comp]
    rfl
  rw [h1, show histWalk T P hash t = fun st =>
      (PMF.pi fun _ : Fin t => moveLaw r m).bind fun ω => detWalk T P hash t ω st from
    funext fun st => histWalk_eq T P hash t st]
  rw [PMF.bind_comm, PMF.map_bind]
  congr 1
  funext ω
  rw [show ((startLaw T π).bind fun a => detWalk T P hash t ω a) =
      (startLaw T π).bind (detWalk T P hash t ω) from rfl,
    startLaw_bind_detWalk T π P hash ω ht, PMF.map_comp]
  rfl

end History

end Cslib.Probability.MarkovChain.Lamp
