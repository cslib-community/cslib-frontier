/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.CitedExchange.Semantic

/-!
# Cited Res(⊕) exchange: `Tree`
-/

@[expose] public section

namespace Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
open Cslib.Logic.PL.CoupledFlow.SwitchedIndex
open Cslib.Logic.PL.CoupledFlow.Majority
variable {I J : Type} [Fintype I] {w b d t s : ℕ} {H : I → Finset J}
  {F : Set (Pattern I d)} {a : Pattern I d} {ρ : I → Mode}
  {P C T : Term I b} {Γ : Set (Term I b)}


open Classical in
/-- The first constructor admits both semantic CP and arbitrary-field PCR.
The second charges distinct nonzero product functions over all semantic lines. -/
inductive Cert (w : ℕ) (H : I → Finset J) (Γ : Set (Term I b)) (P C : Term I b) : ℕ → Prop
  | old {s : ℕ} (pr : Ticket H Γ P C s) : Cert w H Γ P C s
  | alg {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Bit I b)) (hw : ∀ i, Degree w (π i))
      (ref : IsSemanticRefutation (Initial H Γ P C) fun j => Z (π j).eval) :
      Cert w H Γ P C (topProductTerms π).ncard

open Classical in
/-- Only the clause bank and the query path are public. A publication
costs two plus its private proof. Existing clauses can be read without limit. -/
inductive Tree (w : ℕ) (H : I → Finset J) :
    Term I b → Set (Term I b) → ℕ → Prop
  | stop {P Γ : _} (h : ∅ ∈ Γ) : Tree w H P Γ 0
  | query {P Γ s t : _} (i : Bit I b)
      (left : Tree w H (insert (i, false) P) Γ s)
      (right : Tree w H (insert (i, true) P) Γ t) : Tree w H P Γ (s+t + 1)
  | publish {P C Γ k s : _} (proof : Cert w H Γ P C k) (tail : Tree w H P (insert C Γ) s) :
      Tree w H P Γ (k + 2+s)
open Classical in
theorem of_mixed (p : Mixed H P Γ s) : Tree w H P Γ s := by
  induction p with
  | stop done => exact .stop done
  | query i _ _ left right => exact .query i left right
  | publish cert _ tail => exact .publish (.old cert) tail
open Classical in
private theorem Cert.hit (pr : Cert w H Γ P C s) {z : Bit I b → Bool}
    (hp : Holds P z) (hc : Holds C z) : ∃ T, Available H Γ T ∧ Holds T z := by
  cases pr with
  | old pr => exact old_hit pr hp hc
  | alg π _ ref =>
    by_contra miss
    apply ref.not_exists_forall_mem
    refine ⟨z,fun B hB => ?_⟩
    obtain ⟨T,hT⟩ := hB
    by_contra bad
    exact miss ⟨T,hT z bad hp hc⟩
open Classical in
private theorem sound (pr : Tree w H P Γ s) {z : Bit I b → Bool}
    (cover : Cover H (read z)) (hp : Holds P z) (good : ∀ T ∈ Γ, ¬ Holds T z) : False := by
  classical
  induction pr with
  | stop h => exact good ∅ h (by simp [Holds])
  | @query P Γ s t i _ _ il ir =>
    have step : Holds (insert (i, z i) P) z := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hm
      · rfl
      · exact hp l hm
    cases h : z i
    · exact il (h ▸ step) good
    · exact ir (h ▸ step) good
  | publish ticket _ ih =>
    refine ih hp (Set.forall_mem_insert.mpr ⟨fun hit => ?_, good⟩)
    obtain ⟨T, old | ⟨_, j, hj, bad⟩, ht⟩ := ticket.hit hp hit
    · exact good T old ht
    · exact bad z ht (cover j hj)
open Classical in
/-- A cover is read by an assignment of the switched lift, so a refutation that is sound on
covered assignments rules every cover out. -/
theorem no_cover_of_sound (sound : ∀ z : Bit I b → Bool, Cover H (read z) → False) :
    ¬ ∃ x, Cover H x := fun ⟨x, hx⟩ =>
  sound (place (fun _ => (false, false)) (plain b x)) (by rwa [lookup])

open Classical in
theorem tree_iff (hc : Cubic H) :
    (∃ s, Tree w (b := b) H ∅ ∅ s) ↔ ¬ ∃ x, Cover H x := by
  constructor
  · rintro ⟨_, pr⟩
    exact no_cover_of_sound fun _ cover => sound pr cover (by simp [Holds]) (by simp)
  intro hn
  obtain ⟨s,pr⟩ := (mixed_iff_no_cover hc b).mpr hn
  exact ⟨s,of_mixed pr⟩
open Classical in
/-- Proof sizes small enough for the finite tradeoffs: `s < 2 ^ t` and
`4 * s < exp (loss w * mass w N t)`. -/
def Budget (w N t s : ℕ) :=
  s < 2 ^ t ∧ 4 * (s:ℝ) < Real.exp (loss w * mass w N t)
open Classical in
theorem Budget.down {N u : ℕ} (h : Budget w N t s) (le : u ≤ s) : Budget w N t u :=
  ⟨le.trans_lt h.1, lt_of_le_of_lt (by gcongr) h.2⟩

open Classical in
/-- What the size induction of every exchange game yields at a node with path `P` and bank `Γ`:
at most `s` terms such that, under any mode making all of them short, the path is not live as
long as the bank holds and the game's invariant `Inv` holds at the path. -/
def Bounded (F : Set (Pattern I d)) (t : ℕ) (Inv : (I → Mode) → Term I b → Prop)
    (P : Term I b) (Γ : Set (Term I b)) (s : ℕ) : Prop :=
  ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
    Bank F ρ t P Γ → Inv ρ P → ¬ Live F ρ P

section Bounded
variable {Inv : (I → Mode) → Term I b → Prop}

omit [Fintype I] in
open Classical in
/-- A node whose bank contains the empty clause. -/
theorem Bounded.stop (h : ∅ ∈ Γ) : Bounded F t Inv P Γ 0 :=
  ⟨∅, by simp, fun _ _ val _ live => (val ∅ h).2 (by simpa using live)⟩

open Classical in
/-- A query node: the path joins the short terms, and a live path continues into a child. -/
theorem Bounded.query (st : Stable H F) (hd : t ≤ d) (pos : 0 < d)
    (next : ∀ ρ l, Inv ρ P → Inv ρ (insert l P)) (i : Bit I b) {u : ℕ}
    (left : Bounded F t Inv (insert (i, false) P) Γ s)
    (right : Bounded F t Inv (insert (i, true) P) Γ u) :
    Bounded F t Inv P Γ (s + u + 1) := by
  obtain ⟨L, hl, left⟩ := left
  obtain ⟨R, hr, right⟩ := right
  refine ⟨insert P (L ∪ R), (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add hl hr)) _),
    fun ρ sm v keep live => ?_⟩
  obtain ⟨z, hit⟩ := branch st hd pos (sm _ (mem_insert_self _ _)) live i
  cases z
  · exact left ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_left _ h))) (v.next _)
      (next ρ _ keep) hit
  · exact right ρ (fun T h => sm _ (mem_insert_of_mem (mem_union_right _ h))) (v.next _)
      (next ρ _ keep) hit

omit [Fintype I] in
open Classical in
/-- A publication of `C` with a certificate of at most `k` terms: the path and `C` join the
short terms, and the certificate must refute every path live through both, which touches at
most `2 * t` blocks. -/
theorem Bounded.publish {L : Finset (Term I b)} {k : ℕ} (hl : #L ≤ k)
    (first : ∀ ρ : I → Mode, (∀ T ∈ L, Short ρ t T) → Short ρ t P → Bank F ρ t P Γ →
      Inv ρ P → Live F ρ (P ∪ C) → #(SwitchedIndex.scope (P ∪ C)) ≤ 2 * t → False)
    (next : Bounded F t Inv P (insert C Γ) s) :
    Bounded F t Inv P Γ (k + 2 + s) := by
  obtain ⟨R, hr, next⟩ := next
  refine ⟨insert P (insert C (L ∪ R)), ?_, fun ρ sm valid keep => ?_⟩
  · have h₁ := card_insert_le P (insert C (L ∪ R))
    have h₂ := card_insert_le C (L ∪ R)
    have h₃ := card_union_le L R
    omega
  have small (T) (h : T ∈ L ∪ R) := sm T (mem_insert_of_mem (mem_insert_of_mem h))
  have hp := sm P (mem_insert_self _ _)
  have hC := sm C (mem_insert_of_mem (mem_insert_self _ _))
  refine next ρ (fun _ h => small _ (mem_union_right _ h))
    (Set.forall_mem_insert.mpr ⟨⟨hC, fun h => ?_⟩, valid⟩) keep
  have sp : #(SwitchedIndex.scope P) ≤ t :=
    (live_sub h subset_union_left).elim (fun w hw => hp w hw.1)
  have sc : #(SwitchedIndex.scope C) ≤ t :=
    (live_sub h subset_union_right).elim (fun w hw => hC w hw.1)
  have sz : #(SwitchedIndex.scope (P ∪ C)) ≤ 2 * t := by
    rw [SwitchedIndex.scope, image_union]
    exact (card_union_le (SwitchedIndex.scope P) (SwitchedIndex.scope C)).trans (by omega)
  exact first ρ (fun _ h => small _ (mem_union_left _ h)) hp valid keep h sz

end Bounded

open Classical in
/-- The root step of the finite tradeoffs. If every stable pruning and every size within
`Budget` bound the root of a game whose invariant holds at the empty path, then the size meets
one of the two tradeoff bounds. -/
theorem tradeoff_of_root {Inv : Set (Pattern I d) → (I → Mode) → Term I b → Prop}
    (h : Survives H d)
    (root : ∀ {F : Set (Pattern I d)}, Stable H F → Budget w (Fintype.card I) t s →
      Bounded F t (Inv F) ∅ ∅ s)
    (init : ∀ F ρ, Inv F ρ ∅) :
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s := by
  obtain ⟨F,st,he⟩ := saturated h
  by_contra! small
  have cost : s < 2 ^ t := by
    by_contra! le
    have ge := Nat.mul_le_mul_right (3 ^ t) le
    rw [← mul_pow] at ge
    exact small.1.not_ge ((Nat.pow_le_pow_left (by decide) _).trans ge)
  obtain ⟨M,hM,fail⟩ := root st ⟨cost,small.2⟩
  obtain ⟨ρ,sm⟩ := switches ∅ (false, false) (by simp [SwitchedIndex.scope]) M
    ((Nat.mul_le_mul_right _ hM).trans_lt small.1)
  obtain ⟨x,hx⟩ := realizePattern st he (SwitchedIndex.scope (∅ : Term I b))
    (by simp [SwitchedIndex.scope])
  exact fail _ sm (by simp [Bank]) (init F _) ⟨plain b x,by simp [Holds],hx.2.2⟩

open Classical in
private theorem check (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (ticket : Cert w H Γ P C s) (cost : Budget w (Fintype.card I) t s) :
    ∃ M : Finset (Term I b), #M ≤ s ∧ ∀ ρ : I → Mode, (∀ T ∈ M, Short ρ t T) →
      ∀ a : Pattern I d, a ∉ F → #a.vars ≤ 2 * t → a.vars = SwitchedIndex.scope (P ∪ C) →
      ∀ v : I → Block b, a.bits = bit v → Holds (P ∪ C) (place ρ v) →
      Short ρ t P → Bank F ρ t P Γ → False := by
  have room := (scale_min w t).trans hd
  cases ticket with
  | old pr => exact old_step st hc (by omega) hr (by omega) hb pr cost.1
  | alg π hw ref =>
    exact ⟨∅,Nat.zero_le _,fun _ _ _ ha sz av v eq hit hp val =>
      cost.2.not_ge (semantic_step st hc pos wide hd hr hn π hw ref ha sz av v eq hit hp val)⟩
open Classical in
private theorem tree_bound (st : Stable H F) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (pr : Tree w H P Γ s) (cost : Budget w (Fintype.card I) t s) :
    Bounded F t (fun _ _ => True) P Γ s := by
  have room := (scale_min w t).trans hd
  induction pr with
  | stop h => exact .stop h
  | query i _ _ il ir =>
    exact .query st (by omega) (by omega) (fun _ _ _ => trivial) i
      (il (cost.down (by omega))) (ir (cost.down (by omega)))
  | @publish P C Γ k s ticket _ ih =>
    obtain ⟨L, hl, first⟩ := check st hc pos wide hd hr hn hb ticket (cost.down (by omega))
    refine .publish hl (fun ρ sm hp valid _ h sz => ?_) (ih (cost.down (by omega)))
    obtain ⟨a, w, ha, av, eq, hit⟩ := pin_live h (sz.trans (by omega))
    exact first ρ sm a ha (av.symm ▸ sz) av w eq hit hp valid

open Classical in
/-- Finite tradeoff for one switched-index input with unrestricted clause exchange. -/
theorem combined_size (h : Survives H d) (hc : Cubic H) (pos : 0 < w)
    (wide : Majority.bits w ≤ b) (hd : scale w * t ≤ d)
    (hr : 3 ≤ t) (hn : 4 * t ≤ Fintype.card I) (hb : b = 1000 * Nat.clog 2 (Fintype.card I))
    (pr : Tree w (b := b) H ∅ ∅ s) :
    4 ^ t ≤ s * 3 ^ t ∨ Real.exp (loss w * mass w (Fintype.card I) t) ≤ 4 * s :=
  tradeoff_of_root (Inv := fun _ _ _ => True) h
    (fun st cost => tree_bound st hc pos wide hd hr hn hb pr cost) fun _ _ => trivial

end
end Cslib.Logic.PL.CoupledFlow.CitedExchange.Combined
