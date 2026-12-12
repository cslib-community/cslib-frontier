/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
import Mathlib.Tactic.Positivity

/-!
# Message-Carrying Public-Coin IPs and Coherent Fiat–Shamir Verifier Augmentation

This module defines message-carrying `r`-round public-coin interactive proofs (`PublicCoinIP`),
round-by-round soundness (`IPRoundByRoundSoundness`), transcript-chained Fiat–Shamir verification
(`ipFSVerify`), and the coherent `r`-query verifier augmentation `ipFsAugment` for a single-channel
quantum random-oracle algorithm (`QuantumOracleAlg ι_FS Chal W`), used by
`CslibFrontier.Crypto.Quantum.QROM.FiatShamirQrom` ([CanettiCHLRRW2019]; [CMS2019]).

## Main definitions

* `Cslib.Crypto.QROM.PublicCoinIP`: `r`-round message-carrying public-coin interactive proof.
* `Cslib.Crypto.QROM.IPRoundByRoundSoundness`: round-by-round soundness over `List (Msg × Chal)`.
* `Cslib.Crypto.QROM.IPFSQuery`, `Cslib.Crypto.QROM.msgPrefix`, `Cslib.Crypto.QROM.prevChals`,
  `Cslib.Crypto.QROM.ipFSChallenges`, `Cslib.Crypto.QROM.ipFSChallenge`,
  `Cslib.Crypto.QROM.ipFSVerify`: transcript-chained Fiat–Shamir challenge derivation and verifier.
* `Cslib.Crypto.QROM.IPFsAugWork`, `Cslib.Crypto.QROM.ipFsAugOrig`,
  `Cslib.Crypto.QROM.ipFsAugChals`, `Cslib.Crypto.QROM.ipFsQuerySlot`,
  `Cslib.Crypto.QROM.ipFsAugment`: coherent `r`-query verifier augmentation.

## Main results

* `Cslib.Crypto.QROM.ipFSChallenge_eq`: one-round recurrence for chained Fiat–Shamir challenges.
* `Cslib.Crypto.QROM.norm_ipFsAugment_init`: `ipFsAugment` preserves `‖A.init‖`.
* `Cslib.Crypto.QROM.measureProb_ipFsAugment_run_eq`: Born-probability equivalence between `A.run`
  and `(ipFsAugment ... A).runAt` at `A.queries + r`.
* `Cslib.Crypto.QROM.ipFsAugment_run_support`: every non-zero output branch of `ipFsAugment`
  records the `r` true chained Fiat–Shamir oracle challenges.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: From Practice to Theory*][CanettiCHLRRW2019], STOC 2019 (locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum
open scoped BigOperators

/-! ### Message-carrying public-coin IP, RBR soundness, and chained Fiat–Shamir -/

/-- An `r`-round message-carrying public-coin interactive proof with statement type `Stmt`,
per-round prover message type `Msg`, and verifier challenge type `Chal`. -/
structure PublicCoinIP (r : ℕ) (Stmt Msg Chal : Type*) where
  /-- Verifier decision on the statement, `r` prover messages, and `r` public-coin challenges. -/
  decide : Stmt → (Fin r → Msg) → (Fin r → Chal) → Bool

/-- Round-by-round soundness for a message-carrying `PublicCoinIP` with respect to language `lang`,
doomed-prefix predicate `doomed`, and per-round non-escape predicate `goodStep`. -/
structure IPRoundByRoundSoundness {r : ℕ} {Stmt Msg Chal : Type*}
    (ip : PublicCoinIP r Stmt Msg Chal) (lang : Set Stmt)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) : Prop where
  /-- Every false statement starts with a doomed empty transcript prefix. -/
  init_doomed : ∀ x, x ∉ lang → doomed x []
  /-- A good challenge preserves doomedness when extending any proper transcript prefix. -/
  step_doomed : ∀ x pref m c, pref.length < r → doomed x pref → goodStep x pref m c →
    doomed x (pref ++ [(m, c)])
  /-- The verifier rejects every full `r`-round transcript that remains doomed. -/
  reject_of_doomed : ∀ x (msgs : Fin r → Msg) (chals : Fin r → Chal),
    doomed x (List.ofFn fun j => (msgs j, chals j)) → ip.decide x msgs chals = false

/-- Transcript-chained Fiat–Shamir query `(statement, messages so far, prior challenges)`. -/
abbrev IPFSQuery (Stmt Msg Chal : Type*) := Stmt × List Msg × List Chal

section ChainedFS

variable {r : ℕ} {Stmt Msg Chal : Type*}

/-- Prover message prefix `[msgs 0, ..., msgs j]` through round `j` (inclusive). -/
@[expose] def msgPrefix (msgs : Fin r → Msg) (j : Fin r) : List Msg :=
  (List.ofFn msgs).take (j.val + 1)

/-- Prior challenge prefix `[chals 0, ..., chals (j - 1)]` strictly before round `j`. -/
@[expose] def prevChals (chals : Fin r → Chal) (j : Fin r) : List Chal :=
  (List.ofFn chals).take j.val

/-- Sequentially derive the transcript-chained Fiat–Shamir challenge list `[c₀, ..., c_{k-1}]`
for a message list `ms = [m₀, ..., m_{k-1}]` under oracle function `f`. -/
@[expose] def ipFSChallenges (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt) (ms : List Msg) :
    List Chal :=
  (ms.foldl (fun (accMs, accCs) m =>
    let ms' := accMs ++ [m]
    (ms', accCs ++ [f (x, ms', accCs)])) ([], [])).2

/-- Round-`j` transcript-chained Fiat–Shamir challenge, querying `f` on
`(x, [msgs 0, ..., msgs j], [c₀, ..., c_{j-1}])`. -/
@[expose] def ipFSChallenge (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) (j : Fin r) : Chal :=
  f (x, msgPrefix msgs j, ipFSChallenges f x (msgPrefix msgs j).dropLast)

/-- Non-interactive Fiat–Shamir verifier for `ip` under oracle function `f`. -/
@[expose] def ipFSVerify (ip : PublicCoinIP r Stmt Msg Chal) (f : IPFSQuery Stmt Msg Chal → Chal)
    (x : Stmt) (msgs : Fin r → Msg) : Bool :=
  ip.decide x msgs (ipFSChallenge f x msgs)

private theorem fst_foldl_ipFSChallenges (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (ms initMs : List Msg) (initCs : List Chal) :
    (ms.foldl (fun (accMs, accCs) m =>
      let ms' := accMs ++ [m]
      (ms', accCs ++ [f (x, ms', accCs)])) (initMs, initCs)).1 = initMs ++ ms := by
  induction ms generalizing initMs initCs with
  | nil => simp only [List.foldl_nil, List.append_nil]
  | cons m rest ih => simp only [List.foldl_cons, ih, List.append_assoc, List.singleton_append]

/-- `ipFSChallenges` maps the empty message list to the empty challenge list. -/
@[simp] theorem ipFSChallenges_nil (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt) :
    ipFSChallenges f x [] = [] := rfl

/-- Appending one prover message appends the next chained Fiat–Shamir challenge. -/
theorem ipFSChallenges_concat (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (ms : List Msg) (m : Msg) :
    ipFSChallenges f x (ms ++ [m]) =
      ipFSChallenges f x ms ++ [f (x, ms ++ [m], ipFSChallenges f x ms)] := by
  unfold ipFSChallenges
  rw [List.foldl_concat]
  have h1 := fst_foldl_ipFSChallenges f x ms [] []
  rw [List.nil_append] at h1
  exact congrArg (fun a => _ ++ [f (x, a ++ [m], _)]) h1

/-- `msgPrefix msgs j` decomposes as `(List.ofFn msgs).take j.val ++ [msgs j]`. -/
theorem msgPrefix_eq_take_append (msgs : Fin r → Msg) (j : Fin r) :
    msgPrefix msgs j = (List.ofFn msgs).take j.val ++ [msgs j] := by
  have hlt : j.val < (List.ofFn msgs).length := by simpa only [List.length_ofFn] using j.isLt
  simpa only [msgPrefix, List.getElem_ofFn] using List.take_succ_eq_append_getElem hlt

/-- `msgPrefix msgs j` has length `j.val + 1`. -/
@[simp] theorem length_msgPrefix (msgs : Fin r → Msg) (j : Fin r) :
    (msgPrefix msgs j).length = j.val + 1 := by
  simp only [msgPrefix, List.length_take, List.length_ofFn, Nat.min_eq_left j.isLt]

/-- Dropping the last message of `msgPrefix msgs j` yields `(List.ofFn msgs).take j.val`. -/
theorem dropLast_msgPrefix (msgs : Fin r → Msg) (j : Fin r) :
    (msgPrefix msgs j).dropLast = (List.ofFn msgs).take j.val := by
  rw [msgPrefix_eq_take_append, List.dropLast_concat]

/-- `prevChals chals j` has length `j.val`. -/
@[simp] theorem length_prevChals (chals : Fin r → Chal) (j : Fin r) :
    (prevChals chals j).length = j.val := by
  simp only [prevChals, List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt j.isLt)]

private theorem prevChals_congr {c₁ c₂ : Fin r → Chal} (j : Fin r)
    (heq : ∀ i : Fin r, i.val < j.val → c₁ i = c₂ i) : prevChals c₁ j = prevChals c₂ j := by
  refine List.ext_getElem (by simp only [length_prevChals]) fun k hk _ => ?_
  have hkj : k < j.val := by rwa [length_prevChals] at hk
  simp only [prevChals, List.getElem_take, List.getElem_ofFn]
  exact heq ⟨k, Nat.lt_trans hkj j.isLt⟩ hkj

private theorem ipFSChallenges_take_eq (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) : ∀ k ≤ r,
    ipFSChallenges f x ((List.ofFn msgs).take k) = (List.ofFn (ipFSChallenge f x msgs)).take k := by
  intro k hk
  induction k with
  | zero => simp only [List.take_zero, ipFSChallenges_nil]
  | succ k ih =>
    have hltM : k < (List.ofFn msgs).length := by rw [List.length_ofFn]; exact hk
    have hltC : k < (List.ofFn (ipFSChallenge f x msgs)).length := by
      rw [List.length_ofFn]; exact hk
    rw [List.take_succ_eq_append_getElem hltM, List.take_succ_eq_append_getElem hltC,
      ipFSChallenges_concat, List.getElem_ofFn, List.getElem_ofFn]
    have hch : ipFSChallenge f x msgs ⟨k, hk⟩ =
        f (x, (List.ofFn msgs).take k ++ [msgs ⟨k, hk⟩],
          ipFSChallenges f x ((List.ofFn msgs).take k)) := by
      rw [ipFSChallenge, dropLast_msgPrefix, msgPrefix_eq_take_append]
    rw [hch, ih (Nat.le_of_lt hk)]

/-- One-round recurrence for `ipFSChallenge`: round `j` queries `f` on
`(x, msgPrefix msgs j, prevChals (ipFSChallenge f x msgs) j)`. -/
theorem ipFSChallenge_eq (f : IPFSQuery Stmt Msg Chal → Chal) (x : Stmt)
    (msgs : Fin r → Msg) (j : Fin r) :
    ipFSChallenge f x msgs j =
      f (x, msgPrefix msgs j, prevChals (ipFSChallenge f x msgs) j) := by
  rw [ipFSChallenge, dropLast_msgPrefix,
    ipFSChallenges_take_eq f x msgs j.val (Nat.le_of_lt j.isLt), prevChals]

end ChainedFS

/-! ### Private basis-pushforward helpers -/

private noncomputable def fsPushState {α β : Type*} (f : α → β) (ψ : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β :=
  WithLp.toLp 2 (Function.extend f ψ.ofLp 0)

private theorem fsPushState_apply_eq {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (ψ : EuclideanSpace ℂ α) (a : α) : (fsPushState f ψ).ofLp (f a) = ψ.ofLp a :=
  hf.extend_apply ψ.ofLp 0 a

private theorem fsPushState_apply_of_not_mem {α β : Type*} {f : α → β}
    (ψ : EuclideanSpace ℂ α) {b : β} (hb : ∀ a, f a ≠ b) : (fsPushState f ψ).ofLp b = 0 :=
  Function.extend_apply' ψ.ofLp (0 : β → ℂ) b (fun ⟨a, ha⟩ => hb a ha)

private theorem piLpCongrLeft_fsPushState {α β γ : Type*} [Fintype β] [Fintype γ]
    (φ : β ≃ γ) {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ φ (fsPushState f ψ) = fsPushState (φ ∘ f) ψ := by
  ext c
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  by_cases hc : ∃ a, φ (f a) = c
  · obtain ⟨a, rfl⟩ := hc
    rw [Equiv.symm_apply_apply, fsPushState_apply_eq hf]
    exact (fsPushState_apply_eq (φ.injective.comp hf) ψ a).symm
  · rw [fsPushState_apply_of_not_mem _ (fun a h => hc ⟨a, by rw [h, Equiv.apply_symm_apply]⟩),
      fsPushState_apply_of_not_mem (f := φ ∘ f) _ (fun a h => hc ⟨a, h⟩)]

private theorem measureProb_fsPushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α)
    (P : β → Prop) [DecidablePred P] :
    measureProb (fsPushState f ψ) (univ.filter P) =
      measureProb ψ (univ.filter fun a => P (f a)) := by
  let : DecidableEq β := Classical.decEq β
  let : DecidablePred (fun b : β => ∃ a, f a = b) := Classical.decPred _
  rw [measureProb, measureProb, sum_filter, sum_filter,
    ← sum_filter_add_sum_filter_not univ (fun b => ∃ a, f a = b)]
  have hzero : ∑ b ∈ univ.filter (fun b => ¬ ∃ a, f a = b),
      (if P b then ‖(fsPushState f ψ).ofLp b‖ ^ 2 else 0) = 0 :=
    sum_eq_zero fun b hb => by
      rw [fsPushState_apply_of_not_mem ψ (fun a ha => (mem_filter.mp hb).2 ⟨a, ha⟩),
        norm_zero, zero_pow two_ne_zero, ite_self]
  have himg : univ.filter (fun b => ∃ a, f a = b) = univ.image f := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_image]
  rw [hzero, add_zero, himg, sum_image (fun _ _ _ _ h => hf h)]
  exact sum_congr rfl fun a _ => by rw [fsPushState_apply_eq hf]

private theorem norm_fsPushState {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (ψ : EuclideanSpace ℂ α) :
    ‖fsPushState f ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simpa only [filter_true, measureProb_univ] using measureProb_fsPushState hf ψ (fun _ => True)

/-! ### Single-channel coherent `r`-query Fiat–Shamir verifier augmentation -/

/-- Extended workspace for `ipFsAugment`: original workspace `W`, saved copy of the adversary's
output register `ι_FS × Chal × W`, and an `r`-round challenge accumulator `Fin r → Chal`. -/
abbrev IPFsAugWork (r : ℕ) (ι_FS Chal W : Type*) :=
  W × (ι_FS × Chal × W) × (Fin r → Chal)

/-- Register basis type of `ipFsAugment`. -/
abbrev IPFsAugReg (r : ℕ) (ι_FS Chal W : Type*) :=
  ι_FS × Chal × IPFsAugWork r ι_FS Chal W

section Augment

variable {r : ℕ} {Stmt Msg Chal ι_FS W : Type*}

/-- Saved original adversary output register inside `IPFsAugReg`. -/
@[expose] def ipFsAugOrig : IPFsAugReg r ι_FS Chal W → ι_FS × Chal × W
  | (_, _, (_, aCopy, _)) => aCopy

/-- Challenge accumulator register inside `IPFsAugReg`. -/
@[expose] def ipFsAugChals : IPFsAugReg r ι_FS Chal W → Fin r → Chal
  | (_, _, (_, _, chals)) => chals

/-- Round-`j` Fiat–Shamir oracle slot derived from adversary output `a` and challenges `chals`. -/
@[expose] def ipFsQuerySlot (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (a : ι_FS × Chal × W) (chals : Fin r → Chal)
    (j : Fin r) : ι_FS :=
  fsEnc (stmt a, msgPrefix (msgs a) j, prevChals chals j)

private def fsPartialChals [Zero Chal] (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (H : ι_FS → Chal) (a : ι_FS × Chal × W) (s : ℕ) : Fin r → Chal :=
  fun i => if i.val < s then ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a) i else 0

private def fsInitEmbed [Zero Chal] (x₀ : ι_FS) (w₀ : W) :
    ι_FS × Chal × W → IPFsAugReg r ι_FS Chal W
  | (x, y, w) => (x, y, (w, (x₀, 0, w₀), fun _ => 0))

private theorem fsInitEmbed_inj [Zero Chal] (x₀ : ι_FS) (w₀ : W) :
    Function.Injective (fsInitEmbed (r := r) (Chal := Chal) x₀ w₀) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [fsInitEmbed, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, _⟩ := h
  rfl

private theorem fsInitEmbed_ne [Zero Chal] {x₀ x : ι_FS} {y : Chal} {w₀ w : W}
    {aCopy : ι_FS × Chal × W} {c : Fin r → Chal}
    (hanc : ¬ (aCopy = (x₀, 0, w₀) ∧ c = fun _ => 0)) (a : ι_FS × Chal × W) :
    fsInitEmbed x₀ w₀ a ≠ (x, y, (w, aCopy, c)) := by
  rcases a with ⟨_, _, _⟩
  intro h
  simp only [fsInitEmbed, Prod.mk.injEq] at h
  obtain ⟨_, _, _, ha, hc⟩ := h
  exact hanc ⟨ha.symm, hc.symm⟩

private def fsStageEmbed [Zero Chal] (x₀ : ι_FS) (w₀ : W) (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (H : ι_FS → Chal) (s : ℕ) (a : ι_FS × Chal × W) : IPFsAugReg r ι_FS Chal W :=
  (x₀, 0, (w₀, a, fsPartialChals stmt msgs fsEnc H a s))

private def fsFinalEmbed [Zero Chal] (x₀ : ι_FS) (w₀ : W) (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (H : ι_FS → Chal) (a : ι_FS × Chal × W) : IPFsAugReg r ι_FS Chal W :=
  (x₀, 0, (w₀, a, ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a)))

private def fsSwapAdvEquiv : Equiv.Perm (IPFsAugReg r ι_FS Chal W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, (x', y', w'), c)) => (x', y', (w', (x, y, w), c)))
    (fun (_, _, (_, (_, _, _), _)) => rfl)

private def fsPrepEquiv [DecidableEq ι_FS] (x₀ : ι_FS) (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (j : Fin r) : Equiv.Perm (IPFsAugReg r ι_FS Chal W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, aCopy, c)) =>
      (Equiv.swap x₀ (ipFsQuerySlot stmt msgs fsEnc aCopy c j) x, y, (w, aCopy, c)))
    (fun ⟨_, _, ⟨_, _, _⟩⟩ => by simp only [Equiv.swap_apply_self])

private def fsSwapSlotEquiv (j : Fin r) : Equiv.Perm (IPFsAugReg r ι_FS Chal W) :=
  Function.Involutive.toPerm
    (fun (x, y, (w, aCopy, c)) => (x, c j, (w, aCopy, Function.update c j y)))
    (fun ⟨_, _, ⟨_, _, _⟩⟩ => by
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self])

private def fsPrepAt [DecidableEq ι_FS] (x₀ : ι_FS) (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (s : ℕ) :
    Equiv.Perm (IPFsAugReg r ι_FS Chal W) :=
  if h : s < r then fsPrepEquiv x₀ stmt msgs fsEnc ⟨s, h⟩ else Equiv.refl _

private def fsSaveAt [DecidableEq ι_FS] (x₀ : ι_FS) (stmt : ι_FS × Chal × W → Stmt)
    (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (s : ℕ) :
    Equiv.Perm (IPFsAugReg r ι_FS Chal W) :=
  if h : s < r then (fsPrepEquiv x₀ stmt msgs fsEnc ⟨s, h⟩).trans (fsSwapSlotEquiv ⟨s, h⟩)
  else Equiv.refl _

private def fsAddEquiv {W' : Type*} [AddGroup Chal] (H : ι_FS → Chal) :
    Equiv.Perm (ι_FS × Chal × W') where
  toFun := fun (x, y, w) => (x, y + H x, w)
  invFun := fun (x, y, w) => (x, y - H x, w)
  left_inv := fun ⟨_, _, _⟩ => by simp only [add_sub_cancel_right]
  right_inv := fun ⟨_, _, _⟩ => by simp only [sub_add_cancel]

private theorem valueOracle_addStep_eq_piLpCongrLeft {W' : Type*}
    [Fintype ι_FS] [Fintype Chal] [Fintype W'] [AddCommGroup Chal]
    (H : ι_FS → Chal) (ψ : ValueState ι_FS Chal W') :
    valueOracle addStep H ψ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (fsAddEquiv H) ψ := by
  ext ⟨x, y, w⟩
  rw [valueOracle_apply, addStep_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply]
  rfl

private noncomputable def fsLiftOrigAdv [Fintype ι_FS] [Fintype Chal] [Fintype W]
    (U : ValueState ι_FS Chal W →ₗᵢ[ℂ] ValueState ι_FS Chal W) :
    ValueState ι_FS Chal (IPFsAugWork r ι_FS Chal W) →ₗᵢ[ℂ]
      ValueState ι_FS Chal (IPFsAugWork r ι_FS Chal W) :=
  let slice (ψ : ValueState ι_FS Chal (IPFsAugWork r ι_FS Chal W))
      (aCopy : ι_FS × Chal × W) (c : Fin r → Chal) : ValueState ι_FS Chal W :=
    WithLp.toLp 2 fun (x', y', w') => ψ.ofLp (x', y', (w', aCopy, c))
  { toFun := fun ψ => WithLp.toLp 2 fun (x, y, (w, aCopy, c)) =>
      (U (slice ψ aCopy c)).ofLp (x, y, w)
    map_add' := fun ψ₁ ψ₂ => by
      ext ⟨_, _, ⟨_, aCopy, c⟩⟩
      have h : slice (ψ₁ + ψ₂) aCopy c = slice ψ₁ aCopy c + slice ψ₂ aCopy c := by
        ext ⟨_, _, _⟩; rfl
      change (U (slice (ψ₁ + ψ₂) aCopy c)).ofLp _ = _; rw [h, map_add]; rfl
    map_smul' := fun α ψ => by
      ext ⟨_, _, ⟨_, aCopy, c⟩⟩
      have h : slice (α • ψ) aCopy c = α • slice ψ aCopy c := by ext ⟨_, _, _⟩; rfl
      change (U (slice (α • ψ) aCopy c)).ofLp _ = _; rw [h, map_smul]; rfl
    norm_map' := fun ψ => by
      let e : IPFsAugReg r ι_FS Chal W ≃
          (ι_FS × Chal × W) × ((ι_FS × Chal × W) × (Fin r → Chal)) :=
        { toFun := fun (x, y, (w, aCopy, c)) => ((x, y, w), (aCopy, c))
          invFun := fun ((x, y, w), (aCopy, c)) => (x, y, (w, aCopy, c))
          left_inv := fun (_, _, (_, _, _)) => rfl
          right_inv := fun ((_, _, _), (_, _)) => rfl }
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp,
        ← e.symm.sum_comp]
      conv_lhs => rw [Fintype.sum_prod_type_right]
      conv_rhs => rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun ⟨aCopy, c⟩ _ => ?_
      have h := congrArg (· ^ 2) (U.norm_map (slice ψ aCopy c))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h; exact h }

private theorem fsLiftOrigAdv_fsPushState [Fintype ι_FS] [Fintype Chal] [Fintype W] [Zero Chal]
    (x₀ : ι_FS) (w₀ : W) (U : ValueState ι_FS Chal W →ₗᵢ[ℂ] ValueState ι_FS Chal W)
    (ψ : ValueState ι_FS Chal W) :
    fsLiftOrigAdv U (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ) =
      fsPushState (fsInitEmbed (r := r) x₀ w₀) (U ψ) := by
  have hinj := fsInitEmbed_inj (r := r) (Chal := Chal) x₀ w₀
  ext ⟨x, y, ⟨w, aCopy, c⟩⟩
  change (U (WithLp.toLp 2 fun (x', y', w') =>
    (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ).ofLp (x', y', (w', aCopy, c)))).ofLp (x, y, w) = _
  by_cases hanc : aCopy = (x₀, 0, w₀) ∧ c = fun _ => 0
  · obtain ⟨rfl, rfl⟩ := hanc
    have hs : (WithLp.toLp 2 fun (x', y', w') =>
        (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ).ofLp
          (x', y', (w', (x₀, 0, w₀), fun _ => 0))) = ψ := by
      ext ⟨x', y', w'⟩
      exact fsPushState_apply_eq hinj ψ (x', y', w')
    rw [hs]
    exact (fsPushState_apply_eq hinj (U ψ) (x, y, w)).symm
  · have hs : (WithLp.toLp 2 fun (x', y', w') =>
        (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ).ofLp
          (x', y', (w', aCopy, c))) = (0 : ValueState ι_FS Chal W) := by
      ext ⟨_, _, _⟩
      exact fsPushState_apply_of_not_mem ψ (fsInitEmbed_ne hanc)
    rw [hs, map_zero]
    exact (fsPushState_apply_of_not_mem (U ψ) (fsInitEmbed_ne hanc)).symm

private theorem valueOracle_fsPushState_init [Fintype ι_FS] [Fintype Chal] [Fintype W]
    [AddCommGroup Chal] (x₀ : ι_FS) (w₀ : W) (H : ι_FS → Chal) (ψ : ValueState ι_FS Chal W) :
    valueOracle addStep H (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ) =
      fsPushState (fsInitEmbed (r := r) x₀ w₀) (valueOracle addStep H ψ) := by
  have hinj := fsInitEmbed_inj (r := r) (Chal := Chal) x₀ w₀
  ext ⟨x, y, ⟨w, aCopy, c⟩⟩
  rw [valueOracle_apply, addStep_apply]
  by_cases hanc : aCopy = (x₀, 0, w₀) ∧ c = fun _ => 0
  · obtain ⟨rfl, rfl⟩ := hanc
    change (fsPushState (fsInitEmbed (r := r) x₀ w₀) ψ).ofLp (fsInitEmbed x₀ w₀ (x, y - H x, w)) =
      (fsPushState (fsInitEmbed (r := r) x₀ w₀) (valueOracle addStep H ψ)).ofLp
        (fsInitEmbed x₀ w₀ (x, y, w))
    rw [fsPushState_apply_eq hinj, fsPushState_apply_eq hinj, valueOracle_apply, addStep_apply]
  · exact (fsPushState_apply_of_not_mem ψ (fsInitEmbed_ne hanc)).trans
      (fsPushState_apply_of_not_mem _ (fsInitEmbed_ne hanc)).symm

variable [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [AddCommGroup Chal] [Fintype W]
  (x₀ : ι_FS) (w₀ : W) (stmt : ι_FS × Chal × W → Stmt)
  (msgs : ι_FS × Chal × W → Fin r → Msg) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)

/-- Coherent `r`-query Fiat–Shamir verifier augmentation of a single-channel quantum adversary
`A`: runs `A`, saves its output register, and sequentially queries the `r` chained Fiat–Shamir
challenges into a fresh `Fin r → Chal` accumulator (`A.queries + r` total queries). -/
noncomputable def ipFsAugment (A : QuantumOracleAlg ι_FS Chal W) :
    QuantumOracleAlg ι_FS Chal (IPFsAugWork r ι_FS Chal W) where
  queries := A.queries + r
  init := fsPushState (fsInitEmbed x₀ w₀) A.init
  unitary k :=
    if k < A.queries then fsLiftOrigAdv (A.unitary k)
    else if k = A.queries then
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (fsSwapAdvEquiv.trans (fsPrepAt x₀ stmt msgs fsEnc 0))).toLinearIsometry.comp
          (fsLiftOrigAdv (A.unitary A.queries))
    else
      let s := k - A.queries - 1
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((fsSaveAt x₀ stmt msgs fsEnc s).trans
          (fsPrepAt x₀ stmt msgs fsEnc (s + 1)))).toLinearIsometry

/-- `ipFsAugment` makes `A.queries + r` oracle queries. -/
@[simp] theorem ipFsAugment_queries (A : QuantumOracleAlg ι_FS Chal W) :
    (ipFsAugment x₀ w₀ stmt msgs fsEnc A).queries = A.queries + r := by rfl

/-- `ipFsAugment` preserves the norm of `A.init`. -/
theorem norm_ipFsAugment_init (A : QuantumOracleAlg ι_FS Chal W) :
    ‖(ipFsAugment x₀ w₀ stmt msgs fsEnc A).init‖ = ‖A.init‖ :=
  norm_fsPushState (fsInitEmbed_inj x₀ w₀) A.init

private theorem ipFsAugment_phase1 (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal) :
    ∀ t < A.queries, (ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H t =
      fsPushState (fsInitEmbed x₀ w₀) (A.runAt addStep H t) := by
  intro t ht
  induction t with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, ipFsAugment, ht, ↓reduceIte]
    exact fsLiftOrigAdv_fsPushState x₀ w₀ (A.unitary 0) A.init
  | succ t ih =>
    have hprev := ih (Nat.lt_of_succ_lt ht)
    simp only [QuantumOracleAlg.runAt, runValue] at hprev ⊢
    rw [hprev]
    simp only [ipFsAugment, ht, ↓reduceIte]
    rw [valueOracle_fsPushState_init, fsLiftOrigAdv_fsPushState]

private theorem ipFsAugment_boundary (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal) :
    (ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H A.queries =
      fsPushState (fsPrepAt x₀ stmt msgs fsEnc 0 ∘ fsStageEmbed x₀ w₀ stmt msgs fsEnc H 0)
        (A.run addStep H) := by
  have hswap : fsSwapAdvEquiv ∘ fsInitEmbed (r := r) x₀ w₀ =
      fsStageEmbed x₀ w₀ stmt msgs fsEnc H 0 := by
    funext ⟨x, y, w⟩
    have h0 : fsPartialChals stmt msgs fsEnc H (x, y, w) 0 = fun _ => 0 :=
      funext fun i => by simp only [fsPartialChals, Nat.not_lt_zero, ↓reduceIte]
    simp only [Function.comp_apply, fsInitEmbed, fsSwapAdvEquiv, Function.Involutive.toPerm,
      Equiv.coe_fn_mk, fsStageEmbed, h0]
  have hraw : (ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H A.queries =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (fsSwapAdvEquiv.trans (fsPrepAt x₀ stmt msgs fsEnc 0))
        (fsPushState (fsInitEmbed x₀ w₀) (A.run addStep H)) := by
    rw [QuantumOracleAlg.run]
    cases hq : A.queries with
    | zero =>
      simp only [QuantumOracleAlg.runAt, runValue, ipFsAugment, hq, lt_self_iff_false, ↓reduceIte]
      change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ _
        (fsLiftOrigAdv (A.unitary 0) (fsPushState _ A.init)) = _
      rw [fsLiftOrigAdv_fsPushState]
    | succ k =>
      have hprev := ipFsAugment_phase1 x₀ w₀ stmt msgs fsEnc A H k (by omega)
      simp only [QuantumOracleAlg.runAt, runValue] at hprev ⊢
      rw [hprev]
      simp only [ipFsAugment, hq, lt_self_iff_false, ↓reduceIte]
      change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ _
        (fsLiftOrigAdv (A.unitary (k + 1)) (valueOracle addStep H _)) = _
      rw [valueOracle_fsPushState_init, fsLiftOrigAdv_fsPushState]
  rw [hraw, piLpCongrLeft_fsPushState _ (fsInitEmbed_inj x₀ w₀), Equiv.coe_trans,
    Function.comp_assoc, hswap]

omit [Fintype ι_FS] [Fintype Chal] [Fintype W] in
private theorem ipFsAugment_step_embed (H : ι_FS → Chal) (s : ℕ) (hs : s < r) :
    (fsSaveAt x₀ stmt msgs fsEnc s ∘ fsAddEquiv H ∘ fsPrepAt x₀ stmt msgs fsEnc s) ∘
        fsStageEmbed x₀ w₀ stmt msgs fsEnc H s =
      fsStageEmbed x₀ w₀ stmt msgs fsEnc H (s + 1) := by
  funext a
  let j : Fin r := ⟨s, hs⟩
  let trueC := ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a)
  simp only [Function.comp_apply, fsPrepAt, fsSaveAt, hs, ↓reduceDIte, fsStageEmbed, fsPrepEquiv,
    fsSwapSlotEquiv, fsAddEquiv, Equiv.trans_apply, Function.Involutive.toPerm,
    Equiv.coe_fn_mk, Equiv.swap_apply_left, Equiv.swap_apply_right, zero_add]
  have hslot : ipFsQuerySlot stmt msgs fsEnc a (fsPartialChals stmt msgs fsEnc H a s) j =
      ipFsQuerySlot stmt msgs fsEnc a trueC j := by
    unfold ipFsQuerySlot
    congr 3
    exact prevChals_congr j fun i hi => by
      simp only [fsPartialChals, show i.val < s from hi, ↓reduceIte, trueC]
  have hchal : H (ipFsQuerySlot stmt msgs fsEnc a trueC j) = trueC j :=
    (ipFSChallenge_eq (H ∘ fsEnc) (stmt a) (msgs a) j).symm
  have hzero : fsPartialChals stmt msgs fsEnc H a s j = 0 := by
    simp only [fsPartialChals, j, lt_self_iff_false, ↓reduceIte]
  have hupd : Function.update (fsPartialChals stmt msgs fsEnc H a s) j (trueC j) =
      fsPartialChals stmt msgs fsEnc H a (s + 1) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, fsPartialChals, j, Nat.lt_succ_self, ↓reduceIte, trueC]
    · have hne : i.val ≠ s := fun h => hi (Fin.ext h)
      rw [Function.update_of_ne hi]
      simp only [fsPartialChals]
      exact ite_congr (propext (show i.val < s ↔ i.val < s + 1 by omega)) (fun _ => rfl)
        (fun _ => rfl)
  change (x₀, fsPartialChals stmt msgs fsEnc H a s j,
      (w₀, a, Function.update (fsPartialChals stmt msgs fsEnc H a s) j
        (H (ipFsQuerySlot stmt msgs fsEnc a (fsPartialChals stmt msgs fsEnc H a s) j)))) = _
  rw [hslot, hchal, hzero, hupd]

private theorem ipFsAugment_phase2 (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal) :
    ∀ s ≤ r, (ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + s) =
      fsPushState (fsPrepAt x₀ stmt msgs fsEnc s ∘ fsStageEmbed x₀ w₀ stmt msgs fsEnc H s)
        (A.run addStep H) := by
  intro s hs
  induction s with
  | zero => rw [add_zero]; exact ipFsAugment_boundary x₀ w₀ stmt msgs fsEnc A H
  | succ s ih =>
    have hinj : Function.Injective
        (fsPrepAt x₀ stmt msgs fsEnc s ∘ fsStageEmbed x₀ w₀ stmt msgs fsEnc H s) :=
      (fsPrepAt x₀ stmt msgs fsEnc s).injective.comp (fun _ _ h => congrArg ipFsAugOrig h)
    rw [show A.queries + (s + 1) = (A.queries + s) + 1 by omega]
    change (ipFsAugment x₀ w₀ stmt msgs fsEnc A).unitary (A.queries + s + 1)
      (valueOracle addStep H ((ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H
        (A.queries + s))) = _
    have hu : (ipFsAugment x₀ w₀ stmt msgs fsEnc A).unitary (A.queries + s + 1) =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((fsSaveAt x₀ stmt msgs fsEnc s).trans
          (fsPrepAt x₀ stmt msgs fsEnc (s + 1)))).toLinearIsometry := by
      simp only [ipFsAugment, show ¬ (A.queries + s + 1 < A.queries) by omega,
        show A.queries + s + 1 ≠ A.queries by omega, ↓reduceIte,
        show A.queries + s + 1 - A.queries - 1 = s by omega]
    rw [ih (Nat.le_of_lt hs), hu, LinearIsometryEquiv.coe_toLinearIsometry,
      valueOracle_addStep_eq_piLpCongrLeft, piLpCongrLeft_fsPushState _ hinj,
      piLpCongrLeft_fsPushState _ ((fsAddEquiv H).injective.comp hinj)]
    congr 1
    simpa only [Equiv.coe_trans, Function.comp_assoc] using
      congrArg (fsPrepAt x₀ stmt msgs fsEnc (s + 1) ∘ ·)
        (ipFsAugment_step_embed x₀ w₀ stmt msgs fsEnc H s hs)

private theorem ipFsAugment_run_eq (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal) :
    (ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + r) =
      fsPushState (fsFinalEmbed x₀ w₀ stmt msgs fsEnc H) (A.run addStep H) := by
  rw [ipFsAugment_phase2 x₀ w₀ stmt msgs fsEnc A H r le_rfl]
  congr 1
  funext a
  have hch : fsPartialChals stmt msgs fsEnc H a r = ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a) :=
    funext fun i => by simp only [fsPartialChals, i.isLt, ↓reduceIte]
  simp only [Function.comp_apply, fsPrepAt, lt_self_iff_false, ↓reduceDIte, Equiv.refl_apply,
    fsStageEmbed, fsFinalEmbed, hch]

/-- Born probability of a predicate on `(ipFsAugOrig, ipFsAugChals)` after running `ipFsAugment`
for `A.queries + r` queries equals the corresponding Born probability on `A.run` with the true
chained Fiat–Shamir challenges. -/
theorem measureProb_ipFsAugment_run_eq (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal)
    (P : (ι_FS × Chal × W) → (Fin r → Chal) → Prop)
    [DecidablePred fun e : IPFsAugReg r ι_FS Chal W => P (ipFsAugOrig e) (ipFsAugChals e)]
    [DecidablePred fun a : ι_FS × Chal × W => P a (ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a))] :
    measureProb ((ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + r))
        (univ.filter fun e => P (ipFsAugOrig e) (ipFsAugChals e)) =
      measureProb (A.run addStep H)
        (univ.filter fun a => P a (ipFSChallenge (H ∘ fsEnc) (stmt a) (msgs a))) := by
  rw [ipFsAugment_run_eq, measureProb_fsPushState (f := fsFinalEmbed x₀ w₀ stmt msgs fsEnc H)
    (fun _ _ h => congrArg ipFsAugOrig h)]
  refine congrArg (measureProb _) ?_
  ext a
  rw [mem_filter, mem_filter]
  rfl

/-- Every non-zero output branch of `ipFsAugment` records the `r` true chained Fiat–Shamir oracle
answers on its `ipFsQuerySlot` slots. -/
theorem ipFsAugment_run_support (A : QuantumOracleAlg ι_FS Chal W) (H : ι_FS → Chal)
    {e : IPFsAugReg r ι_FS Chal W}
    (hnz : ((ipFsAugment x₀ w₀ stmt msgs fsEnc A).runAt addStep H (A.queries + r)).ofLp e ≠ 0)
    (j : Fin r) :
    H (ipFsQuerySlot stmt msgs fsEnc (ipFsAugOrig e) (ipFsAugChals e) j) = ipFsAugChals e j := by
  rw [ipFsAugment_run_eq] at hnz
  have hex : ∃ a, fsFinalEmbed x₀ w₀ stmt msgs fsEnc H a = e := by
    by_contra hno
    push Not at hno
    exact hnz (fsPushState_apply_of_not_mem _ hno)
  obtain ⟨a, rfl⟩ := hex
  exact (ipFSChallenge_eq (H ∘ fsEnc) (stmt a) (msgs a) j).symm

end Augment

end Cslib.Crypto.QROM
