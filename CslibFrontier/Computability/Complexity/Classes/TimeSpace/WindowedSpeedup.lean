/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedHonest
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Nat.Size

/-!
# A windowed speedup step: `TISP(t, s) ⊆ Σ₂TIME(√(t (n + s)) · log)`

This is a step toward the time–space speedup `TISP(t, s) ⊆ Σ₂TIME(√(t s))` of [Kannan][Kannan1984],
as stated by Arora and Barak ([AroraBarak09], §5.4) and by Fortnow, Lipton, van Melkebeek and
Viglas ([FortnowLiptonVanMelkebeekViglas2005], Lemma 3.1), and not that statement: the bound has a
logarithmic factor, and the hypothesis asks for the additive terms `n log n` and `s`. The exact
`√(t s)` speedup stays open in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896).

A machine running in time `T` and work space `S` on an input of length `n` is simulated in
two-quantifier alternating time by guessing windowed configurations
(`Turing.MultiTapeTM.Universal.Windowed`). The existential player writes the windowed state of the
universal machine after every `b = ⌊√(T W)⌋ + 1` steps, with `W = n + S + 1`, each trimmed to radius
`r = O(n + S)` (`Turing.MultiTapeTM.Universal.Windowed.stepS`). The certificate holds the states
after `0, 1, …, T / b + 1` blocks, which is `T / b + 2` states of `O(r)` bits each. The last of them
has simulated at least `T` steps, so it holds the final configuration. The certificate has
`O(T r / b + r) = O(√(T W) + W)` bits. The additive `W` is a configuration of `O(n + S)` bits, which
the certificate must hold however short the run, and it exceeds `√(T W)` exactly when `W > T`. The
universal player picks one block, and the verifier recomputes it by the windowed simulation in time
`O(b log b + r)`, where recomputing it step by step costs `O(b · (n + S))`. Soundness needs nothing
about the guessed states: trimming is sound for every radius
(`Turing.MultiTapeTM.Universal.Windowed.represents_trimWin`), so a chain that ends with the output
`1` has simulated the machine correctly.

The hypothesis of the theorem keeps the additive terms: besides `√(t (n + s)) · log (t (n + s))`
it asks for `s`, the last configuration in the certificate, and for `n log n`, the cost of the first
block, which cuts the initial windows.

**Relation to the textbook bound `Σ₂TIME(√(t s))`.** The hypothesis implies the textbook bound
`√(t s) · log (t s) = O(τ)` up to a logarithm when `n ≤ s ≤ t`: then `√(t (n + s)) = O(√(t s))`,
and the additive terms are absorbed, since `s ≤ √(t s)` and `n log n ≤ s log s`. Without `s ≤ t`
the additive terms can dominate: for `t n = n` and `s n = n⁴` the term `s` exceeds
`√(t s) · log (t s)`. (A machine that runs in time `t` visits at most `t + 1` cells, so a larger `s`
buys nothing, but this file does not prove that reduction.)

The bound is for a machine that reads its own instance. A machine that reads a virtual input, such
as a padded one, is simulated by `Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`, whose block
check steps the universal machine and costs `O(b · (n + S))` for a block.

## Main results

* `Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed`: `TISP(t, s) ⊆ Σ₂TIME(τ)` whenever
  `(√((t + 1)(n + s + 1)) + 1) (log ((t + 1)(n + s + 1)) + 2) + (n + 1)(log n + 1) + s = O(τ)`.
* `Cslib.Complexity.TISP_pow_twelve_subset_SigmaTwoTIME`: `TISP(n¹², n²) ⊆ Σ₂TIME(n⁸)`, the
  Arora–Barak instance.

## References

* [R. Kannan, *Towards Separating Nondeterminism from Determinism*][Kannan1984]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
  _root_.Turing.MultiTapeTM.Universal.Windowed ComputableInO

/-! ### The certificate: the block length and the trimming radius -/

/-- **The certificate word** for the block length `b` and the trimming radius `r`: `1^b 0 1^r`. -/
private def cert (b r : ℕ) : List Bool := List.replicate b true ++ false :: List.replicate r true

private lemma leadingTrues_cert (b r : ℕ) : leadingTrues (cert b r) = b :=
  leadingTrues_replicate_append b _

private lemma leadingTrues_cert_reverse (b r : ℕ) : leadingTrues (cert b r).reverse = r := by
  have h : (cert b r).reverse = List.replicate r true ++ false :: List.replicate b true := by
    simp [cert]
  rw [h, leadingTrues_replicate_append]

private lemma length_cert (b r : ℕ) : (cert b r).length = b + 1 + r := by
  simp [cert]; omega

/-- The leading `true`s of the reverse, in linear time. -/
private lemma leadRev_inO : ComputableInO (fun w : List Bool => leadingTrues w.reverse) encBits
    encUnary (fun w => (encBits w).length) (fun w => (encBits w).length) :=
  leadingTrues_inO.comp_linear ComputableInDegree.bitsReverse.inO_one

/-! ### The verifier -/

/-- The states of the verifier: nothing yet, or windows with the symbols emitted so far. -/
private abbrev VState := Option Sol

/-- The encoding of the states of the verifier. -/
private abbrev eVS : VState ↪ List Bool := encOption eSol

/-- **A step of the verifier**: from nothing, the initial windows; from windows, a block trimmed to
the radius `r`. The block length `b` and the radius `r` are the leading `true`s of the certificate
word and of its reverse. -/
private def nextW (d : Desc) (q : List ℕ × (VState × List Bool)) : VState :=
  q.2.1.elim (some (initWin d q.1, [])) fun s =>
    some (stepS d (leadingTrues q.2.2) (leadingTrues q.2.2.reverse) s)

/-- **The final test**: the symbols emitted are the bit `1`. -/
private def goalW (q : List ℕ × VState) : Bool := q.2.elim false fun s => decide ([1] = s.2)

/-- After `j + 1` steps from nothing, the verifier holds `j` trimmed blocks of the initial
windows. -/
private lemma iterate_nextW (d : Desc) (p : List ℕ) (bw : List Bool) (j : ℕ) :
    (fun s => nextW d (p, (s, bw)))^[j + 1] none =
      some ((stepS d (leadingTrues bw) (leadingTrues bw.reverse))^[j] (initWin d p, [])) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

/-- The same, for the certificate `cert b r`. -/
private lemma iterate_nextW_cert (d : Desc) (p : List ℕ) (b r j : ℕ) :
    (fun s => nextW d (p, (s, cert b r)))^[j + 1] none =
      some ((stepS d b r)^[j] (initWin d p, [])) := by
  rw [iterate_nextW, leadingTrues_cert, leadingTrues_cert_reverse]

/-- The cost of a step of the verifier: the initial windows, or a step. -/
private noncomputable def Tn (d : Desc) (q : List ℕ × (VState × List Bool)) : ℕ :=
  (encProd (encList encUnary) (encProd eVS encBits) q).length +
    q.2.1.elim (Tini d q.1) fun s =>
      Tstep ⟨(d, leadingTrues q.2.2, s.1), leadingTrues q.2.2.reverse, s.2⟩

/-- **A step of the verifier**, within the cost of the initial windows or of the step. -/
private theorem nextW_inO (d : Desc) : ComputableInO (fun q => (nextW d q, true))
    (encProd (encList encUnary) (encProd eVS encBits)) (encProd eVS encBool) (Tn d) (Tn d) := by
  -- the input, rearranged
  have h₁ := fst (encList encUnary) (encProd eVS encBits)
  have h₂ := (snd (encList encUnary) (encProd eVS encBits)).fst'
  have h₃ := (snd (encList encUnary) (encProd eVS encBits)).snd'
  have hre := (h₁.prod h₃).prod h₂
  -- nothing yet: the initial windows
  have hi := (initWin_inO d).comp' (fst (encList encUnary) encBits)
  have hs := hi.prod (const (encIn := encProd (encList encUnary) encBits)
    (encMid := encList encUnary) ([] : List ℕ))
  have hf := (some'.comp_linear hs).prod
    (const (encIn := encProd (encList encUnary) encBits) (encMid := encBool) true)
  -- windows: a step
  have hbw := (fst (encProd (encList encUnary) encBits) eSol).snd'
  have hd := const (encIn := encProd (encProd (encList encUnary) encBits) eSol)
    (encMid := eDesc) d
  have hb := leadingTrues_inO.comp_linear hbw
  have hr := leadRev_inO.comp_linear hbw
  have hw := (snd (encProd (encList encUnary) encBits) eSol).fst'
  have ho := (snd (encProd (encList encUnary) encBits) eSol).snd'
  have ha := eStepIn_mk_inO (hd.prod (hb.prod hw)) hr ho
  have hst := stepCore_inO.comp' ha
  have hg := (some'.comp_linear hst).prod
    (const (encIn := encProd (encProd (encList encUnary) encBits) eSol) (encMid := encBool) true)
  have h := (optionElimSnd hf hg).comp' hre
  refine (h.of_enc_eq (g := fun q => (nextW d q, true)) fun q => ?_).weaken ?_ ?_
  · rcases q with ⟨p, _ | s, bw⟩ <;> rfl
  all_goals
    refine ⟨20, fun q => ?_⟩
    rcases q with ⟨p, _ | s, bw⟩ <;>
    · simp only [Tn, Function.comp_apply, Option.elim_none, Option.elim_some, length_encProd,
        encOption_none, encOption_some, List.length_cons, List.length_nil, encBits_apply]
      omega

/-- **The final test**, in linear time. -/
private theorem goalW_inO : ComputableInO goalW (encProd (encList encUnary) eVS) encBool
    (fun q => (encProd (encList encUnary) eVS q).length)
    (fun q => (encProd (encList encUnary) eVS q).length) := by
  have hf := const (encIn := encList encUnary) (encMid := encBool) false
  have hg : ComputableInO (fun z : List ℕ × Sol => decide ([1] = z.2.2))
      (encProd (encList encUnary) eSol) encBool
      (fun z => (encProd (encList encUnary) eSol z).length)
      (fun z => (encProd (encList encUnary) eSol z).length) :=
    computableInO_decide_one_eq_output (encList encUnary) eWin
  have h := optionElimSnd hf hg
  refine (h.of_enc_eq (g := goalW) fun q => ?_).mono 4 (fun q => ?_) fun q => ?_
  · rcases q with ⟨p, _ | s⟩ <;> rfl
  all_goals
    rcases q with ⟨p, _ | s⟩ <;>
    · simp only [Option.elim_none, Option.elim_some, length_encProd, encOption_none,
        encOption_some, List.length_cons, List.length_nil]
      omega

private lemma length_eQ (p : List ℕ) (o : VState) (bw : List Bool) :
    (encProd (encList encUnary) (encProd eVS encBits) (p, o, bw)).length =
      2 * (encList encUnary p).length + 1 + (2 * (eVS o).length + 1 + bw.length) := by
  simp only [length_encProd, encBits_apply]

private lemma length_eVS_some (s : Sol) : (eVS (some s)).length = (eSol s).length + 1 := by
  simp only [encOption_some, List.length_cons]

/-! ### The windowed speedup for a machine on its own instance -/

/-- The symbols of a word of bits are at most `1`. -/
private lemma listMax_map_eBit_le (y : List Bool) : listMax id (y.map eBit) ≤ 1 :=
  listMax_le fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    cases b <;> decide

/-- **Honest runs of the simulation.** Along the simulation of the description of a machine within
the space `s`, the configuration is encoded within `O(s + log n)` bits, the input head stays on the
input, and the symbols emitted are the machine's output. -/
private lemma honest_run {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (M : MultiTapeTM k Bool State) {y : List Bool} {b : Bool} {T s : ℕ}
    (hM : M.ComputesInTimeAndSpace y [b] T s) (j : ℕ) :
    (eCfg (Windowed.run (desc eS eBit M) (y.map eBit) j (init (desc eS eBit M))).1).length ≤
        (12 * descLen (desc eS eBit M) + 40) * (s + (encNat y.length).length + 2) ∧
      (Windowed.run (desc eS eBit M) (y.map eBit) j (init (desc eS eBit M))).1.inputPos ≤
        y.length + 1 ∧
      (Windowed.run (desc eS eBit M) (y.map eBit) j (init (desc eS eBit M))).2 =
        (M.runFrom (M.initCfg y) j).output.map eBit := by
  obtain ⟨h₁, -, h₃⟩ := honest_bounds eS M hM j
  exact ⟨h₁, h₃, congrArg Prod.fst (simulate_desc eS eBit M y j)⟩

/-- **The windowed speedup.** A machine that decides `g` within time `T` and space `S` gives
`{a | g a} ∈ Σ₂TIME(τ)` whenever `(√(T W) + 1)(log (T W + 1) + 2) + (n + 1)(log n + 1) + S`
is `O(τ)`, for `W = n + S + 1`. -/
private theorem mem_SigmaTwoTIME_of_windowedRun {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {State : Type} [Finite State]
    {M : MultiTapeTM k Bool State} {g : α → Bool} {T S : α → ℕ}
    (hM : ∀ a, M.ComputesInTimeAndSpace (enc a) [g a] (T a) (S a)) {τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ a, (Nat.sqrt (T a * ((enc a).length + S a + 1)) + 1) *
        (Nat.log 2 (T a * ((enc a).length + S a + 1) + 1) + 2) +
        ((enc a).length + 1) * ((enc a).length.size + 1) + S a ≤ C * τ (enc a).length + C) :
    {a | g a = true} ∈ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨eS⟩ : Nonempty (State ↪ ℕ) :=
    ⟨(Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding⟩
  -- what the description satisfies; it is then left abstract
  have hcfg := fun a J => (honest_run eS M (hM a) J).imp_right And.left
  have hout (a : α) (J : ℕ) : (Windowed.run (desc eS eBit M) ((enc a).map eBit) J
      (init (desc eS eBit M))).2 <+: [eBit (g a)] := by
    rw [(honest_run eS M (hM a) J).2.2]
    simpa using ((hM a).output_runFrom_prefix J).map eBit
  have hfin (a : α) {J : ℕ} (hJ : T a ≤ J) : (Windowed.run (desc eS eBit M) ((enc a).map eBit) J
      (init (desc eS eBit M))).2 = [eBit (g a)] := by
    rw [(honest_run eS M (hM a) J).2.2, ((hM a).runFrom_of_le hJ).2]
    rfl
  generalize desc eS eBit M = d at hcfg hout hfin
  have hP : ComputableInO (fun a => (enc a).map eBit) enc (encList encUnary)
      (fun a => (enc a).length) (fun a => (enc a).length) :=
    computableInO_map_eBit.comp_linear (ComputableInO.of_eq (encMid := encBits) fun _ => rfl)
  -- the constants
  obtain ⟨IK, hIK⟩ : ∃ x, x = initK (descLen d) := ⟨_, rfl⟩
  obtain ⟨SK, hSK⟩ : ∃ x, x = stepK (descLen d) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x, x = 200 * (descLen d + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨KR, hKR⟩ : ∃ x, x = 24 * descLen d + 82 := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ x, x = 10 * (IK + SK + A2 + 20) * (KR + 1) := ⟨_, rfl⟩
  have hKf₀ : 10 + KR + IK ≤ Kf := by
    rw [hKf]; nlinarith [Nat.zero_le (IK * KR), Nat.zero_le (SK * KR), Nat.zero_le (A2 * KR)]
  have hKf₁ : 12 + 2 * A2 * KR + KR + SK * (1 + KR) ≤ Kf := by
    rw [hKf]; nlinarith [Nat.zero_le (IK * KR), Nat.zero_le (SK * KR), Nat.zero_le (A2 * KR)]
  have hKf₂ : 8 + A2 * KR ≤ Kf := by
    rw [hKf]; nlinarith [Nat.zero_le (IK * KR), Nat.zero_le (SK * KR), Nat.zero_le (A2 * KR)]
  have hKf₃ : 3 + 11 * KR + 6 * A2 * KR ≤ Kf := by
    rw [hKf]; nlinarith [Nat.zero_le (IK * KR), Nat.zero_le (SK * KR), Nat.zero_le (A2 * KR)]
  refine mem_SigmaTwoTIME_of_chain (eS := eVS) (t := τ) (s₀ := none)
    (next := nextW d) hP (nextW_inO d) goalW_inO ?_ ⟨2 * Kf * (C + 1), fun a ha => ?_⟩
  · -- soundness: a chain that ends with the output `1` has simulated the machine
    intro a bw m h
    rcases m with _ | j
    · simp [goalW] at h
    · rw [iterate_nextW] at h
      simp only [goalW, Option.elim_some, decide_eq_true_eq] at h
      rw [(stepS_iterate_initWin d _ _ _ j).2] at h
      have hp := hout a (j * leadingTrues bw)
      rw [← h] at hp
      have heq : [1] = [eBit (g a)] := hp.eq_of_length (by simp)
      change g a = true
      cases hga : g a
      · rw [hga] at heq; exact absurd heq (by decide)
      · rfl
  -- completeness: the honest chain
  have ha : g a = true := ha
  obtain ⟨n, hn⟩ : ∃ n, n = (enc a).length := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = n + S a + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (12 * descLen d + 40) * (S a + (encNat (enc a).length).length + 2) :=
    ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = n + 1 + E := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.sqrt (T a * W) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T a / b + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  -- the honest states
  have hx := listMax_map_eBit_le (enc a)
  have hcfgE : ∀ J, (eCfg (Windowed.run d ((enc a).map eBit) J (init d)).1).length ≤ E ∧
      (Windowed.run d ((enc a).map eBit) J (init d)).1.inputPos ≤ ((enc a).map eBit).length + 1 :=
    fun J => ⟨(hcfg a J).1.trans hE.ge, by rw [List.length_map]; exact (hcfg a J).2⟩
  have hrE : ((enc a).map eBit).length + 1 + E ≤ r := by rw [List.length_map]; omega
  have hinv := honest_winv d ((enc a).map eBit) b hx hcfgE hrE
  have hsmall (j : ℕ) : (encList encUnary
      ((stepS d b r)^[j] (initWin d ((enc a).map eBit), [])).2).length ≤ 3 := by
    rw [(stepS_iterate_initWin d _ b r j).2]
    have hp := hout a (j * b)
    have hl := hp.length_le
    have h := length_encList_le encUnary (Windowed.run d ((enc a).map eBit) (j * b) (init d)).2
      (b := 1) fun v hv => by
        have := List.mem_singleton.mp (hp.subset hv)
        rw [encUnary_apply, List.length_replicate, this]
        cases g a <;> decide
    simp only [List.length_singleton] at hl
    have : (Windowed.run d ((enc a).map eBit) (j * b) (init d)).2.length * (2 * 1 + 1) ≤ 3 := by
      omega
    omega
  have hsol (j : ℕ) : (eSol ((stepS d b r)^[j] (initWin d ((enc a).map eBit), []))).length ≤
      A2 * (r + 1) := by
    rw [hA2]; exact length_eSol_le (hinv j) (hsmall j)
  -- the numbers
  have hPx : (encList encUnary ((enc a).map eBit)).length ≤ 3 * n := by
    rw [hn]; exact length_encList_map_eBit_le (enc a)
  have hsq : T a * W < b * b := by rw [hb]; exact Nat.lt_succ_sqrt (T a * W)
  have hdiv : T a / b * b ≤ T a := Nat.div_mul_le_self _ _
  have hqW : T a / b * W ≤ b := by
    have h1 : T a / b * W * b < b * b := by
      calc T a / b * W * b = T a / b * b * W := by ring
        _ ≤ T a * W := Nat.mul_le_mul_right _ hdiv
        _ < b * b := hsq
    exact (Nat.lt_of_mul_lt_mul_right h1).le
  have hTmb : T a ≤ m * b := by
    have h₁ := Nat.div_add_mod (T a) b
    have h₂ := Nat.mod_lt (T a) (show 0 < b by omega)
    rw [hm]
    linarith
  have hrW : r + 1 ≤ KR * W := by
    have h₁ := length_encNat_le (enc a).length
    have h₂ : E ≤ (12 * descLen d + 40) * (2 * W) := by
      rw [hE]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hKR]
    linarith
  -- the budget
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = b * (Nat.log 2 b + 2) + W + (n + 1) * (n.size + 1) := ⟨_, rfl⟩
  have hbl : b ≤ b * (Nat.log 2 b + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hbΦ : b ≤ Φ := by omega
  have hblΦ : b * (Nat.log 2 b + 2) ≤ Φ := by omega
  have hWΦ : W ≤ Φ := by omega
  have hnΦ : n ≤ Φ := by omega
  have hPΦ : (n + 1) * (n.size + 1) ≤ Φ := by omega
  have hΦ1 : 1 ≤ Φ := by omega
  have hrΦ : r + 1 ≤ KR * Φ := hrW.trans (Nat.mul_le_mul_left _ hWΦ)
  have hΦτ : Φ ≤ 2 * (C * τ n + C) := by
    have hCa := hC a
    rw [← hn] at hCa
    rw [← hW] at hCa
    rw [← hb] at hCa
    have hlog : Nat.log 2 b ≤ Nat.log 2 (T a * W + 1) :=
      Nat.log_mono_right (by rw [hb]; have := Nat.sqrt_le_self (T a * W); omega)
    have h₁ : b * (Nat.log 2 b + 2) ≤ b * (Nat.log 2 (T a * W + 1) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : n + 1 ≤ (n + 1) * (n.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hfinal : ∀ c X, X ≤ c * Φ → c ≤ Kf →
      X ≤ 2 * Kf * (C + 1) * τ (enc a).length + 2 * Kf * (C + 1) := by
    intro c X hX hc
    rw [← hn]
    have h₁ : X ≤ Kf * Φ := hX.trans (Nat.mul_le_mul_right _ hc)
    have h₂ := Nat.mul_le_mul_left Kf hΦτ
    have h₃ := Nat.zero_le (Kf * τ n)
    nlinarith
  refine ⟨cert b r, m + 1, ?_, fun i hi => ?_, ?_, ?_⟩
  · -- the chain accepts
    rw [iterate_nextW_cert]
    simp only [goalW, Option.elim_some]
    rw [(stepS_iterate_initWin d _ b r m).2, hfin a hTmb, ha]
    rfl
  · -- a step of the chain
    rcases i with _ | j
    · -- the initial windows
      refine hfinal (10 + KR + IK) _ ?_ hKf₀
      simp only [Function.iterate_zero_apply, Tn, Option.elim_none, length_eQ, encOption_none,
        List.length_nil, length_cert]
      have hini := honest_init_cost d (enc a)
      rw [← hn, ← hIK] at hini
      have h₁ := Nat.mul_le_mul_left IK hPΦ
      linarith
    · -- a block
      refine hfinal (12 + 2 * A2 * KR + KR + SK * (1 + KR)) _ ?_ hKf₁
      rw [iterate_nextW_cert]
      simp only [Tn, Option.elim_some, leadingTrues_cert, leadingTrues_cert_reverse, length_eQ,
        length_eVS_some, length_cert]
      have hst := honest_step_cost d hb1 (hinv j) (hsmall j)
      rw [← hSK] at hst
      have h₁ : b * (Nat.log 2 b + 2) + r + 1 ≤ (1 + KR) * Φ := by linarith
      have h₂ := Nat.mul_le_mul_left SK h₁
      have h₃ := Nat.mul_le_mul_left A2 hrΦ
      have h₄ := hsol j
      linarith
  · -- the final test
    refine hfinal (8 + A2 * KR) _ ?_ hKf₂
    rw [iterate_nextW_cert, length_encProd, length_eVS_some]
    have h₁ := Nat.mul_le_mul_left A2 hrΦ
    have h₂ := hsol m
    dsimp only
    linarith
  · -- the certificate
    refine hfinal (3 + 11 * KR + 6 * A2 * KR) _ ?_ hKf₃
    rw [length_encProd, encBits_apply, length_cert]
    have hl := length_encList_le eVS ((List.range (m + 1)).map fun i =>
        (fun s => nextW d ((enc a).map eBit, (s, cert b r)))^[i + 1] none)
      (b := A2 * (r + 1) + 1) fun v hv => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
        rw [iterate_nextW_cert, length_eVS_some]
        have := hsol i
        omega
    rw [List.length_map, List.length_range] at hl
    have hq : T a / b * (r + 1) ≤ KR * b :=
      calc T a / b * (r + 1) ≤ T a / b * (KR * W) := Nat.mul_le_mul_left _ hrW
        _ = KR * (T a / b * W) := by ring
        _ ≤ KR * b := Nat.mul_le_mul_left _ hqW
    have hmr' : (m + 1) * (r + 1) = T a / b * (r + 1) + 2 * (r + 1) := by rw [hm]; ring
    have hmr : (m + 1) * (r + 1) ≤ 3 * KR * Φ := by
      have h₁ := Nat.mul_le_mul_left KR hbΦ
      have h₂ := Nat.mul_le_mul_left KR hWΦ
      linarith
    have hm1 : m + 1 ≤ (m + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h₁ := Nat.mul_le_mul_left A2 hmr
    dsimp only at hl ⊢
    linarith

/-! ### `TISP(t, s) ⊆ Σ₂TIME(√((t + 1)(n + s + 1)) · log)` -/

/-- The square root of a multiple of a square. -/
private lemma sqrt_mul_sq_add_one_le (K N : ℕ) (hK : 1 ≤ K) :
    Nat.sqrt (K ^ 2 * N) + 1 ≤ K * (Nat.sqrt N + 1) := by
  refine Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr ?_)
  have h := Nat.lt_succ_sqrt' N
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

/-- The logarithm of a product. -/
private lemma log_mul_le (K N : ℕ) (hK : K ≠ 0) (hN : N ≠ 0) :
    Nat.log 2 (K * N) ≤ Nat.log 2 K + Nat.log 2 N + 1 := by
  have h := Nat.size_mul_le K N
  rw [Nat.size_eq_log_two_add_one (Nat.mul_ne_zero hK hN), Nat.size_eq_log_two_add_one hK,
    Nat.size_eq_log_two_add_one hN] at h
  omega

/-- **A windowed speedup step toward the textbook `TISP(t, s) ⊆ Σ₂TIME(√(t s))`** of
[Kannan1984] and [AroraBarak09, §5.4], not that statement: `TISP(t, s) ⊆ Σ₂TIME(τ)` whenever
`(√((t + 1)(n + s + 1)) + 1)(log ((t + 1)(n + s + 1)) + 2) + (n + 1)(log n + 1) + s = O(τ)`, so the
bound has a logarithmic factor, and the additive terms `s` (the last configuration in the
certificate) and `n log n` (the initial windows) are part of the hypothesis. For `n ≤ s ≤ t` they
are absorbed, and the hypothesis is `√(t s) · log (t s) = O(τ)`, the textbook bound up to the
logarithm. Without `s ≤ t` they can dominate: for `t n = n` and `s n = n⁴` the term `s` exceeds
`√(t s) · log (t s)`. The exact `√(t s)` bound is open in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896). A problem decidable within
time `O(t)` and work space `O(s)` simultaneously reads its own instance of length `n`; a machine on
a virtual input is simulated by `mem_SigmaTwoTIME_of_virtualRun`. -/
theorem TISP_subset_SigmaTwoTIME_windowed {α : Type} {enc : α ↪ List Bool} {t s τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ n, (Nat.sqrt ((t n + 1) * (n + s n + 1)) + 1) *
      (Nat.log 2 ((t n + 1) * (n + s n + 1)) + 2) + (n + 1) * (n.size + 1) + s n ≤
        C * τ n + C) :
    TISP enc t s ⊆ SigmaTwoTIME enc τ := by
  obtain ⟨C, hC⟩ := hτ
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  have hset : A = {a | indicator A a = true} := Set.ext (indicator_eq_iff.mp rfl)
  rw [hset]
  obtain ⟨K, hK⟩ : ∃ K, K = c + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = K * (K ^ 2 + 4) := ⟨_, rfl⟩
  refine mem_SigmaTwoTIME_of_windowedRun (g := indicator A) (M := M)
    (T := fun a => c * (t (enc a).length + 1)) (S := fun a => c * (s (enc a).length + 1))
    (fun a => hM a) ⟨Q * (C + 1) + K, fun a => ?_⟩
  generalize (enc a).length = n
  obtain ⟨N, hN⟩ : ∃ N, N = (t n + 1) * (n + s n + 1) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK1 : 1 ≤ K := by omega
  -- the product `T W`
  have hTW : c * (t n + 1) * (n + c * (s n + 1) + 1) ≤ K ^ 2 * N := by
    rw [hN]
    have h₁ : c * (t n + 1) ≤ K * (t n + 1) := Nat.mul_le_mul_right _ (by omega)
    have h₂ : n + c * (s n + 1) + 1 ≤ K * (n + s n + 1) := by
      rw [hK]; nlinarith [Nat.zero_le (c * n)]
    calc c * (t n + 1) * (n + c * (s n + 1) + 1)
        ≤ K * (t n + 1) * (K * (n + s n + 1)) := Nat.mul_le_mul h₁ h₂
      _ = K ^ 2 * ((t n + 1) * (n + s n + 1)) := by ring
  have hsq : Nat.sqrt (c * (t n + 1) * (n + c * (s n + 1) + 1)) + 1 ≤ K * (Nat.sqrt N + 1) :=
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt hTW) 1).trans (sqrt_mul_sq_add_one_le K N hK1)
  have hlog : Nat.log 2 (c * (t n + 1) * (n + c * (s n + 1) + 1) + 1) + 2 ≤
      (K ^ 2 + 4) * (Nat.log 2 N + 2) := by
    have h₁ : c * (t n + 1) * (n + c * (s n + 1) + 1) + 1 ≤ (K ^ 2 + 1) * N := by linarith
    have h₂ := Nat.log_mono_right (b := 2) h₁
    have h₃ := log_mul_le (K ^ 2 + 1) N (by omega) (by omega)
    have h₄ : Nat.log 2 (K ^ 2 + 1) < K ^ 2 + 1 :=
      Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    have h₅ := Nat.zero_le (K ^ 2 * Nat.log 2 N)
    nlinarith
  have hmain : (Nat.sqrt (c * (t n + 1) * (n + c * (s n + 1) + 1)) + 1) *
      (Nat.log 2 (c * (t n + 1) * (n + c * (s n + 1) + 1) + 1) + 2) ≤
        Q * ((Nat.sqrt N + 1) * (Nat.log 2 N + 2)) := by
    calc _ ≤ K * (Nat.sqrt N + 1) * ((K ^ 2 + 4) * (Nat.log 2 N + 2)) := Nat.mul_le_mul hsq hlog
      _ = Q * ((Nat.sqrt N + 1) * (Nat.log 2 N + 2)) := by rw [hQ]; ring
  have hCn := hC n
  rw [← hN] at hCn
  have hQ1 : K ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have f₁ := Nat.mul_le_mul_left Q hCn
  have f₂ : (n + 1) * (n.size + 1) ≤ Q * ((n + 1) * (n.size + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have f₃ : c * s n ≤ Q * s n := Nat.mul_le_mul_right _ (by omega)
  have f₄ := Nat.zero_le (Q * τ n)
  have f₅ := Nat.zero_le (K * τ n)
  nlinarith

/-- **Arora–Barak's instance of the speedup: `TISP(n¹², n²) ⊆ Σ₂TIME(n⁸)`**, the inclusion used in
the proof of `NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})` ([AroraBarak09], §5.4). It targets the library's
verifier-form `SigmaTwoTIME` and visited-cell `TISP`, not the source's alternating machines and
ever-nonblank space (row 5.14.1 of `results/arora-barak-2007.md`, tracked in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896)). The windowed speedup
gives `Σ₂TIME(n⁷ log n)`, which the exponent `8` absorbs. -/
theorem TISP_pow_twelve_subset_SigmaTwoTIME {α : Type} {enc : α ↪ List Bool} :
    TISP enc (fun n => (n + 1) ^ 12) (fun n => (n + 1) ^ 2) ⊆
      SigmaTwoTIME enc (fun n => (n + 1) ^ 8) := by
  refine TISP_subset_SigmaTwoTIME_windowed ⟨53, fun n => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = n + 1 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by omega
  have h₁₂ : x ^ 12 + 1 ≤ 2 * x ^ 12 := by have := Nat.one_le_pow 12 x hx1; omega
  have h₂ : n + x ^ 2 + 1 ≤ 2 * x ^ 2 := by
    have : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
    omega
  have hM : ((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1) ≤ (2 * x ^ 7) ^ 2 :=
    calc ((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1)
        ≤ (2 * x ^ 12) * (2 * x ^ 2) := by rw [← hx]; exact Nat.mul_le_mul h₁₂ h₂
      _ = (2 * x ^ 7) ^ 2 := by ring
  have hsqrt : Nat.sqrt (((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1)) ≤ 2 * x ^ 7 :=
    (Nat.sqrt_le_sqrt hM).trans_eq (Nat.sqrt_eq' _)
  have hlog : Nat.log 2 (((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1)) < 14 * x + 2 := by
    refine Nat.log_lt_of_lt_pow (by positivity) ?_
    have h₃ : x ^ 14 < (2 ^ x) ^ 14 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    calc ((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1) ≤ (2 * x ^ 7) ^ 2 := hM
      _ = 4 * x ^ 14 := by ring
      _ < 4 * (2 ^ x) ^ 14 := by omega
      _ = 2 ^ (14 * x + 2) := by rw [← pow_mul, pow_add]; ring
  have hx7 : 1 ≤ x ^ 7 := Nat.one_le_pow 7 x hx1
  have hx8 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right hx1 (by decide)
  have hprod : (Nat.sqrt (((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1)) + 1) *
      (Nat.log 2 (((n + 1) ^ 12 + 1) * (n + (n + 1) ^ 2 + 1)) + 2) ≤ (3 * x ^ 7) * (17 * x) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsize : n.size + 1 ≤ x := by
    have := Nat.size_le_self n; omega
  have hnn : (n + 1) * (n.size + 1) ≤ x ^ 2 := by rw [← hx, sq]; exact Nat.mul_le_mul le_rfl hsize
  have h51 : (3 * x ^ 7) * (17 * x) = 51 * x ^ 8 := by ring
  rw [← hx] at *
  omega

end Cslib.Complexity
