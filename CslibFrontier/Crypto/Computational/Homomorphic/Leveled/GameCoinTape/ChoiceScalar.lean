/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.GameCoinTape.ChoiceBounds

/-!
# Resource bound on an allocated modular choice

The selector, compact link job and compact zero-link traversal have fixed polynomial overheads in
the primitive parameter. Only the linear external-input term depends on the adversary allocations.
Both the target public key and keys generated during the choice satisfy their original support laws.
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters

open Probability Turing.MultiTapeTM

private theorem length_choice_le (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
    (pk tape : List Bool) (hpk : pk.length ≤ K) (htape : tape.length ≤
      modLeveledChooseCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh) :
    (encModLeveledChoiceReplay ⟨prepare m qCh qGu, pk, tape⟩).length ≤
      64 * (m.resourceSize K L + modLeveledGameCoinBudget m.indexCoins m.depth m.capacity
        m.keyCoins m.encCoins qCh qGu) := by
  have hm := m.length_le_resourceSize K L
  simp only [encModLeveledChoiceReplay_apply, encModLeveledChoiceReplayFields, length_encProd,
    encModLeveledGameParameters_apply, encModLeveledGameParametersFields, prepare, encUnary_apply,
    encBits_apply, List.length_replicate]
  unfold modLeveledGameCoinBudget leveledGuessCoinBudget modLeveledChooseCoinBudget
  unfold modLeveledChooseCoinBudget at htape
  dsimp only [ModLeveledPrimitiveParameters.resourceSize] at hm ⊢
  omega

/-- A single polynomial chosen before the primitive and adversary callbacks bounds the overhead of
every branch. Time counts the participating key and encryption invocations. Workspace uses their
largest clock together with the external choice workspace. -/
theorem exists_choiceCost_le_of_allocated (P Q R : ℕ → ℕ)
    (hP : PolynomiallyBounded P) (hmP : Monotone P)
    (hQ : PolynomiallyBounded Q) (hmQ : Monotone Q)
    (hR : PolynomiallyBounded R) (hmR : Monotone R) :
    ∃ F : ℕ → ℕ, PolynomiallyBounded F ∧ Monotone F ∧
      ∀ (m : ModLeveledPrimitiveParameters) (qCh qGu K L : ℕ)
        (E : Scheme) (evalK : ℕ → List Bool → List Bool × List Bool)
        (evalE : (ℕ × List Bool × Bool) → List Bool → List Bool)
        (time : Bool) (HK : ℕ × List Bool → ℕ) (HE : (ℕ × List Bool × Bool) × List Bool → ℕ)
        (HC : (ℕ × List Bool) × List Bool → ℕ) (RK RE RC : ℕ)
        (target : List Bool × List Bool) (tape : List Bool),
      target ∈ (ProbComp.eval (E.keyGen m.n)).support →
      ProbComp.eval (E.keyGen m.n) = (BitString.uniformList m.keyCoins).map (evalK m.n) →
      (∀ k ∈ (ProbComp.eval (E.keyGen m.n)).support, k.1.length ≤ K ∧ k.2.length ≤ m.capacity) →
      (∀ pk : List Bool, pk.length ≤ K → ∀ bit, ProbComp.eval (E.encrypt m.n pk bit) =
        (BitString.uniformList m.encCoins).map (evalE (m.n, pk, bit)) ∧
        ∀ c ∈ (ProbComp.eval (E.encrypt m.n pk bit)).support, c.length ≤ L) →
      (∀ s : List Bool, s.length = m.keyCoins → HK (m.n, s) ≤ RK) →
      (∀ pk : List Bool, pk.length ≤ K → ∀ bit (s : List Bool), s.length = m.encCoins →
        HE ((m.n, pk, bit), s) ≤ RE) →
      (∀ artifact, (encPublicKey artifact).length ≤ publicKeyLengthBound m.depth m.capacity K L →
        ∀ s : List Bool, s.length = qCh → HC ((m.n, encPublicKey artifact), s) ≤ RC) →
      tape.length = modLeveledChooseCoinBudget m.indexCoins m.depth m.capacity m.keyCoins
        m.encCoins qCh →
      let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins
        qCh qGu
      choiceCost P Q R time evalK evalE HK HE HC ⟨prepare m qCh qGu, target.1, tape⟩ ≤
        256 * (F (m.resourceSize K L) + B + if time then (m.depth + 1) * RK +
          (m.depth * m.capacity + 1) * RE + RC else max RK (max RE RC)) := by
  let F := fun s : ℕ => s + P (32*s) + Q (32*(s+1)^2) + R (100*s^3)
  have hmono : Monotone F := by
    intro u v huv
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add huv (hmP (by gcongr)))
      (hmQ (by gcongr))) (hmR (by gcongr))
  refine ⟨F, by dsimp only [F]; fun_prop, hmono, ?_⟩
  intro m qCh qGu K L E evalK evalE time HK HE HC RK RE RC target tape
    htarget hkey hkeys henc hK hE hC hlen
  let p := prepare m qCh qGu
  let x : ChoiceInput := ⟨p, target.1, tape⟩
  let z := zeroInput x
  let j := p.zeroChoiceJob target.1 z.tape
  let keys := j.zeroKeys evalK
  let arg := p.zeroChoiceArg evalK evalE target.1 z.tape
  let k := m.resourceSize K L
  let B := modLeveledGameCoinBudget m.indexCoins m.depth m.capacity m.keyCoins m.encCoins qCh qGu
  let full := if time then (m.depth + 1) * RK + (m.depth * m.capacity + 1) * RE + RC
    else max RK (max RE RC)
  have hpk := (hkeys target htarget).1
  have hlen' : tape.length = 3*m.indexCoins + (m.depth*m.keyCoins +
      (m.depth*m.capacity*m.encCoins + qCh)) := hlen
  have hpay : z.tape.length = m.zeroLinkPrefix + p.chooseCoins := by
    change (((tape.drop m.indexCoins).drop m.indexCoins).drop m.indexCoins).length =
      m.depth * m.keyCoins + m.depth * m.capacity * m.encCoins + qCh
    simp only [List.length_drop]
    omega
  have hraw : (encModLeveledChoiceReplay x).length ≤ 64 * (k + B) :=
    length_choice_le m qCh qGu K L _ _ hpk hlen.le
  have hrawZ : (encModLeveledChoiceReplay z).length ≤ 64 * (k + B) :=
    length_choice_le m qCh qGu K L _ _ hpk (by
      change (((tape.drop m.indexCoins).drop m.indexCoins).drop m.indexCoins).length ≤ _
      simp only [List.length_drop]; omega)
  have hsel : P (encModLeveledSelectorInput (selectorInput x)).length ≤ P (32*k) :=
    hmP (length_selectorInput_le x K L)
  obtain ⟨hzsize, harg, hsuf, hmax⟩ := p.zeroChoice_bounds_of_allocated E evalK evalE K L
    target z.tape htarget hkey hkeys henc hpay
  have hzpoly : R (j.zeroSize evalK evalE) ≤ R (100*k^3) := by
    apply hmR
    convert hzsize using 1
    dsimp only [k, ModLeveledPrimitiveParameters.resourceSize, p, prepare]
    ring
  have hzk : j.zeroKeyMax HK ≤ RK := j.zeroKeyMax_le HK hK
  obtain ⟨hze, hzec⟩ := hmax HE RE hE
  have hzc : HC arg ≤ RC := hC _ harg _ hsuf
  let zeroCharge := if time then (m.depth + 1) * j.zeroKeyMax HK +
      (m.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys HE + HC arg
      else max (j.zeroKeyMax HK) (max (j.zeroLinkMax keys HE) (HC arg))
  have hz : zeroCharge ≤ 4 * full := by
    dsimp only [zeroCharge]
    change j.zeroLinkMax keys HE ≤ RE at hze
    change (m.depth + 1) * (j.zeroWidth keys + 1) * j.zeroLinkMax keys HE ≤
      4 * m.depth * m.capacity * RE at hzec
    cases time
    · simp only [full, Bool.false_eq_true, ite_false]
      have hm := max_le_max hzk (max_le_max hze hzc)
      omega
    · simp only [full, ite_true]
      have hk := Nat.mul_le_mul_left (m.depth + 1) hzk
      rw [Nat.add_mul, one_mul]
      nlinarith only [hzec, hk, hzc, Nat.zero_le ((m.depth + 1)*RK),
        Nat.zero_le (m.depth*m.capacity*RE), Nat.zero_le RE, Nat.zero_le RC]
  let front := (encModLeveledChoiceReplay x).length +
    P (encModLeveledSelectorInput (selectorInput x)).length
  change front + _ ≤ 256 * (F k + B + full)
  unfold choiceBranchCost
  change front + (if (selectorTag (selectorInput x)).1 then
    (if (selectorTag (selectorInput x)).2 then 0 else
      (encModLeveledChoiceReplay z).length + R (j.zeroSize evalK evalE) + zeroCharge)
    else Q _ + _) ≤ 256 * (F k + B + full)
  by_cases ht : (selectorTag (selectorInput x)).1 = true
  · rw [ite_eq_left ht]
    split
    · dsimp only [front, F]; omega
    · dsimp only [front, F]
      omega
  · rw [ite_eq_right ht]
    have hD := (positive_of_selectorTag (Bool.eq_false_of_not_eq_true ht)).1
    have hlinkKey (s : List Bool) (hs : s.length = m.keyCoins) :
        (evalK m.n s).1.length ≤ K ∧ (evalK m.n s).2.length ≤ m.capacity ∧ HK (m.n, s) ≤ RK := by
      have hsupport : evalK m.n s ∈ (ProbComp.eval (E.keyGen m.n)).support := by
        rw [hkey]
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨_, BitString.mem_support_uniformList_iff.mpr hs, rfl⟩
      exact ⟨(hkeys _ hsupport).1, (hkeys _ hsupport).2, hK _ hs⟩
    obtain ⟨hl, hk, hsize⟩ := linkJob_bounds_of_allocated x K L evalK HK RK hD hpk
      (by change 3*m.indexCoins + m.depth*m.keyCoins ≤ tape.length; omega) hlinkKey
    let q := Q ((encModLeveledChoiceJob (linkJob x)).length +
      listMax (fun t => (encProd encBits encBits (evalK m.n t)).length) (linkJob x).linkSeeds)
    have hq : q ≤ Q (32*(k+1)^2) := hmQ hsize
    let M := listMax (fun t => HK (m.n, t)) (linkJob x).linkSeeds
    have hl' : (linkJob x).linkSeeds.length = m.depth := hl
    have hk' : M ≤ RK := hk
    have hlc : (if time then (linkJob x).linkSeeds.length + 1 else 1) * M ≤ full := by
      rw [hl']
      cases time
      · simpa only [full, Bool.false_eq_true, ite_false, one_mul] using
          hk'.trans (le_max_left RK (max RE RC))
      · simp only [full, ite_true]
        exact (Nat.mul_le_mul_left (m.depth + 1) hk').trans (by omega)
    change front + (q + (if time then (linkJob x).linkSeeds.length + 1 else 1) * M) ≤ _
    dsimp only [front, F]
    omega

end Cslib.Crypto.Homomorphic.Leveled.ModLeveledGameParameters
