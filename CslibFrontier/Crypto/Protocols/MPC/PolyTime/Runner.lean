/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.PolyTime.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Fold
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level GMW Runners and Their Efficiency Certificates

Proof infrastructure for the uniform efficiency certificates of
`Cslib.Crypto.Protocols.MPC.PolyTime`. It compiles `xorPreludeCircuit` uniformly in polynomial
time, defines the word-level real runner `PolyTimeRunner.realRunWord` and simulator
`PolyTimeRunner.simRunWord` of the $\text{OT}_1^4$-hybrid GMW protocol family stage by stage
(Step 1 input sharing, Step 2 gates through `Step2Acc`, Step 3 output reconstruction through
`Step3Acc`), and proves `IsOraclePPTOn` / `IsPPTOn` for them. The shared stage definitions and
runner efficiency certificates are public for `Cslib.Crypto.Protocols.MPC.PolyTime.InputProgEquiv`
and `Cslib.Crypto.Protocols.MPC.PolyTime.Certificates`, while file-internal proof plumbing stays
`private`. Deterministic callbacks use plain
`ComputableInPolyTime` certificates on the complete encoded input. The monadic folds retain
support-quantified gate and output growth bounds for every prefix accumulator.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640), Section 7.3.3 (Construction 7.3.7, pp. 643–644),
  Section 7.3.4 (Theorem 7.3.11, p. 648), Section 7.5.1.2 (Definition 7.5.1, Eqs. 7.39–7.40,
  p. 696; p. 697), Section 7.5.2.1 (p. 703), Section 7.5.2.2 (Construction 7.5.8, p. 704),
  Section 7.5.2.3 (Construction 7.5.10, p. 706), and Section 7.5.2.4 (Theorem 7.5.12, p. 707).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Circuits Turing.MultiTapeTM

/-! ### Part 3: Uniform Polynomial-Time Compilation of `xorPreludeCircuit` -/

namespace XORPreludeCode

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

/-- Raw circuit code of `XORPrelude.xorBitAtCircuit coins c`. -/
private def xorBitAtCode (coins c : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  ([(.or, [c, c + coins]),
    (.and, [c, c + coins]),
    (.not, [(coins + coins) + 1]),
    (.and, [coins + coins, (coins + coins) + 2])],
   [(coins + coins) + 3])

private theorem code_xorBitAtCircuit (coins : ℕ) (c : Fin coins) :
    (XORPrelude.xorBitAtCircuit coins c).code = xorBitAtCode coins c.val := by
  simp [XORPrelude.xorBitAtCircuit, Program.appendXor, Circuit.code, Line.code, xorBitAtCode,
    Nat.add_comm]

/-- Raw circuit code of `XORPrelude.zeroBitStringCircuit w coins`. -/
private def zeroBitStringCode (w coins : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  ([(.const false, [])], List.replicate coins w)

private theorem code_zeroBitStringCircuit (w coins : ℕ) :
    (XORPrelude.zeroBitStringCircuit w coins).code = zeroBitStringCode w coins := by
  simp [XORPrelude.zeroBitStringCircuit, Circuit.code, Line.code, zeroBitStringCode]

/-- Raw circuit code of `XORPrelude.xorBitStringsCircuit coins`. -/
private def xorBitStringsCode (coins : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  bundleCode (coins + coins) 4 ((List.range coins).map (xorBitAtCode coins))

private theorem code_xorBitStringsCircuit (coins : ℕ) :
    (XORPrelude.xorBitStringsCircuit coins).code = xorBitStringsCode coins := by
  have hmap : (List.range coins).map (xorBitAtCode coins) =
      List.ofFn (fun c : Fin coins => (XORPrelude.xorBitAtCircuit coins c).code) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [code_xorBitAtCircuit]
  rw [XORPrelude.xorBitStringsCircuit, xorBitStringsCode, hmap,
    bundleCode_code (XORPrelude.xorBitAtCircuit coins) 4 (fun _ => rfl)]

/-- Raw circuit code of `XORPrelude.sumBlocksCircuit m coins`. -/
private def sumBlocksCode : (m coins : ℕ) → List (Boolean.Op × List ℕ) × List ℕ
  | 0, coins => zeroBitStringCode (0 * coins) coins
  | m + 1, coins =>
    compCode ((m + 1) * coins) (xorBitStringsCode coins)
      (appendCode ((m + 1) * coins)
        (compCode ((m + 1) * coins) (sumBlocksCode m coins)
          ([], List.range (m * coins)))
        ([], (List.range coins).map (fun c => c + coins * m)))

private theorem code_sumBlocksCircuit (m coins : ℕ) :
    (XORPrelude.sumBlocksCircuit m coins).code = sumBlocksCode m coins := by
  induction m with
  | zero =>
    simpa [XORPrelude.sumBlocksCircuit, sumBlocksCode] using
      code_zeroBitStringCircuit (0 * coins) coins
  | succ m ih =>
    have hw₁ :
        (Circuit.wiring Boolean.signature
          (Fin.castLE (Nat.mul_le_mul_right coins (Nat.le_succ m)))).code =
        ([], List.range (m * coins)) := by
      simpa using Circuit.code_wiring_eq_map (σ := Boolean.signature)
        (f := Fin.castLE (Nat.mul_le_mul_right coins (Nat.le_succ m))) (g := id) fun _ => rfl
    have hw₂ :
        (Circuit.wiring Boolean.signature
          (fun c : Fin coins => finProdFinEquiv (Fin.last m, c))).code =
        ([], (List.range coins).map (fun c => c + coins * m)) :=
      Circuit.code_wiring_eq_map fun c => by simp [finProdFinEquiv_apply_val]
    simp only [XORPrelude.sumBlocksCircuit, sumBlocksCode, ← compCode_code, ← appendCode_code,
      code_xorBitStringsCircuit, ih, hw₁, hw₂]

/-- Raw circuit code of a `m * width`-output wiring picking strided slices of width `width` at
offset `offset` with block stride `stride`. -/
private def extractSliceCode (m stride offset width : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  ([], (List.range (m * width)).map fun idx => (offset + idx % width) + stride * (idx / width))

/-- Raw circuit code of `XORPrelude.extractInputsCircuit m n coins`. -/
private def extractInputsCode (m n coins : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  extractSliceCode m (n + coins) 0 n

private theorem code_extractInputsCircuit (m n coins : ℕ) :
    (XORPrelude.extractInputsCircuit m n coins).code = extractInputsCode m n coins :=
  Circuit.code_wiring_eq_map fun idx => by
    simp [finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply]

/-- Raw circuit code of `XORPrelude.extractCoinsCircuit m n coins`. -/
private def extractCoinsCode (m n coins : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  extractSliceCode m (n + coins) n coins

private theorem code_extractCoinsCircuit (m n coins : ℕ) :
    (XORPrelude.extractCoinsCircuit m n coins).code = extractCoinsCode m n coins :=
  Circuit.code_wiring_eq_map fun idx => by
    simp [finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply]

/-- Raw circuit code of `xorPreludeCircuit m n coins`. -/
private def xorPreludeCode (m n coins : ℕ) : List (Boolean.Op × List ℕ) × List ℕ :=
  appendCode (m * (n + coins))
    (extractInputsCode m n coins)
    (compCode (m * (n + coins)) (sumBlocksCode m coins) (extractCoinsCode m n coins))

private theorem code_xorPreludeCircuit (m n coins : ℕ) :
    (xorPreludeCircuit m n coins).code = xorPreludeCode m n coins := by
  simp only [xorPreludeCircuit, xorPreludeCode, ← appendCode_code, ← compCode_code,
    code_extractInputsCircuit, code_sumBlocksCircuit, code_extractCoinsCircuit]

@[local fun_prop]
private theorem computableInPolyTime_xorBitAtCode {α : Type} {enc : α ↪ List Bool}
    {coins c : α → ℕ}
    (hcoins : ComputableInPolyTime coins enc encNat)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => xorBitAtCode (coins a) (c a)) enc encCode := by
  realize_ppt [xorBitAtCode]

@[local fun_prop]
private theorem computableInPolyTime_zeroBitStringCode {α : Type} {enc : α ↪ List Bool}
    {w coins : α → ℕ}
    (hw : ComputableInPolyTime w enc encNat)
    (hcoins : ComputableInPolyTime coins enc encUnary) :
    ComputableInPolyTime (fun a => zeroBitStringCode (w a) (coins a)) enc encCode := by
  realize_ppt [zeroBitStringCode]

@[local fun_prop]
private theorem computableInPolyTime_xorBitStringsCode {α : Type} {enc : α ↪ List Bool}
    {coins : α → ℕ}
    (hcoins : ComputableInPolyTime coins enc encUnary) :
    ComputableInPolyTime (fun a => xorBitStringsCode (coins a)) enc encCode := by
  realize_ppt [xorBitStringsCode]

@[local fun_prop]
private theorem computableInPolyTime_sumBlocksCode {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) {coins : α → ℕ}
    (hcoins : ComputableInPolyTime coins enc encUnary) :
    ComputableInPolyTime (fun a => sumBlocksCode m (coins a)) enc encCode := by
  induction m with
  | zero => realize_ppt [sumBlocksCode]
  | succ m ih =>
    have hrange₁ : ComputableInPolyTime (fun a => List.range (m * coins a)) enc (encList encNat) :=
      (by realize_ppt : ComputableInPolyTime _ enc (encList encUnary)).reencodeList unary_to_binary
    dsimp only [sumBlocksCode]
    fun_prop

@[local fun_prop]
private theorem computableInPolyTime_extractSliceCode {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) {stride offset width : α → ℕ}
    (hstride : ComputableInPolyTime stride enc encNat)
    (hoffset : ComputableInPolyTime offset enc encNat)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime
      (fun a => extractSliceCode m (stride a) (offset a) (width a)) enc encCode := by
  realize_ppt [extractSliceCode]

private theorem computableInPolyTime_xorPreludeCode {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) {n coins : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encUnary) :
    ComputableInPolyTime (fun a => xorPreludeCode m (n a) (coins a)) enc encCode := by
  dsimp only [xorPreludeCode, extractInputsCode, extractCoinsCode]
  fun_prop

end XORPreludeCode

/-- Composing a polynomial-time constructible circuit family `C a` with `xorPreludeCircuit` yields
a polynomial-time constructible circuit family
`(C a).comp (xorPreludeCircuit m (n a) (coins a))`. -/
theorem computableInPolyTime_code_comp_xorPreludeCircuit {α : Type} {enc : α ↪ List Bool}
    (m : ℕ) {n coins k : α → ℕ}
    {C : (a : α) → Cslib.Circuits.Circuit Boolean.signature (m * n a + coins a) (m * k a)}
    (hn : ComputableInPolyTime n enc Turing.MultiTapeTM.encUnary)
    (hcoins : ComputableInPolyTime coins enc Turing.MultiTapeTM.encUnary)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc Boolean.encCode) :
    ComputableInPolyTime
      (fun a => ((C a).comp (xorPreludeCircuit m (n a) (coins a))).code)
      enc Boolean.encCode := by
  have hpre : ComputableInPolyTime (fun a => (xorPreludeCircuit m (n a) (coins a)).code)
      enc Boolean.encCode :=
    (XORPreludeCode.computableInPolyTime_xorPreludeCode m hn hcoins).of_enc_eq
      fun a => by rw [XORPreludeCode.code_xorPreludeCircuit]
  exact (by realize_ppt : ComputableInPolyTime
      (fun a => Boolean.compCode (m * (n a + coins a)) (C a).code
        (xorPreludeCircuit m (n a) (coins a)).code) enc Boolean.encCode).of_enc_eq
    fun a => by rw [Boolean.compCode_code]

/-! ### Part 4: Word-Level Efficiency -/

namespace PolyTimeRunner

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private theorem length_encList_ofFn_le {n : ℕ} (u v : Fin n → List Bool) (d : ℕ)
    (h : ∀ i : Fin n, (v i).length ≤ (u i).length + d) :
    (encList encBits (List.ofFn v)).length ≤
      (encList encBits (List.ofFn u)).length + n * (2 * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := h 0
    have hs := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => h i.succ)
    enc_len [List.ofFn_succ, Nat.add_mul, Nat.one_mul]

private theorem length_encPi_append_le {m : ℕ} (f delta : Fin m → List Bool) (d : ℕ)
    (h : ∀ i : Fin m, (delta i).length ≤ d) :
    (encPi encBits (fun i => f i ++ delta i)).length ≤ (encPi encBits f).length + m * (2 * d) := by
  simpa only [encPi_apply, Fintype.card_fin] using
    length_encList_ofFn_le (fun i => f ((Fintype.equivFin (Fin m)).symm i))
      (fun i => f ((Fintype.equivFin (Fin m)).symm i) ++ delta ((Fintype.equivFin (Fin m)).symm i))
      d (fun i => by simp [h _])

@[local fun_prop]
private theorem computableInPolyTime_ofList_fin (d : ℕ) :
    ComputableInPolyTime (Cslib.BitString.ofList d) encBits (encPi encBool) :=
  pi fun k => by realize_ppt [Cslib.BitString.ofList]

/-- Sampling `m` independent bit lists of polynomial-time unary lengths `len a i` is strict PPT. -/
private theorem isPPTOn_pi_sampleList {α : Type} {input : α ↪ List Bool}
    (m : ℕ) {len : α → Fin m → ℕ}
    (hlen : ∀ i : Fin m, ComputableInPolyTime (fun a => len a i) input encUnary) :
    IsPPTOn input (encPi encBits)
      (fun a => OracleComp.pi (fun i : Fin m => Cslib.BitString.sampleList (len a i))) := by
  induction m with
  | zero =>
    have hpure : IsPPTOn input (encPi encBits) (fun _ : α => pure Fin.elim0) :=
      (pi fun i : Fin 0 => i.elim0).isPPTOn
    refine hpure.congr fun _ => ?_
    ext f; simp [Subsingleton.elim f Fin.elim0]
  | succ m ih =>
    have hcomb : ComputableInPolyTime
        (fun p : List Bool × (Fin m → List Bool) => Fin.cons p.1 p.2)
        (encProd encBits (encPi encBits)) (encPi encBits) :=
      pi fun i => Fin.cases (by simp only [Fin.cons_zero]; realize_ppt)
        (fun j => by simp only [Fin.cons_succ]; realize_ppt) i
    have _ := ih fun i => hlen i.succ
    have hbind : IsPPTOn input (encPi encBits) (fun a => do
        let x0 ← Cslib.BitString.sampleList (len a 0)
        let xs ← OracleComp.pi (fun i : Fin m => Cslib.BitString.sampleList (len a i.succ))
        return Fin.cons x0 xs) := by
      realize_ppt
    refine hbind.congr fun a => ?_
    rw [OracleComp.pi_succ]
    simp [ProbComp.eval_bind, ProbComp.eval_map]

/-! ### Section 4B: Word-Level Real and Simulated Runners and Their PPT Certificates -/

/-- Any family of distributions `fun a => g a <$> ProbComp.uniform (ι → Bool)` over a finite input
type `[Finite α]` and finite coin index type `[Fintype ι]` is strict PPT. -/
private theorem isPPTOn_of_finite_uniform {α β ι : Type} [Finite α] [Fintype ι] [DecidableEq ι]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (g : α → (ι → Bool) → β) :
    IsPPTOn input output (fun a => g a <$> ProbComp.uniform (ι → Bool)) := by
  cases nonempty_fintype α
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let decode : α × List Bool → β :=
    fun p => g p.1 (fun i => Cslib.BitString.ofList (Fintype.card ι) p.2 (e i))
  have hdecode : ComputableInPolyTime decode (encProd input encBits) output :=
    (of_finite (encIn := encProd input (encPi encBool)) (encOut := output)
      (fun p => g p.1 (fun i => p.2 (e i)))).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : α × List Bool => (p.1, Cslib.BitString.ofList (Fintype.card ι) p.2))
        (encProd input encBits) (encProd input (encPi encBool)))
  refine (IsPPTOn.of_seeded (const (Fintype.card ι)) hdecode).congr fun a => ?_
  rw [ProbComp.eval_map, Cslib.BitString.eval_sampleList, Cslib.BitString.uniformList,
    PMF.map_comp, ProbComp.eval_map, ProbComp.eval_uniform,
    ← PMF.uniformOfFintype_map_equiv (Equiv.piCongrLeft' (fun _ => Bool) e.symm), PMF.map_comp]
  congr 1; funext f; dsimp only [decode, Function.comp_def]; congr 1; ext i
  simp [Cslib.BitString.ofList_ofFn, Equiv.piCongrLeft']

private theorem isPPTOn_sampleAdditiveShares (m : ℕ) :
    IsPPTOn encBool (encFinite (Fin m → Bool)) (ProbComp.sampleAdditiveShares m) :=
  isPPTOn_of_finite_uniform encBool (encFinite (Fin m → Bool)) (ProbComp.completeShares m)

/-- The `N`-bit additive share sent by party `s` to party `i` in Step 1 of `gmwCircuitProtocol`. -/
@[expose] def step1SenderShare (m N : ℕ) (xr_s c1_s : List Bool) (i : Fin m) : List Bool :=
  (List.range N).map fun j =>
    ProbComp.completeShares m (xr_s.getD j false)
      (Cslib.BitString.ofList (m - 1) (Cslib.BitString.listRow (m - 1) j c1_s)) i

/-- Initial input-wire list (and Step 1 received share transcript) of party `i` in
`gmwCircuitProtocol`. -/
@[expose] def step1Wires (m N : ℕ) (x_bits r_bits c1_bits : Fin m → List Bool) (i : Fin m) :
    List Bool :=
  (List.finRange m).flatMap fun s =>
    step1SenderShare m N (x_bits s ++ r_bits s) (c1_bits s) i

@[local fun_prop]
private theorem computableInPolyTime_step1Wires {α : Type} {input : α ↪ List Bool}
    (m : ℕ) {N : α → ℕ} {x_bits r_bits c1_bits : α → Fin m → List Bool}
    (hN : ComputableInPolyTime N input encUnary)
    (hx : ComputableInPolyTime x_bits input (encPi encBits))
    (hr : ComputableInPolyTime r_bits input (encPi encBits))
    (hc1 : ComputableInPolyTime c1_bits input (encPi encBits)) :
    ComputableInPolyTime
      (fun a => step1Wires m (N a) (x_bits a) (r_bits a) (c1_bits a))
      input (encPi encBits) := by
  refine pi fun i => ?_
  have hcomp : ComputableInPolyTime
      (fun q : Bool × (Fin (m - 1) → Bool) => ProbComp.completeShares m q.1 q.2 i)
      (encProd encBool (encPi encBool)) encBool := of_finite _
  have hsender (s : Fin m) : ComputableInPolyTime
      (fun a => step1SenderShare m (N a) (x_bits a s ++ r_bits a s) (c1_bits a s) i)
      input encBits := by realize_ppt [step1SenderShare]
  simpa only [step1Wires, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using
    bitsFlatten (mapConst (List.finRange m) fun s _ => hsender s)

/-- One pairwise $\text{OT}_1^4$ invocation in `twoPartyMulProtocol` at pair `p : OrderedPair m`
under `Steps.runEncoded`, returning `(c₀, ans_v) : Bool × Bool`. -/
@[expose] noncomputable def realPairCall (m : ℕ) (p : OrderedPair m) (x : Fin m → Bool × Bool) :
    FunctionOracleComp Unit (Bool × Bool) :=
  ProbOracleComp.sample (ProbComp.uniform Bool) >>= fun c₀ =>
    (fun raw => (c₀, raw.headD false)) <$>
      List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), encodeOT14Query
            (fun s => twoPartyMulQuery s (x (pairEmbedding p s), twoPartyMulCoins c₀ s)))

private theorem isOraclePPTOn_realPairCall (m : ℕ) (p : OrderedPair m) :
    IsOraclePPTOn (encFinite (Fin m → Bool × Bool)) (encProd encBool encBool)
      (realPairCall m p) := by
  realize_ppt [realPairCall]

/-- Sequential execution of `realPairCall m p x` along `L : List (OrderedPair m)`. -/
@[expose] noncomputable def realPairsCalls (m : ℕ) (x : Fin m → Bool × Bool) :
    List (OrderedPair m) → FunctionOracleComp Unit (OrderedPair m → Bool × Bool)
  | [] => pure (fun _ => (false, false))
  | p :: L =>
    realPairCall m p x >>= fun res =>
      (fun rest => Function.update rest p res) <$> realPairsCalls m x L

private theorem isOraclePPTOn_realPairsCalls (m : ℕ) (L : List (OrderedPair m)) :
    IsOraclePPTOn (encFinite (Fin m → Bool × Bool)) (encFinite (OrderedPair m → Bool × Bool))
      (fun x => realPairsCalls m x L) := by
  induction L with
  | nil => realize_ppt [realPairsCalls]
  | cons p L ih =>
    have := isOraclePPTOn_realPairCall m p
    realize_ppt [realPairsCalls]

private theorem length_flatten_ite_singleton_le {α : Type} (L : List α)
    (P : α → Prop) [DecidablePred P] (f : α → Bool) :
    ((L.map fun a => if P a then [f a] else []).flatten).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.flatten_cons]
    split_ifs <;> (simp only [List.length_append, List.length_cons, List.length_nil]; omega)

/-- Deterministic extraction of `(ans, ot_c_delta, ot_a_delta)` from one `multiPartyMulProtocol m`
invocation given the pair transcript `tr : OrderedPair m → Bool × Bool`. -/
@[expose] def realSharedMulPure (m : ℕ) (x : Fin m → Bool × Bool)
    (tr : OrderedPair m → Bool × Bool) :
    (Fin m → Bool) × (Fin m → List Bool) × (Fin m → List Bool) :=
  (fun i =>
    m • ((x i).1 * (x i).2) +
      ((orderedPairs m).map fun p =>
        if p.first = i then (tr p).1 else if p.second = i then (tr p).2 else 0).sum,
   fun i => ((orderedPairs m).map fun p => if p.first = i then [(tr p).1] else []).flatten,
   fun i => ((orderedPairs m).map fun p => if p.second = i then [(tr p).2] else []).flatten)

/-- Deterministic extraction of `(ot_c_delta, ot_a_delta)` from one simulated `multiPartyMulSim m I`
invocation composed with `twoPartyMulSim`. -/
@[expose] def simSharedMulPure (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (x : Fin m → Bool × Bool) (ans : Fin m → Bool) (r : OrderedPair m → Bool) :
    (Fin m → List Bool) × (Fin m → List Bool) :=
  let x₀ := MultiPartyMul.extendIn I (I.restrict x)
  let y₀ := MultiPartyMul.extendOut I (I.restrict ans)
  let rSim := MultiPartyMul.tildeR (MultiPartyMul.pivotParty I) x₀ y₀ r
  (fun i =>
    ((orderedPairs m).map fun p =>
      if p.first = i then [MultiPartyMul.matrixOfCoins x₀ rSim i p.second] else []).flatten,
   fun i =>
    ((orderedPairs m).map fun p =>
      if p.second = i then [MultiPartyMul.matrixOfCoins x₀ rSim i p.first] else []).flatten)

/-- Step 2 word-level accumulator tracking per-party wire lists and $\text{OT}_1^4$ sender coins
and oracle answers. -/
@[ext]
structure Step2Acc (m : ℕ) : Type where
  /-- Per-party accumulated wire-value bit lists. -/
  wires : Fin m → List Bool
  /-- Per-party accumulated $\text{OT}_1^4$ sender coin bit lists. -/
  otCoins : Fin m → List Bool
  /-- Per-party accumulated $\text{OT}_1^4$ receiver oracle-answer bit lists. -/
  otAns : Fin m → List Bool

noncomputable section

/-- Framed tuple encoding of `Step2Acc m` as `(wires, otCoins, otAns)`. -/
private enc_structure encStep2Acc (m : ℕ) : Step2Acc m where
  wires : (encPi (Index := Fin m) encBits),
  otCoins : (encPi (Index := Fin m) encBits),
  otAns : (encPi (Index := Fin m) encBits)

end

attribute [local fun_prop]
  encStep2Acc_wires_polyTime encStep2Acc_otCoins_polyTime encStep2Acc_otAns_polyTime
  encStep2Acc_mk_polyTime

/-- Append per-party Step 2 deltas `delta` to `acc : Step2Acc m`. -/
@[expose] def appendStep2Acc (m : ℕ) (acc delta : Step2Acc m) : Step2Acc m where
  wires i := acc.wires i ++ delta.wires i
  otCoins i := acc.otCoins i ++ delta.otCoins i
  otAns i := acc.otAns i ++ delta.otAns i

@[local fun_prop]
private theorem computableInPolyTime_appendStep2Acc {α : Type} {input : α ↪ List Bool}
    (m : ℕ) {acc delta : α → Step2Acc m}
    (hacc : ComputableInPolyTime acc input (encStep2Acc m))
    (hdelta : ComputableInPolyTime delta input (encStep2Acc m)) :
    ComputableInPolyTime (fun a => appendStep2Acc m (acc a) (delta a)) input (encStep2Acc m) := by
  realize_ppt [appendStep2Acc]

private theorem length_encStep2Acc_appendStep2Acc_le (m : ℕ) (acc delta : Step2Acc m)
    (hw : ∀ i, (delta.wires i).length ≤ 1)
    (hc : ∀ i, (delta.otCoins i).length ≤ (orderedPairs m).length)
    (ha : ∀ i, (delta.otAns i).length ≤ (orderedPairs m).length) :
    (encStep2Acc m (appendStep2Acc m acc delta)).length ≤
      (encStep2Acc m acc).length + m * (4 + 6 * (orderedPairs m).length) := by
  have h1 := length_encPi_append_le acc.wires delta.wires 1 hw
  have h2 := length_encPi_append_le acc.otCoins delta.otCoins (orderedPairs m).length hc
  have h3 := length_encPi_append_le acc.otAns delta.otAns (orderedPairs m).length ha
  have hr : m * (4 + 6 * (orderedPairs m).length) =
      2 * (m * (2 * 1)) + 2 * (m * (2 * (orderedPairs m).length)) +
        m * (2 * (orderedPairs m).length) := by ring
  enc_len [encStep2Acc_apply, encStep2AccFields, appendStep2Acc, hr]

/-- Extract `(op, x)` from `(gate, acc)` for Step 2 gate evaluation. -/
@[expose] def extractGateCoreInput (m : ℕ) (st : (Boolean.Op × List ℕ) × Step2Acc m) :
    Boolean.Op × (Fin m → Bool × Bool) :=
  let (op, idxs) := st.1
  (op, fun s =>
    ((st.2.wires s).getD (idxs.getD 0 0) false,
     (st.2.wires s).getD (idxs.getD 1 0) false))

@[local fun_prop]
private theorem computableInPolyTime_extractGateCoreInput (m : ℕ) :
    ComputableInPolyTime (extractGateCoreInput m)
      (encProd Boolean.encGate (encStep2Acc m))
      (encFinite (Boolean.Op × (Fin m → Bool × Bool))) := by
  have hidx0 : ComputableInPolyTime (fun st : (Boolean.Op × List ℕ) × Step2Acc m => st.1.2.getD 0 0)
      (encProd Boolean.encGate (encStep2Acc m)) encNat := by realize_ppt [Boolean.encGate]
  have hidx1 : ComputableInPolyTime (fun st : (Boolean.Op × List ℕ) × Step2Acc m => st.1.2.getD 1 0)
      (encProd Boolean.encGate (encStep2Acc m)) encNat := by realize_ppt [Boolean.encGate]
  have hx : ComputableInPolyTime
      (fun st : (Boolean.Op × List ℕ) × Step2Acc m => (extractGateCoreInput m st).2)
      (encProd Boolean.encGate (encStep2Acc m)) (encPi (encProd encBool encBool)) :=
    pi fun s =>
      (listGetD_binary false (by realize_ppt) hidx0).prod
        (listGetD_binary false (by realize_ppt) hidx1)
  exact (of_finite (encIn := encProd Boolean.encOp (encPi (encProd encBool encBool))) id).comp
    ((by realize_ppt [Boolean.encGate] : ComputableInPolyTime
      (fun st : (Boolean.Op × List ℕ) × Step2Acc m => st.1.1) _ Boolean.encOp).prod hx)

private theorem isOraclePPTOn_of_finite_pointwise {α β : Type} [Finite α]
    {output : β ↪ List Bool} {f : α → FunctionOracleComp Unit β}
    (hf : ∀ a, IsOraclePPTOn (encFinite α) output (fun _ => f a)) :
    IsOraclePPTOn (encFinite α) output f :=
  (IsOraclePPTOn.finite_cases (tag := id) (branch := fun a _ => f a) id' hf).congr
    fun _ _ _ _ => rfl

private theorem isPPTOn_of_finite_pointwise {α β : Type} [Finite α]
    {output : β ↪ List Bool} {f : α → ProbComp β}
    (hf : ∀ a, IsPPTOn (encFinite α) output (fun _ => f a)) :
    IsPPTOn (encFinite α) output f :=
  (IsPPTOn.finite_cases (tag := id) (branch := fun a _ => f a) id' hf).congr fun _ => rfl

/-- Format the per-party Step 2 deltas for an `.and` (`isOr = false`) or `.or` (`isOr = true`)
gate. -/
@[expose] def finishMulGate (m : ℕ) (isOr : Bool) (x : Fin m → Bool × Bool)
    (res : (Fin m → Bool) × (Fin m → List Bool) × (Fin m → List Bool)) :
    Step2Acc m :=
  let (out, otC, otA) := res
  ⟨fun i => [if isOr then (x i).1 + (x i).2 + out i else out i], otC, otA⟩

/-- Finite-input core of one real Step 2 gate evaluation. -/
@[expose] noncomputable def realGateCore (m : ℕ) [NeZero m]
    (p : Boolean.Op × (Fin m → Bool × Bool)) :
    FunctionOracleComp Unit (Step2Acc m) :=
  match p.1 with
  | .const b =>
    pure ⟨fun i => [GMWCircuit.constShare b i], fun _ => [], fun _ => []⟩
  | .not =>
    pure ⟨fun i => [(p.2 i).1 + GMWCircuit.constShare true i], fun _ => [], fun _ => []⟩
  | .and =>
    (fun tr => finishMulGate m false p.2 (realSharedMulPure m p.2 tr)) <$>
      realPairsCalls m p.2 (orderedPairs m)
  | .or =>
    (fun tr => finishMulGate m true p.2 (realSharedMulPure m p.2 tr)) <$>
      realPairsCalls m p.2 (orderedPairs m)

private theorem isOraclePPTOn_realGateCore (m : ℕ) [NeZero m] :
    IsOraclePPTOn (encFinite (Boolean.Op × (Fin m → Bool × Bool))) (encStep2Acc m)
      (realGateCore m) :=
  isOraclePPTOn_of_finite_pointwise fun ⟨op, x⟩ => by
    cases op with
    | const b | not => exact ((of_finite _).isPPTOn).isOraclePPTOn
    | and | or =>
      exact (((isOraclePPTOn_realPairsCalls m (orderedPairs m)).preprocess (const x)).map
        (of_finite _))

/-- Shared simulated multiplication core: sample additive shares `ans` of `target` and pair coins
`r`, then package `(ans, simSharedMulPure m I x ans r)` with `finish`. -/
@[expose] noncomputable def simMulCore (m : ℕ) [NeZero m] {β : Type} (I : Finset (Fin m))
    (target : Bool) (x : Fin m → Bool × Bool)
    (finish : ((Fin m → Bool) × (Fin m → List Bool) × (Fin m → List Bool)) → β) :
    ProbComp β := do
  let ans ← ProbComp.sampleAdditiveShares m target
  let r ← ProbComp.uniform (OrderedPair m → Bool)
  return finish (ans, simSharedMulPure m I x ans r)

private theorem isPPTOn_simMulCore (m : ℕ) [NeZero m] {α β : Type} [Finite α]
    (outEnc : β ↪ List Bool) (I : Finset (Fin m))
    (target : Bool) (x : Fin m → Bool × Bool)
    (finish : ((Fin m → Bool) × (Fin m → List Bool) × (Fin m → List Bool)) → β) :
    IsPPTOn (encFinite α) outEnc (fun _ => simMulCore m I target x finish) :=
  ((isPPTOn_sampleAdditiveShares m).preprocess (const target)).bind
    ((isPPTOn_of_finite_uniform (encFinite (Fin m → Bool)) outEnc
      (fun ans r => finish (ans, simSharedMulPure m I x ans r))).congr fun _ => rfl)

/-- Finite-input core of one simulated Step 2 gate evaluation. -/
@[expose] noncomputable def simGateCore (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (p : Boolean.Op × (Fin m → Bool × Bool)) :
    ProbComp (Step2Acc m) :=
  match p.1 with
  | .const b =>
    pure ⟨fun i => [GMWCircuit.constShare b i], fun _ => [], fun _ => []⟩
  | .not =>
    pure ⟨fun i => [(p.2 i).1 + GMWCircuit.constShare true i], fun _ => [], fun _ => []⟩
  | .and =>
    simMulCore m I ((∑ i : Fin m, (p.2 i).1) * (∑ i : Fin m, (p.2 i).2)) p.2
      (finishMulGate m false p.2)
  | .or =>
    simMulCore m I ((∑ i : Fin m, (p.2 i).1) * (∑ i : Fin m, (p.2 i).2)) p.2
      (finishMulGate m true p.2)

private theorem isPPTOn_simGateCore (m : ℕ) [NeZero m] (I : Finset (Fin m)) :
    IsPPTOn (encFinite (Boolean.Op × (Fin m → Bool × Bool))) (encStep2Acc m)
      (simGateCore m I) :=
  isPPTOn_of_finite_pointwise fun ⟨op, x⟩ => by
    cases op with
    | const b | not => exact (of_finite _).isPPTOn
    | and | or => exact isPPTOn_simMulCore m (encStep2Acc m) I _ x _

/-- Single Step 2 gate transition in `realRunWord`. -/
@[expose] noncomputable def realGateStep (m : ℕ) [NeZero m] (gate : Boolean.Op × List ℕ)
    (acc : Step2Acc m) :
    FunctionOracleComp Unit (Step2Acc m) :=
  appendStep2Acc m acc <$> realGateCore m (extractGateCoreInput m (gate, acc))

private theorem isOraclePPTOn_realGateStep (m : ℕ) [NeZero m] :
    IsOraclePPTOn (encProd Boolean.encGate (encStep2Acc m)) (encStep2Acc m)
      (fun p => realGateStep m p.1 p.2) := by
  have _ := isOraclePPTOn_realGateCore m
  realize_ppt [realGateStep]

private theorem realGateStep_growth (m : ℕ) [NeZero m]
    (gate : Boolean.Op × List ℕ) (acc next : Step2Acc m)
    (hnext : next ∈ OracleComp.support (realGateStep m gate acc)) :
    (encStep2Acc m next).length ≤
      (encStep2Acc m acc).length + m * (4 + 6 * (orderedPairs m).length) := by
  supp_cases hnext [realGateStep] with ⟨delta, hdelta, rfl⟩
  rcases hg : extractGateCoreInput m (gate, acc) with ⟨op, x⟩
  rw [hg] at hdelta
  cases op with
  | const b | not =>
    supp_cases hdelta [realGateCore]
    exact length_encStep2Acc_appendStep2Acc_le m acc _
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
  | and | or =>
    supp_cases hdelta [realGateCore]
    exact length_encStep2Acc_appendStep2Acc_le m acc _
      (fun _ => by simp [finishMulGate])
      (fun _ => length_flatten_ite_singleton_le _ _ _)
      (fun _ => length_flatten_ite_singleton_le _ _ _)

/-- Single Step 2 gate transition in `simRunWord`. -/
@[expose] noncomputable def simGateStep (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (gate : Boolean.Op × List ℕ) (acc : Step2Acc m) :
    ProbComp (Step2Acc m) :=
  appendStep2Acc m acc <$> simGateCore m I (extractGateCoreInput m (gate, acc))

private theorem isPPTOn_simGateStep (m : ℕ) [NeZero m] (I : Finset (Fin m)) :
    IsPPTOn (encProd Boolean.encGate (encStep2Acc m)) (encStep2Acc m)
      (fun p => simGateStep m I p.1 p.2) := by
  have _ := isPPTOn_simGateCore m I
  realize_ppt [simGateStep]

private theorem simGateStep_growth (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (gate : Boolean.Op × List ℕ) (acc next : Step2Acc m)
    (hnext : next ∈ (ProbComp.eval (simGateStep m I gate acc)).support) :
    (encStep2Acc m next).length ≤
      (encStep2Acc m acc).length + m * (4 + 6 * (orderedPairs m).length) := by
  supp_cases hnext [simGateStep] with ⟨delta, hdelta, rfl⟩
  rcases hg : extractGateCoreInput m (gate, acc) with ⟨op, x⟩
  rw [hg] at hdelta
  cases op with
  | const b | not =>
    supp_cases hdelta [simGateCore]
    exact length_encStep2Acc_appendStep2Acc_le m acc _
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
  | and | or =>
    supp_cases hdelta [simGateCore, simMulCore]
    exact length_encStep2Acc_appendStep2Acc_le m acc _
      (fun _ => by simp [finishMulGate])
      (fun _ => length_flatten_ite_singleton_le _ _ _)
      (fun _ => length_flatten_ite_singleton_le _ _ _)

/-- Step 3 output-coordinate work item for recipient `recipient`, holding all parties' additive
shares `aShares` of the designated output wire and the simulated target output bit `yBit`. -/
@[ext]
structure OutItem (m : ℕ) : Type where
  /-- Party receiving the reconstructed output bit. -/
  recipient : Fin m
  /-- Each party's additive share of the designated output wire. -/
  aShares : Fin m → Bool
  /-- Target output bit for the recipient (used by the simulator when `recipient ∈ I`). -/
  yBit : Bool

instance (m : ℕ) : Finite (OutItem m) :=
  Finite.of_equiv (Fin m × (Fin m → Bool) × Bool)
    { toFun := fun (r, a, y) => ⟨r, a, y⟩
      invFun := fun item => (item.recipient, item.aShares, item.yBit)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Step 3 word-level accumulator tracking per-party $\text{OT}_1^4$ sender coins, oracle answers,
output-reconstruction share messages, and reconstructed output bits. -/
@[ext]
structure Step3Acc (m : ℕ) : Type where
  /-- Per-party accumulated $\text{OT}_1^4$ sender coin bit lists. -/
  otCoins : Fin m → List Bool
  /-- Per-party accumulated $\text{OT}_1^4$ receiver oracle-answer bit lists. -/
  otAns : Fin m → List Bool
  /-- Per-party accumulated Step 3 received output-reconstruction share bits. -/
  outMsgs : Fin m → List Bool
  /-- Per-party accumulated reconstructed output bits. -/
  yOut : Fin m → List Bool

noncomputable section

/-- Framed tuple encoding of `Step3Acc m` as `(otCoins, otAns, outMsgs, yOut)`. -/
private enc_structure encStep3Acc (m : ℕ) : Step3Acc m where
  otCoins : (encPi (Index := Fin m) encBits),
  otAns : (encPi (Index := Fin m) encBits),
  outMsgs : (encPi (Index := Fin m) encBits),
  yOut : (encPi (Index := Fin m) encBits)

end

attribute [local fun_prop]
  encStep3Acc_otCoins_polyTime encStep3Acc_otAns_polyTime encStep3Acc_outMsgs_polyTime
  encStep3Acc_yOut_polyTime encStep3Acc_mk_polyTime

/-- Append per-party Step 3 deltas `delta` to `acc : Step3Acc m`. -/
@[expose] def appendStep3Acc (m : ℕ) (acc delta : Step3Acc m) : Step3Acc m where
  otCoins i := acc.otCoins i ++ delta.otCoins i
  otAns i := acc.otAns i ++ delta.otAns i
  outMsgs i := acc.outMsgs i ++ delta.outMsgs i
  yOut i := acc.yOut i ++ delta.yOut i

@[local fun_prop]
private theorem computableInPolyTime_appendStep3Acc {α : Type} {input : α ↪ List Bool}
    (m : ℕ) {acc delta : α → Step3Acc m}
    (hacc : ComputableInPolyTime acc input (encStep3Acc m))
    (hdelta : ComputableInPolyTime delta input (encStep3Acc m)) :
    ComputableInPolyTime (fun a => appendStep3Acc m (acc a) (delta a)) input (encStep3Acc m) := by
  realize_ppt [appendStep3Acc]

private theorem length_encStep3Acc_appendStep3Acc_le (m : ℕ) (acc delta : Step3Acc m)
    (hc : ∀ i, (delta.otCoins i).length ≤ (orderedPairs m).length)
    (ha : ∀ i, (delta.otAns i).length ≤ (orderedPairs m).length)
    (hm : ∀ i, (delta.outMsgs i).length ≤ m)
    (hy : ∀ i, (delta.yOut i).length ≤ 1) :
    (encStep3Acc m (appendStep3Acc m acc delta)).length ≤
      (encStep3Acc m acc).length + m * (2 + 4 * m + 8 * (orderedPairs m).length) := by
  have h1 := length_encPi_append_le acc.otCoins delta.otCoins (orderedPairs m).length hc
  have h2 := length_encPi_append_le acc.otAns delta.otAns (orderedPairs m).length ha
  have h3 := length_encPi_append_le acc.outMsgs delta.outMsgs m hm
  have h4 := length_encPi_append_le acc.yOut delta.yOut 1 hy
  have hr : m * (2 + 4 * m + 8 * (orderedPairs m).length) =
      2 * (m * (2 * (orderedPairs m).length)) + 2 * (m * (2 * (orderedPairs m).length)) +
        2 * (m * (2 * m)) + m * (2 * 1) := by ring
  enc_len [encStep3Acc_apply, encStep3AccFields, appendStep3Acc, hr]

/-- Build the list of `m * k` Step 3 work items from the designated output wire indices
`outputs : List ℕ`, final wire lists `wires : Fin m → List Bool`, and target output bits
`y_bits : Fin m → List Bool`. -/
@[expose] def buildOutItems (m k : ℕ) (I : Finset (Fin m))
    (outputs : List ℕ) (wires y_bits : Fin m → List Bool) :
    List (OutItem m) :=
  (List.finRange m).flatMap fun r =>
    (List.range k).map fun j =>
      let wIdx := outputs.getD (r.val * k + j) 0
      ⟨r,
       fun s => (wires s).getD wIdx false,
       if r ∈ I then (y_bits r).getD j false else false⟩

@[local fun_prop]
private theorem computableInPolyTime_buildOutItems {α : Type} {input : α ↪ List Bool}
    (m : ℕ) (I : Finset (Fin m)) {k : α → ℕ}
    {outputs : α → List ℕ} {wires y_bits : α → Fin m → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (houtputs : ComputableInPolyTime outputs input (encList encNat))
    (hwires : ComputableInPolyTime wires input (encPi encBits))
    (hy : ComputableInPolyTime y_bits input (encPi encBits)) :
    ComputableInPolyTime
      (fun a => buildOutItems m (k a) I (outputs a) (wires a) (y_bits a))
      input (encList (encFinite (OutItem m))) := by
  refine flatMapConst (List.finRange m) fun r _ => ?_
  have hwIdx : ComputableInPolyTime
      (fun p : α × ℕ => (outputs p.1).getD (r.val * k p.1 + p.2) 0)
      (encProd input encUnary) encNat :=
    listGetD_binary 0 (by realize_ppt) (by realize_ppt)
  have ha_shares : ComputableInPolyTime
      (fun p : α × ℕ => fun s : Fin m =>
        ((wires p.1) s).getD ((outputs p.1).getD (r.val * k p.1 + p.2) 0) false)
      (encProd input encUnary) (encPi encBool) :=
    pi fun s => listGetD_binary false (by realize_ppt) hwIdx
  have hy_bit : ComputableInPolyTime
      (fun p : α × ℕ => if r ∈ I then (y_bits p.1 r).getD p.2 false else false)
      (encProd input encUnary) encBool := by
    by_cases hr : r ∈ I <;> simp only [hr, ↓reduceIte] <;> realize_ppt
  exact mapWithInput (range.comp hk)
    ((of_finite (encIn := encProd (encPi encBool) encBool) (encOut := encFinite (OutItem m))
      (fun q => ⟨r, q.1, q.2⟩)).comp (ha_shares.prod hy_bit))

/-- Format the per-party Step 3 deltas for recipient `r_party : Fin m`. -/
@[expose] def finishOutStep (m : ℕ) (r_party : Fin m)
    (res : (Fin m → Bool) × (Fin m → List Bool) × (Fin m → List Bool)) :
    Step3Acc m :=
  let (out, otC, otA) := res
  ⟨otC,
   otA,
   fun i => if i = r_party then List.ofFn out else [],
   fun i => if i = r_party then [∑ s : Fin m, out s] else []⟩

/-- Finite-input core of one real Step 3 output-coordinate refresh and reconstruction. -/
@[expose] noncomputable def realOutCore (m : ℕ) [NeZero m] (item : OutItem m) :
    FunctionOracleComp Unit (Step3Acc m) :=
  (fun tr =>
    finishOutStep m item.recipient
      (realSharedMulPure m (fun s => (item.aShares s, GMWCircuit.constShare true s)) tr)) <$>
    realPairsCalls m (fun s => (item.aShares s, GMWCircuit.constShare true s)) (orderedPairs m)

private theorem isOraclePPTOn_realOutCore (m : ℕ) [NeZero m] :
    IsOraclePPTOn (encFinite (OutItem m)) (encStep3Acc m) (realOutCore m) :=
  isOraclePPTOn_of_finite_pointwise fun item => by
    have := isOraclePPTOn_realPairsCalls m (orderedPairs m)
    realize_ppt [realOutCore]

/-- Finite-input core of one simulated Step 3 output-coordinate refresh and reconstruction. -/
@[expose] noncomputable def simOutCore (m : ℕ) [NeZero m] (I : Finset (Fin m)) (item : OutItem m) :
    ProbComp (Step3Acc m) :=
  simMulCore m I item.yBit (fun s => (item.aShares s, GMWCircuit.constShare true s))
    (finishOutStep m item.recipient)

private theorem isPPTOn_simOutCore (m : ℕ) [NeZero m] (I : Finset (Fin m)) :
    IsPPTOn (encFinite (OutItem m)) (encStep3Acc m) (simOutCore m I) :=
  isPPTOn_of_finite_pointwise fun item =>
    isPPTOn_simMulCore m (encStep3Acc m) I item.yBit _ (finishOutStep m item.recipient)

/-- Single Step 3 output-coordinate transition in `realRunWord`. -/
@[expose] noncomputable def realOutStep (m : ℕ) [NeZero m] (item : OutItem m) (acc : Step3Acc m) :
    FunctionOracleComp Unit (Step3Acc m) :=
  appendStep3Acc m acc <$> realOutCore m item

private theorem isOraclePPTOn_realOutStep (m : ℕ) [NeZero m] :
    IsOraclePPTOn (encProd (encFinite (OutItem m)) (encStep3Acc m)) (encStep3Acc m)
      (fun p => realOutStep m p.1 p.2) := by
  have := isOraclePPTOn_realOutCore m
  realize_ppt [realOutStep]

private theorem realOutStep_growth (m : ℕ) [NeZero m]
    (item : OutItem m) (acc next : Step3Acc m)
    (hnext : next ∈ OracleComp.support (realOutStep m item acc)) :
    (encStep3Acc m next).length ≤
      (encStep3Acc m acc).length + m * (2 + 4 * m + 8 * (orderedPairs m).length) := by
  supp_cases hnext [realOutStep, realOutCore]
  exact length_encStep3Acc_appendStep3Acc_le m acc _
    (fun _ => length_flatten_ite_singleton_le _ _ _)
    (fun _ => length_flatten_ite_singleton_le _ _ _)
    (fun _ => by dsimp only [finishOutStep]; split_ifs <;> simp)
    (fun _ => by dsimp only [finishOutStep]; split_ifs <;> simp)

/-- Single Step 3 output-coordinate transition in `simRunWord`. -/
@[expose] noncomputable def simOutStep (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (item : OutItem m) (acc : Step3Acc m) :
    ProbComp (Step3Acc m) :=
  appendStep3Acc m acc <$> simOutCore m I item

private theorem isPPTOn_simOutStep (m : ℕ) [NeZero m] (I : Finset (Fin m)) :
    IsPPTOn (encProd (encFinite (OutItem m)) (encStep3Acc m)) (encStep3Acc m)
      (fun p => simOutStep m I p.1 p.2) := by
  have := isPPTOn_simOutCore m I
  realize_ppt [simOutStep]

private theorem simOutStep_growth (m : ℕ) [NeZero m] (I : Finset (Fin m))
    (item : OutItem m) (acc next : Step3Acc m)
    (hnext : next ∈ (ProbComp.eval (simOutStep m I item acc)).support) :
    (encStep3Acc m next).length ≤
      (encStep3Acc m acc).length + m * (2 + 4 * m + 8 * (orderedPairs m).length) := by
  supp_cases hnext [simOutStep, simOutCore, simMulCore]
  exact length_encStep3Acc_appendStep3Acc_le m acc _
    (fun _ => length_flatten_ite_singleton_le _ _ _)
    (fun _ => length_flatten_ite_singleton_le _ _ _)
    (fun _ => by dsimp only [finishOutStep]; split_ifs <;> simp)
    (fun _ => by dsimp only [finishOutStep]; split_ifs <;> simp)

/-- Party `i`'s view word `gmwViewWord` from the seven per-party component words. -/
@[expose] def packPartyViewWord {m : ℕ}
    (x_bits r_bits c1_bits ot_coins in_shares ot_ans out_msgs : Fin m → List Bool)
    (i : Fin m) : List Bool :=
  gmwViewWord (x_bits i) (r_bits i) (c1_bits i) (ot_coins i) (in_shares i) (ot_ans i) (out_msgs i)

/-- Assemble the final `List Bool` output of `Protocol.runEncoded` from all 8 `Fin m → List Bool`
components `(x_bits, r_bits, c1_bits, in_shares)` and `acc3 : Step3Acc m`. -/
@[expose] def packRealOutput (m : ℕ)
    (x_bits r_bits c1_bits in_shares : Fin m → List Bool)
    (acc3 : Step3Acc m) : List Bool :=
  encProd (encList encBits) (encList encBits)
    ((List.finRange m).map
       (packPartyViewWord x_bits r_bits c1_bits acc3.otCoins in_shares acc3.otAns acc3.outMsgs),
     (List.finRange m).map acc3.yOut)

/-- Assemble the final `List Bool` output of `encodeCoalitionView` from `(x_bits, r_bits, c1_bits,
in_shares)` and `acc3 : Step3Acc m`. -/
@[expose] def packSimOutput (m : ℕ) (I : Finset (Fin m))
    (x_bits r_bits c1_bits in_shares : Fin m → List Bool)
    (acc3 : Step3Acc m) : List Bool :=
  encList encBits
    ((List.finRange m).map fun i =>
      if i ∈ I then
        packPartyViewWord x_bits r_bits c1_bits acc3.otCoins in_shares acc3.otAns acc3.outMsgs i
      else [])

@[local fun_prop]
private theorem computableInPolyTime_packRealOutput {α : Type} {input : α ↪ List Bool}
    {m : ℕ} {x_bits r_bits c1_bits in_shares : α → Fin m → List Bool}
    {acc3 : α → Step3Acc m}
    (hx : ComputableInPolyTime x_bits input (encPi encBits))
    (hr : ComputableInPolyTime r_bits input (encPi encBits))
    (hc1 : ComputableInPolyTime c1_bits input (encPi encBits))
    (hin : ComputableInPolyTime in_shares input (encPi encBits))
    (hacc3 : ComputableInPolyTime acc3 input (encStep3Acc m)) :
    ComputableInPolyTime
      (fun a => packRealOutput m (x_bits a) (r_bits a) (c1_bits a) (in_shares a) (acc3 a))
      input encBits := by
  have hviews : ComputableInPolyTime
      (fun a => (List.finRange m).map
        (packPartyViewWord (x_bits a) (r_bits a) (c1_bits a) (acc3 a).otCoins
          (in_shares a) (acc3 a).otAns (acc3 a).outMsgs))
      input (encList encBits) :=
    mapConst (List.finRange m) fun i _ => by realize_ppt [packPartyViewWord, gmwViewWord]
  have houts : ComputableInPolyTime
      (fun a => (List.finRange m).map (acc3 a).yOut) input (encList encBits) :=
    mapConst (List.finRange m) fun i _ => by realize_ppt
  exact (hviews.prod houts).encoding_comp

@[local fun_prop]
private theorem computableInPolyTime_packSimOutput {α : Type} {input : α ↪ List Bool}
    {m : ℕ} (I : Finset (Fin m))
    {x_bits r_bits c1_bits in_shares : α → Fin m → List Bool}
    {acc3 : α → Step3Acc m}
    (hx : ComputableInPolyTime x_bits input (encPi encBits))
    (hr : ComputableInPolyTime r_bits input (encPi encBits))
    (hc1 : ComputableInPolyTime c1_bits input (encPi encBits))
    (hin : ComputableInPolyTime in_shares input (encPi encBits))
    (hacc3 : ComputableInPolyTime acc3 input (encStep3Acc m)) :
    ComputableInPolyTime
      (fun a => packSimOutput m I (x_bits a) (r_bits a) (c1_bits a) (in_shares a) (acc3 a))
      input encBits := by
  have hviewsI : ComputableInPolyTime
      (fun a => (List.finRange m).map fun i =>
        if i ∈ I then
          packPartyViewWord (x_bits a) (r_bits a) (c1_bits a) (acc3 a).otCoins
            (in_shares a) (acc3 a).otAns (acc3 a).outMsgs i
        else [])
      input (encList encBits) :=
    mapConst (List.finRange m) fun i _ => by
      by_cases hi : i ∈ I <;> simp only [hi, ↓reduceIte]
      · realize_ppt [packPartyViewWord, gmwViewWord]
      · exact const []
  exact hviewsI.encoding_comp

/-- Sample two independent `Fin m`-indexed families of uniform bit lists with per-party lengths
`w1` and `w2`. -/
@[expose] noncomputable def sampleTwoPiBits (m : ℕ) (w1 w2 : Fin m → ℕ) :
    ProbComp ((Fin m → List Bool) × (Fin m → List Bool)) := do
  let r ← OracleComp.pi (fun i : Fin m => Cslib.BitString.sampleList (w1 i))
  (fun c => (r, c)) <$> OracleComp.pi (fun i : Fin m => Cslib.BitString.sampleList (w2 i))

private theorem isPPTOn_sampleTwoPiBits {α : Type} {input : α ↪ List Bool}
    {m : ℕ} {w1 w2 : α → Fin m → ℕ}
    (hw1 : ∀ i : Fin m, ComputableInPolyTime (fun a => w1 a i) input encUnary)
    (hw2 : ∀ i : Fin m, ComputableInPolyTime (fun a => w2 a i) input encUnary) :
    IsPPTOn input (encProd (encPi encBits) (encPi encBits))
      (fun a => sampleTwoPiBits m (w1 a) (w2 a)) := by
  have _ := isPPTOn_pi_sampleList m hw1
  have _ := isPPTOn_pi_sampleList m hw2
  realize_ppt [sampleTwoPiBits]

private theorem computableInPolyTime_familyRunInput_bits
    {α : Type} {encA : α ↪ List Bool} {m : ℕ} {n : α → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime
      (fun (inp : FamilyRunInput α m n) (i : Fin m) => List.ofFn (inp.inputs i))
      (encFamilyRunInput encA m n) (encPi encBits) := by
  refine pi fun i => ?_
  convert bitsRowWithInput (width := fun inp : FamilyRunInput α m n => n inp.index)
    (word := fun inp : FamilyRunInput α m n =>
      List.ofFn ((Cslib.BitString.blocksEquiv (α := Bool) (m := m) (k := n inp.index)).symm
        inp.inputs))
    (by realize_ppt) (const i.val) (by realize_ppt) using 1
  funext inp
  rw [Cslib.BitString.listRow_eq_ofFn (n inp.index) i,
    Cslib.BitString.ofList_ofFn, Cslib.BitString.block_blocksEquiv_symm]

private theorem listRow_extendCoalitionBits {m len : ℕ} (I : Finset (Fin m))
    (vI : (i : I) → BitString len) (i : Fin m) :
    Cslib.BitString.listRow len i.val (extendCoalitionBits I vI) =
      if hi : i ∈ I then List.ofFn (vI ⟨i, hi⟩) else List.replicate len false := by
  rw [extendCoalitionBits, Cslib.BitString.listRow_eq_ofFn len i,
    Cslib.BitString.ofList_ofFn, Cslib.BitString.block_blocksEquiv_symm]
  dsimp only [GMWCircuit.extendByZero]
  split_ifs with hi
  · rfl
  · exact List.ofFn_const len false

private theorem computableInPolyTime_familySimInput_bits
    {α : Type} {encA : α ↪ List Bool} {m : ℕ} {n k len : α → ℕ} {I : Finset (Fin m)}
    (v : (inp : FamilySimInput α m n k I) → (i : I) → BitString (len inp.index))
    (hlen : ComputableInPolyTime len encA encUnary)
    (hword : ComputableInPolyTime (fun inp => extendCoalitionBits I (v inp))
      (encFamilySimInput encA m n k I) encBits) :
    ComputableInPolyTime
      (fun (inp : FamilySimInput α m n k I) (i : Fin m) =>
        if hi : i ∈ I then List.ofFn (v inp ⟨i, hi⟩) else List.replicate (len inp.index) false)
      (encFamilySimInput encA m n k I) (encPi encBits) := by
  refine pi fun i => ?_
  convert bitsRowWithInput (width := fun inp : FamilySimInput α m n k I => len inp.index)
    (by realize_ppt) (const i.val) hword using 1
  funext inp
  exact (listRow_extendCoalitionBits I (v inp) i).symm

/-- Word-level runner for `Protocol.runEncoded` applied to `gmwOT14RandomizedProtocol` on a
polynomial-time circuit code family `D : α → List (Boolean.Op × List ℕ) × List ℕ`. -/
@[expose] noncomputable def realRunWord {α : Type} (m : ℕ) [NeZero m] (coins n k : α → ℕ)
    (D : α → List (Boolean.Op × List ℕ) × List ℕ)
    (inp : FamilyRunInput α m n) : FunctionOracleComp Unit (List Bool) := do
  let a := inp.index
  let x_bits : Fin m → List Bool := fun i => List.ofFn (inp.inputs i)
  let rc ← ProbOracleComp.sample
    (sampleTwoPiBits m (fun _ => coins a) (fun _ => (n a + coins a) * (m - 1)))
  let in_shares := step1Wires m (n a + coins a) x_bits rc.1 rc.2
  let init2 : Step2Acc m := ⟨in_shares, fun _ => [], fun _ => []⟩
  let acc2 ← (D a).1.foldlM (flip (realGateStep m)) init2
  let outItems := buildOutItems m (k a) Finset.univ (D a).2 acc2.wires (fun _ => [])
  let init3 : Step3Acc m := ⟨acc2.otCoins, acc2.otAns, fun _ => [], fun _ => []⟩
  let acc3 ← List.foldlM (flip (realOutStep m)) init3 outItems
  return packRealOutput m x_bits rc.1 rc.2 in_shares acc3

/-- Word-level simulator for `gmwOT14RandomizedSim` on a polynomial-time circuit code family
`D : α → List (Boolean.Op × List ℕ) × List ℕ`. -/
@[expose] noncomputable def simRunWord {α : Type} (m : ℕ) [NeZero m] (coins n k : α → ℕ)
    (D : α → List (Boolean.Op × List ℕ) × List ℕ)
    (I : Finset (Fin m)) (inp : FamilySimInput α m n k I) : ProbComp (List Bool) := do
  let a := inp.index
  let x_bits : Fin m → List Bool := fun i =>
    if hi : i ∈ I then List.ofFn (inp.inputs ⟨i, hi⟩) else List.replicate (n a) false
  let y_bits : Fin m → List Bool := fun i =>
    if hi : i ∈ I then List.ofFn (inp.outputs ⟨i, hi⟩) else List.replicate (k a) false
  let rc ← sampleTwoPiBits m (fun i => if i ∈ I then coins a else 0)
    (fun _ => (n a + coins a) * (m - 1))
  let in_shares := step1Wires m (n a + coins a) x_bits rc.1 rc.2
  let init2 : Step2Acc m := ⟨in_shares, fun _ => [], fun _ => []⟩
  let acc2 ← (D a).1.foldlM (flip (simGateStep m I)) init2
  let outItems := buildOutItems m (k a) I (D a).2 acc2.wires y_bits
  let init3 : Step3Acc m := ⟨acc2.otCoins, acc2.otAns, fun _ => [], fun _ => []⟩
  let acc3 ← List.foldlM (flip (simOutStep m I)) init3 outItems
  return packSimOutput m I x_bits rc.1 rc.2 in_shares acc3

private theorem isOraclePPTOn_foldlM_flip {α Item Acc : Type}
    {input : α ↪ List Bool} {eItem : Item ↪ List Bool} {eAcc : Acc ↪ List Bool}
    (fallback : Item) {list : α → List Item} {init : α → Acc}
    {step : Item → Acc → FunctionOracleComp Unit Acc}
    (hlist : ComputableInPolyTime list input (encList eItem))
    (hinit : ComputableInPolyTime init input eAcc)
    (hstep : IsOraclePPTOn (encProd eItem eAcc) eAcc (fun p => step p.1 p.2))
    {growth : ℕ} (hgrowth : ∀ item acc next, next ∈ OracleComp.support (step item acc) →
      (eAcc next).length ≤ (eAcc acc).length + growth) :
    IsOraclePPTOn input eAcc (fun a => (list a).foldlM (flip step) (init a)) :=
  IsOraclePPTOn.foldlM_of_bounded_growth fallback hlist hinit
    (hstep.preprocess (input := encProd eAcc eItem) (prepare := fun p : Acc × Item => (p.2, p.1))
      (by realize_ppt))
    (fun acc item => hgrowth item acc)

private theorem isPPTOn_foldlM_flip {α Item Acc : Type}
    {input : α ↪ List Bool} {eItem : Item ↪ List Bool} {eAcc : Acc ↪ List Bool}
    (fallback : Item) {list : α → List Item} {init : α → Acc}
    {step : Item → Acc → ProbComp Acc}
    (hlist : ComputableInPolyTime list input (encList eItem))
    (hinit : ComputableInPolyTime init input eAcc)
    (hstep : IsPPTOn (encProd eItem eAcc) eAcc (fun p => step p.1 p.2))
    {growth : ℕ} (hgrowth : ∀ item acc next, next ∈ (ProbComp.eval (step item acc)).support →
      (eAcc next).length ≤ (eAcc acc).length + growth) :
    IsPPTOn input eAcc (fun a => (list a).foldlM (flip step) (init a)) :=
  IsPPTOn.foldlM_of_bounded_growth fallback hlist hinit
    (hstep.preprocess (input := encProd eAcc eItem) (prepare := fun p : Acc × Item => (p.2, p.1))
      (by realize_ppt))
    (fun acc item => hgrowth item acc)

/-- The word-level real runner `realRunWord` is uniformly oracle-PPT over `encFamilyRunInput`. -/
theorem isOraclePPTOn_realRunWord {α : Type} {encA : α ↪ List Bool}
    (m : ℕ) [NeZero m] {coins n k : α → ℕ}
    {D : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hcoins : ComputableInPolyTime coins encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary)
    (hk : ComputableInPolyTime k encA encUnary)
    (hD : ComputableInPolyTime D encA Boolean.encCode) :
    IsOraclePPTOn (Operation := Unit) (encFamilyRunInput encA m n) encBits
      (realRunWord m coins n k D) := by
  let e0 := encFamilyRunInput encA m n
  let eRC := encProd (encPi (Index := Fin m) encBits) (encPi (Index := Fin m) encBits)
  let e1 := encProd e0 eRC
  let e2 := encProd e1 (encStep2Acc m)
  have _ := computableInPolyTime_familyRunInput_bits (encA := encA) (m := m) hn
  have _ := isPPTOn_sampleTwoPiBits (input := e0) (m := m)
    (w1 := fun inp _ => coins inp.index)
    (w2 := fun inp _ => (n inp.index + coins inp.index) * (m - 1))
    (fun _ => by realize_ppt) (fun _ => by realize_ppt)
  have _ := isOraclePPTOn_foldlM_flip (input := e1) (.const false, [])
    (list := fun p => (D p.1.index).1)
    (init := fun p => ⟨step1Wires m (n p.1.index + coins p.1.index)
        (fun i => List.ofFn (p.1.inputs i)) p.2.1 p.2.2,
      fun _ => [], fun _ => []⟩)
    (by realize_ppt) (by realize_ppt)
    (isOraclePPTOn_realGateStep m) (realGateStep_growth m)
  have _ := isOraclePPTOn_foldlM_flip (input := e2) ⟨0, fun _ => false, false⟩
    (list := fun p => buildOutItems m (k p.1.1.index) Finset.univ (D p.1.1.index).2 p.2.wires
      (fun _ => []))
    (init := fun p => ⟨p.2.otCoins, p.2.otAns, fun _ => [], fun _ => []⟩)
    (by realize_ppt) (by realize_ppt) (isOraclePPTOn_realOutStep m) (realOutStep_growth m)
  realize_ppt [realRunWord]

/-- The word-level coalition simulator `simRunWord` is uniformly PPT over `encFamilySimInput`. -/
theorem isPPTOn_simRunWord {α : Type} {encA : α ↪ List Bool}
    (m : ℕ) [NeZero m] (I : Finset (Fin m)) {coins n k : α → ℕ}
    {D : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hcoins : ComputableInPolyTime coins encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary)
    (hk : ComputableInPolyTime k encA encUnary)
    (hD : ComputableInPolyTime D encA Boolean.encCode) :
    IsPPTOn (encFamilySimInput encA m n k I) encBits
      (simRunWord m coins n k D I) := by
  let e0 := encFamilySimInput encA m n k I
  let eRC := encProd (encPi (Index := Fin m) encBits) (encPi (Index := Fin m) encBits)
  let e1 := encProd e0 eRC
  let e2 := encProd e1 (encStep2Acc m)
  have _ := computableInPolyTime_familySimInput_bits (m := m) (n := n) (k := k) (I := I)
    (fun inp => inp.inputs) hn (by realize_ppt)
  have _ := computableInPolyTime_familySimInput_bits (m := m) (n := n) (k := k) (I := I)
    (fun inp => inp.outputs) hk (by realize_ppt)
  have _ := isPPTOn_sampleTwoPiBits (input := e0) (m := m)
    (w1 := fun inp i => if i ∈ I then coins inp.index else 0)
    (w2 := fun inp _ => (n inp.index + coins inp.index) * (m - 1))
    (fun i => by by_cases hi : i ∈ I <;> simp only [hi, ↓reduceIte] <;> realize_ppt)
    (fun _ => by realize_ppt)
  have _ := isPPTOn_foldlM_flip (input := e1) (.const false, [])
    (list := fun p => (D p.1.index).1)
    (init := fun p => ⟨step1Wires m (n p.1.index + coins p.1.index)
        (fun i => if hi : i ∈ I then List.ofFn (p.1.inputs ⟨i, hi⟩)
          else List.replicate (n p.1.index) false) p.2.1 p.2.2,
      fun _ => [], fun _ => []⟩)
    (by realize_ppt) (by realize_ppt)
    (isPPTOn_simGateStep m I) (simGateStep_growth m I)
  have _ := isPPTOn_foldlM_flip (input := e2) ⟨0, fun _ => false, false⟩
    (list := fun p => buildOutItems m (k p.1.1.index) I (D p.1.1.index).2 p.2.wires
      (fun i => if hi : i ∈ I then List.ofFn (p.1.1.outputs ⟨i, hi⟩)
        else List.replicate (k p.1.1.index) false))
    (init := fun p => ⟨p.2.otCoins, p.2.otAns, fun _ => [], fun _ => []⟩)
    (by realize_ppt) (by realize_ppt) (isPPTOn_simOutStep m I) (simOutStep_growth m I)
  realize_ppt [simRunWord]

end PolyTimeRunner

end Cslib.Crypto.Protocols.MPC
