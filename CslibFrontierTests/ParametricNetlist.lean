/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
public import CslibFrontier.Languages.Electrical.ParametricNetlist
public import CslibFrontier.Languages.Electrical.NetlistCertificate

/-!
# Transfer functions of circuits with symbolic component values

Clients of `CslibFrontier.Languages.Electrical.ParametricNetlist` (issue #10449, milestone 1).
Both circuits are read from netlist text with symbolic values, and both certificates (the
determinant and the adjugate of the symbolic pencil) come from an untrusted exact generator; the
kernel checks them.

* **RC low-pass** (`rcText`), output across the capacitor: for all rational `R` and `C`, every
  checked realization of the netlist at `(R, C)` has the transfer function `1 / (1 + s R C)` at
  every `s` with `1 + s R C ≠ 0` (`rc_transferFunction`).
* **Unity-gain Sallen–Key low-pass** (`skText`): `R₁` from the input to node `a`, `R₂` from `a`
  to `b`, the feedback capacitor `C₁` from `a` to the output, `C₂` from `b` to ground, and the
  op-amp as a unity-gain follower, a VCVS of gain `1` from `b` to the output. The generated
  numerator and denominator are exactly `1` and `1 + C₂ (R₁ + R₂) s + R₁ R₂ C₁ C₂ s²`
  (`sk_numer_den`), the standard transfer function of this stage, and the realization at every
  rational `(R₁, R₂, C₁, C₂)` has it (`sk_transferFunction`).
* **The hypotheses are satisfiable**: at `R = 1 kΩ`, `C = 1 µF` (`rcNumText`) and at
  `R₁ = R₂ = 10 kΩ`, `C₁ = 100 nF`, `C₂ = 47 nF` (`skNumText`) the numeric text parses to the
  netlist at those values, and a certificate of the existing pipeline (`checkText`) is accepted
  for it (`rcNum_check`, `skNum_check`).
* **Only names are parameters** (`braceTexts_rejected`): `parseParam` rejects the expressions
  `{R/2}`, `{R+1}`, `{R-1}`, the number `{1k}` and a parameter as the value of a source.

No positivity of the component values is assumed: the transfer function is the same wherever a
realization exists. Positive values are what `Netlist.check` asks for.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ParametricNetlist

open Cslib.Electrical Cslib.Electrical.Text Cslib.LinearAlgebra Cslib.LinearAlgebra.SymPoly

/-- The parameter vector with the values `l` (`0` beyond). -/
abbrev vals (l : List ℚ) : ℕ → ℚ := fun k => l.getD k 0

/-! ### RC low-pass -/

/-- An RC low-pass with symbolic values, output across the capacitor. -/
def rcText : String := "RC low-pass, symbolic values
V1 in 0 ac 1
R1 in out {R}
C1 out 0 {C}
.probe v out
.end
"

/-- The reading of `rcText`: `R` is parameter `0`, `C` parameter `1`. -/
abbrev rcParsed : ParsedParamNetlist where
  parsed := {
    netlist := { nodes := 2, inputs := 1
                 branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1⟩,
                   ⟨2, 0, .capacitor 1⟩] }
    probes := [.voltage 2 0]
    nodeNames := ["in".toList, "out".toList]
    branchNames := ["V1".toList, "R1".toList, "C1".toList] }
  paramNames := ["r".toList, "c".toList]
  params := [none, some 0, some 1]

theorem rcText_parse : parseParam rcText = .ok rcParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- Two branches spelling one parameter in different case (`{R}`, `{r}`). -/
def sharedText : String := "Shared parameter, two spellings
V1 in 0 ac 1
R1 in out {R}
R2 out 0 {r}
.end
"

/-- **Parameter names are compared in lower case**: both resistors of `sharedText` receive the
one parameter `0`, named `r`. -/
theorem sharedText_params :
    (parseParam sharedText).toOption.map (fun P => (P.paramNames, P.params)) =
      some (["r".toList], [none, some 0, some 0]) := by
  decide +kernel

/-- `rcText` with the value of `R1` or `V1` replaced by an expression, a number or a source
parameter in braces. -/
def braceTexts : List String :=
  ["RC\nV1 in 0 ac 1\nR1 in out {R/2}\nC1 out 0 {C}\n.probe v out\n.end\n",
   "RC\nV1 in 0 ac 1\nR1 in out {R+1}\nC1 out 0 {C}\n.probe v out\n.end\n",
   "RC\nV1 in 0 ac 1\nR1 in out {R-1}\nC1 out 0 {C}\n.probe v out\n.end\n",
   "RC\nV1 in 0 ac 1\nR1 in out {1k}\nC1 out 0 {C}\n.probe v out\n.end\n",
   "RC\nV1 in 0 {E}\nR1 in out {R}\nC1 out 0 {C}\n.probe v out\n.end\n"]

/-- **Only names are parameters**: the expressions `{R/2}`, `{R+1}` and `{R-1}`, the number
`{1k}` and a parameter `{E}` as the value of a source are rejected, while `rcText` is accepted. -/
theorem braceTexts_rejected : braceTexts.all (fun t => (parseParam t).toOption.isNone) = true := by
  decide +kernel

/-- The parametric netlist of `rcText`. -/
abbrev rc : ParamNetlist := rcParsed.toParamNetlist

/-- At `p`, the resistor is `p 0` and the capacitor `p 1`. -/
theorem rc_inst (p : ℕ → ℚ) : rc.inst p = ⟨2, 1,
    [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor (p 0)⟩, ⟨2, 0, .capacitor (p 1)⟩]⟩ :=
  rfl

/-- The certificate of `rcText`: the determinant and the adjugate of the pencil. -/
def rcCert : ParamCert where
  den := [⟨[], 1⟩, ⟨[0, 1, 2], 1⟩]
  adj := [
    [[], [], [⟨[], 1⟩, ⟨[0, 1, 2], 1⟩], [], []],
    [[], [⟨[1], 1⟩], [⟨[], 1⟩], [⟨[], 1⟩], [⟨[1], 1⟩]],
    [[⟨[], 1⟩, ⟨[0, 1, 2], 1⟩], [⟨[], 1⟩], [⟨[0, 2], -1⟩], [⟨[0, 2], -1⟩], [⟨[], 1⟩]],
    [[], [⟨[], -1⟩], [⟨[0, 2], 1⟩], [⟨[0, 2], 1⟩], [⟨[], -1⟩]],
    [[], [⟨[0, 1, 2], 1⟩], [⟨[0, 2], 1⟩], [⟨[0, 2], 1⟩], [⟨[], -1⟩]]]

theorem rc_check : rcCert.check rc = true := by decide +kernel

theorem rc_numer : isZero (rcCert.numer rc rcParsed.parsed.probes 0 0 ++ scale (-1) (const 1)) =
    true := by
  decide +kernel

/-- **The RC low-pass from symbolic netlist text.** For all rational `R` and `C`, every checked
realization of `rcText` at `(R, C)` (accepted structured certificates `d`, `e`) has the transfer
function `1 / (1 + s R C)` at every `s ∈ ℂ` with `1 + s R C ≠ 0`. -/
theorem rc_transferFunction (R C : ℚ) {d : SparseDecouplingCert} {e : SparseRealizationCert}
    (hd : d.check (rc.inst (vals [R, C])).size (rc.inst (vals [R, C])).eSparse
      (rc.inst (vals [R, C])).fSparse = true)
    (he : e.check d (rc.inst (vals [R, C])).size (rc.inst (vals [R, C])).eSparse
      (rc.inst (vals [R, C])).fSparse (rc.inst (vals [R, C])).gSparse = true)
    {s : ℂ} (hs : 1 + s * R * C ≠ 0) :
    ((rc.inst (vals [R, C])).sparseRealization d e rcParsed.parsed.probes).transferFunction s
      (0 : Fin 1) (0 : Fin 1) =
      1 / (1 + s * R * C) := by
  have hden : SymPoly.eval (ParamNetlist.pt s fun k => ((vals [R, C] k : ℚ) : ℂ)) rcCert.den =
      1 + s * R * C := by
    simp [SymPoly.eval, SymPoly.toMvPolynomial, rcCert, ParamNetlist.pt]
    ring
  have key := ParamCert.sparseRealization_transferFunction_eq rc_check (vals [R, C]) hd he
    rcParsed.parsed.probes (hden ▸ hs) ⟨0, by decide⟩ ⟨0, by decide⟩
  rw [hden, eval_eq_of_isZero_sub _ rc_numer, eval_const, map_one] at key
  exact key

/-- The RC low-pass at `R = 1 kΩ`, `C = 1 µF`. -/
def rcNumText : String := "RC low-pass, R = 1k, C = 1u
V1 in 0 ac 1
R1 in out 1k
C1 out 0 1u
.probe v out
.end
"

theorem rcNumText_parse :
    parse rcNumText = .ok { rcParsed.parsed with netlist := rc.inst (vals [1000, 1/1000000]) } :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- An accepted certificate of the existing pipeline for `rcNumText`, from the untrusted
generator of the text pipeline. -/
def rcNumCert : NetlistCert where
  dec := {
    k := 1
    r := 4
    T := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Tᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    U := [[(4, 1)], [(0, 1)], [(1, 1)], [(3, 1)], [(2, 1)]]
    Uᵢ := [[(1, 1)], [(2, 1)], [(4, 1)], [(3, 1)], [(0, 1)]]
    LE := [[(0, 1)]]
    UE := [[(0, (1/1000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)]]
    UF := [[(0, (-1)), (2, (-1))], [(1, (-1)), (2, 1)], [(2, (-1000)), (3, 1)], [(3, (-1))]]
    K := [[(0, (-1/1000 : ℚ))], [(0, (1/1000 : ℚ))], [(0, (1/1000 : ℚ))], []]
    A := [[-1000]] }
  real := { W := [[(0, (1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1/1000 : ℚ))], [(0, (-1))]]
            B := [[(0, 1000)]] }
  z₀ := [0, 0, 0, 0, 0]
  P := [[(8589935/17179869184 : ℚ)]]
  lyap := ⟨⟨[[1]], [(8589935/17179869184 : ℚ)]⟩,
    ⟨[[1]], [(1073741875/1073741824 : ℚ)]⟩⟩

theorem rcNum_check : checkText rcNumText rcNumCert = true := by decide +kernel

/-- **The hypotheses of `rc_transferFunction` hold**: at `R = 1 kΩ`, `C = 1 µF` the certificate
of the text pipeline is accepted, and its realization has the transfer function
`1 / (1 + s / 1000)`. -/
theorem rcNum_transferFunction {s : ℂ} (hs : 1 + s / 1000 ≠ 0) :
    ((rc.inst (vals [1000, 1/1000000])).sparseRealization rcNumCert.dec rcNumCert.real
      rcParsed.parsed.probes).transferFunction s (0 : Fin 1) (0 : Fin 1) = 1 / (1 + s / 1000) := by
  have h := rcNum_check
  simp only [checkText, rcNumText_parse, NetlistCert.check, Bool.and_eq_true] at h
  have e : s * ((1000 : ℚ) : ℂ) * ((1/1000000 : ℚ) : ℂ) = s / 1000 := by push_cast; ring
  rw [← e] at hs ⊢
  exact rc_transferFunction 1000 (1/1000000) h.1.1.1.2 h.1.1.2 hs

/-! ### Unity-gain Sallen–Key low-pass -/

/-- A unity-gain Sallen–Key low-pass with symbolic values: `R₁` from the input to `a`, `R₂` from
`a` to `b`, the feedback capacitor `C₁` from `a` to the output, `C₂` from `b` to ground, and the
op-amp as a unity-gain follower (a VCVS of gain `1` from `b`). -/
def skText : String := "Sallen-Key low-pass, unity gain, symbolic values
V1 in 0 ac 1
R1 in a {R1}
R2 a b {R2}
C1 a out {C1}
C2 b 0 {C2}
E1 out 0 b 0 1
.probe v out
.end
"

/-- The reading of `skText`: `R₁, R₂, C₁, C₂` are the parameters `0, 1, 2, 3`. -/
abbrev skParsed : ParsedParamNetlist where
  parsed := {
    netlist := { nodes := 4, inputs := 1
                 branches := [⟨1, 0, .voltageSource 0 (some 0)⟩, ⟨1, 2, .resistor 1⟩,
                   ⟨2, 3, .resistor 1⟩, ⟨2, 4, .capacitor 1⟩, ⟨3, 0, .capacitor 1⟩,
                   ⟨4, 0, .vcvs 1 3 0⟩] }
    probes := [.voltage 4 0]
    nodeNames := ["in".toList, "a".toList, "b".toList, "out".toList]
    branchNames := ["V1".toList, "R1".toList, "R2".toList, "C1".toList, "C2".toList,
      "E1".toList] }
  paramNames := ["r1".toList, "r2".toList, "c1".toList, "c2".toList]
  params := [none, some 0, some 1, some 2, some 3, none]

theorem skText_parse : parseParam skText = .ok skParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The parametric netlist of `skText`. -/
abbrev sk : ParamNetlist := skParsed.toParamNetlist

/-- The certificate of `skText`: the determinant and the adjugate of the pencil. -/
def skCert : ParamCert where
  den := [⟨[], 1⟩, ⟨[0, 0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩]
  adj := [
    [[], [], [], [], [⟨[], 1⟩, ⟨[0, 0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩], [], [], [],
     [], []],
    [[], [⟨[0, 1, 2, 4], 1⟩, ⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩], [], [⟨[], 1⟩,
     ⟨[0, 2, 4], 1⟩], [⟨[], 1⟩, ⟨[0, 2, 4], 1⟩], [⟨[0, 1, 3], 1⟩, ⟨[0, 1, 4], -1⟩],
     [⟨[0, 1, 2, 4], 1⟩, ⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩], [⟨[0, 0, 1, 2, 3, 4], 1⟩,
     ⟨[0, 1, 3], 1⟩]],
    [[], [⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩, ⟨[2], 1⟩], [], [⟨[], 1⟩], [⟨[], 1⟩], [⟨[], 1⟩,
     ⟨[0, 1, 3], 1⟩], [⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩, ⟨[2], 1⟩], [⟨[0, 1, 3], 1⟩]],
    [[], [⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩, ⟨[2], 1⟩], [], [⟨[], 1⟩], [⟨[], 1⟩], [⟨[], 1⟩,
     ⟨[0, 1, 3], 1⟩], [⟨[1], 1⟩], [⟨[0, 1, 2, 3], 1⟩, ⟨[1], 1⟩, ⟨[2], 1⟩], [⟨[], 1⟩,
     ⟨[0, 0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 3], 1⟩, ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩]],
    [[⟨[], 1⟩, ⟨[0, 0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩], [⟨[], 1⟩, ⟨[0, 2, 4], 1⟩],
     [⟨[], 1⟩, ⟨[0, 2, 3], 1⟩], [], [⟨[0, 0, 2, 3, 4], -1⟩, ⟨[0, 4], -1⟩], [⟨[0, 0, 2, 3, 4], -1⟩,
     ⟨[0, 4], -1⟩], [⟨[0, 3], 1⟩, ⟨[0, 4], -1⟩], [⟨[], 1⟩, ⟨[0, 2, 4], 1⟩], [⟨[], 1⟩,
     ⟨[0, 2, 3], 1⟩], [⟨[0, 0, 2, 3, 4], 1⟩, ⟨[0, 3], 1⟩]],
    [[], [⟨[], -1⟩, ⟨[0, 2, 4], -1⟩], [⟨[], -1⟩, ⟨[0, 2, 3], -1⟩], [], [⟨[0, 0, 2, 3, 4], 1⟩,
     ⟨[0, 4], 1⟩], [⟨[0, 0, 2, 3, 4], 1⟩, ⟨[0, 4], 1⟩], [⟨[0, 3], -1⟩, ⟨[0, 4], 1⟩], [⟨[], -1⟩,
     ⟨[0, 2, 4], -1⟩], [⟨[], -1⟩, ⟨[0, 2, 3], -1⟩], [⟨[0, 0, 2, 3, 4], -1⟩, ⟨[0, 3], -1⟩]],
    [[], [⟨[0, 1, 4], 1⟩], [⟨[], -1⟩], [], [⟨[0, 4], 1⟩], [⟨[0, 4], 1⟩], [⟨[0, 0, 1, 3, 4], 1⟩,
     ⟨[0, 4], 1⟩], [⟨[0, 1, 4], 1⟩], [⟨[], -1⟩], [⟨[0, 0, 1, 3, 4], 1⟩]],
    [[], [⟨[0, 0, 1, 2, 3, 4], 1⟩], [⟨[0, 2, 3], -1⟩], [], [⟨[0, 0, 2, 3, 4], 1⟩],
     [⟨[0, 0, 2, 3, 4], 1⟩], [⟨[0, 0, 1, 3, 4], -1⟩, ⟨[0, 3], -1⟩], [⟨[], -1⟩, ⟨[0, 1, 4], -1⟩,
     ⟨[0, 2, 4], -1⟩], [⟨[0, 2, 3], -1⟩], [⟨[0, 0, 1, 3, 4], -1⟩, ⟨[0, 0, 2, 3, 4], -1⟩,
     ⟨[0, 3], -1⟩]],
    [[], [⟨[0, 1, 4], 1⟩], [⟨[0, 0, 1, 2, 3, 4], 1⟩, ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩], [],
     [⟨[0, 4], 1⟩], [⟨[0, 4], 1⟩], [⟨[0, 0, 1, 3, 4], 1⟩, ⟨[0, 4], 1⟩], [⟨[0, 1, 4], 1⟩],
     [⟨[], -1⟩], [⟨[0, 0, 1, 3, 4], 1⟩]],
    [[], [⟨[0, 0, 1, 2, 3, 4], 1⟩], [⟨[0, 2, 3], -1⟩], [⟨[], 1⟩, ⟨[0, 0, 1, 2, 3, 4], 1⟩,
     ⟨[0, 1, 4], 1⟩, ⟨[0, 2, 4], 1⟩], [⟨[0, 0, 2, 3, 4], 1⟩], [⟨[0, 0, 2, 3, 4], 1⟩],
     [⟨[0, 0, 1, 3, 4], -1⟩, ⟨[0, 3], -1⟩], [⟨[], -1⟩, ⟨[0, 1, 4], -1⟩, ⟨[0, 2, 4], -1⟩],
     [⟨[0, 2, 3], -1⟩], [⟨[0, 0, 1, 3, 4], -1⟩, ⟨[0, 0, 2, 3, 4], -1⟩, ⟨[0, 3], -1⟩]]]

theorem sk_check : skCert.check sk = true := by decide +kernel

theorem sk_numer : isZero (skCert.numer sk skParsed.parsed.probes 0 0 ++ scale (-1) (const 1)) =
    true := by
  decide +kernel

/-- **The acceptance test of #10449.** The generated numerator and denominator of the Sallen–Key
stage are `1` and `1 + C₂ (R₁ + R₂) s + R₁ R₂ C₁ C₂ s²`, with the variables `X 0 = s`,
`X 1 = R₁`, `X 2 = R₂`, `X 3 = C₁` and `X 4 = C₂` (common factor `1`). -/
theorem sk_numer_den :
    (skCert.numer sk skParsed.parsed.probes 0 0).toMvPolynomial = 1 ∧
      skCert.den.toMvPolynomial =
        1 + MvPolynomial.X 4 * (MvPolynomial.X 1 + MvPolynomial.X 2) * MvPolynomial.X 0 +
          MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 *
            MvPolynomial.X 0 ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [toMvPolynomial_eq_of_isZero_sub sk_numer, toMvPolynomial_const, map_one]
  · simp [toMvPolynomial, skCert]
    ring

/-- **The unity-gain Sallen–Key low-pass from symbolic netlist text.** For all rational
`R₁, R₂, C₁, C₂`, every checked realization of `skText` at these values has the transfer function
`1 / (1 + C₂ (R₁ + R₂) s + R₁ R₂ C₁ C₂ s²)` at every `s ∈ ℂ` where the denominator is nonzero.
This is the standard transfer function of the unity-gain Sallen–Key low-pass, with `C₁` the
feedback capacitor and `C₂` the capacitor to ground. -/
theorem sk_transferFunction (R₁ R₂ C₁ C₂ : ℚ) {d : SparseDecouplingCert}
    {e : SparseRealizationCert}
    (hd : d.check (sk.inst (vals [R₁, R₂, C₁, C₂])).size (sk.inst (vals [R₁, R₂, C₁, C₂])).eSparse
      (sk.inst (vals [R₁, R₂, C₁, C₂])).fSparse = true)
    (he : e.check d (sk.inst (vals [R₁, R₂, C₁, C₂])).size
      (sk.inst (vals [R₁, R₂, C₁, C₂])).eSparse (sk.inst (vals [R₁, R₂, C₁, C₂])).fSparse
      (sk.inst (vals [R₁, R₂, C₁, C₂])).gSparse = true)
    {s : ℂ} (hs : 1 + C₂ * (R₁ + R₂) * s + R₁ * R₂ * C₁ * C₂ * s ^ 2 ≠ 0) :
    ((sk.inst (vals [R₁, R₂, C₁, C₂])).sparseRealization d e skParsed.parsed.probes
      ).transferFunction s (0 : Fin 1) (0 : Fin 1) =
      1 / (1 + C₂ * (R₁ + R₂) * s + R₁ * R₂ * C₁ * C₂ * s ^ 2) := by
  have hden :
      SymPoly.eval (ParamNetlist.pt s fun k => ((vals [R₁, R₂, C₁, C₂] k : ℚ) : ℂ)) skCert.den =
      1 + C₂ * (R₁ + R₂) * s + R₁ * R₂ * C₁ * C₂ * s ^ 2 := by
    rw [SymPoly.eval, sk_numer_den.2]
    simp [ParamNetlist.pt]
  have key := ParamCert.sparseRealization_transferFunction_eq sk_check (vals [R₁, R₂, C₁, C₂]) hd
    he skParsed.parsed.probes (hden ▸ hs) ⟨0, by decide⟩ ⟨0, by decide⟩
  rw [hden, eval_eq_of_isZero_sub _ sk_numer, eval_const, map_one] at key
  exact key

/-- The Sallen–Key stage at `R₁ = R₂ = 10 kΩ`, `C₁ = 100 nF`, `C₂ = 47 nF`. -/
def skNumText : String := "Sallen-Key low-pass, unity gain
V1 in 0 ac 1
R1 in a 10k
R2 a b 10k
C1 a out 100n
C2 b 0 47n
E1 out 0 b 0 1
.probe v out
.end
"

theorem skNumText_parse : parse skNumText = .ok { skParsed.parsed with
    netlist := sk.inst (vals [10000, 10000, 1/10000000, 47/1000000000]) } :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- An accepted certificate of the existing pipeline for `skNumText`, from the untrusted
generator of the text pipeline. -/
def skNumCert : NetlistCert where
  dec := {
    k := 2
    r := 8
    T := [[(8, 1)], [(7, 1)], [(0, 1)], [(2, 1)], [(3, 1)], [(1, 1)], [(5, 1)], [(6, 1)], [(4,
    1)], [(9, 1)]]
    Tᵢ := [[(2, 1)], [(5, 1)], [(3, 1)], [(4, 1)], [(8, 1)], [(6, 1)], [(7, 1)], [(1, 1)], [(0,
    1)], [(9, 1)]]
    U := [[(8, 1)], [(1, 1), (9, 1)], [(0, 1)], [(9, 1)], [(2, 1)], [(6, 1)], [(7, 1)], [(5, 1)],
    [(3, 1)], [(4, 1)]]
    Uᵢ := [[(2, 1)], [(1, 1), (3, (-1))], [(4, 1)], [(8, 1)], [(9, 1)], [(7, 1)], [(5, 1)], [(6,
    1)], [(0, 1)], [(3, 1)]]
    LE := [[(0, 1)], [(1, 1)]]
    UE := [[(0, (47/1000000000 : ℚ))], [(1, (1/10000000 : ℚ))]]
    LF := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)]]
    UF := [[(0, (-1)), (4, (-1))], [(1, (-1)), (5, 1)], [(2, (-1)), (3, 1)], [(3, (-1)), (4, 1),
    (5, (-1))], [(4, (-10000)), (6, 1), (7, (-1))], [(5, (-10000)), (7, 1)], [(6, (-1))], [(7,
    (-1))]]
    K := [[(0, (-1/10000 : ℚ)), (1, (-1/10000 : ℚ))], [(1, (-1/10000 : ℚ))], [(0, (1/10000 : ℚ)),
    (1, (1/5000 : ℚ))], [(0, (1/10000 : ℚ)), (1, (1/5000 : ℚ))], [(0, (1/10000 : ℚ)), (1,
    (1/10000 : ℚ))], [(1, (-1/10000 : ℚ))], [], [(0, (-1))]]
    A := [[0, (100000/47 : ℚ)], [-1000, -2000]] }
  real := { W := [[(0, (1/10000 : ℚ))], [], [(0, (-1/10000 : ℚ))], [(0, (-1/10000 : ℚ))], [(0,
    (-1/10000 : ℚ))], [], [(0, (-1))], []]
            B := [[], [(0, 1000)]] }
  z₀ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  P := [[(3597035/4294967296 : ℚ), (8589935/17179869184 : ℚ)], [(8589935/17179869184 : ℚ),
    (3358299/4294967296 : ℚ)]]
  lyap := ⟨⟨[[1], [(1717987/2877628 : ℚ), 1]], [(3597035/4294967296 : ℚ),
    (23898344278243/49437272600215552 : ℚ)]⟩,
    ⟨[[1], [(51/403726945 : ℚ), 1]], [(1073741875/1073741824 : ℚ),
    (4074885941019114475/4074885959429128192 : ℚ)]⟩⟩

theorem skNum_check : checkText skNumText skNumCert = true := by decide +kernel

/-- **The hypotheses of `sk_transferFunction` hold** at `R₁ = R₂ = 10 kΩ`, `C₁ = 100 nF`,
`C₂ = 47 nF`: the certificate of the text pipeline is accepted, and its realization has the
transfer function `1 / (1 + 47 s / 50000 + 47 s² / 100000000)`. -/
theorem skNum_transferFunction {s : ℂ}
    (hs : 1 + 47 * s / 50000 + 47 * s ^ 2 / 100000000 ≠ 0) :
    ((sk.inst (vals [10000, 10000, 1/10000000, 47/1000000000])).sparseRealization
      skNumCert.dec skNumCert.real skParsed.parsed.probes).transferFunction s
        (0 : Fin 1) (0 : Fin 1) =
      1 / (1 + 47 * s / 50000 + 47 * s ^ 2 / 100000000) := by
  have h := skNum_check
  simp only [checkText, skNumText_parse, NetlistCert.check, Bool.and_eq_true] at h
  have e : 1 + ((47/1000000000 : ℚ) : ℂ) * (((10000 : ℚ) : ℂ) + ((10000 : ℚ) : ℂ)) * s +
      ((10000 : ℚ) : ℂ) * ((10000 : ℚ) : ℂ) * ((1/10000000 : ℚ) : ℂ) *
        ((47/1000000000 : ℚ) : ℂ) * s ^ 2 = 1 + 47 * s / 50000 + 47 * s ^ 2 / 100000000 := by
    push_cast; ring
  rw [← e] at hs ⊢
  exact sk_transferFunction 10000 10000 (1/10000000) (47/1000000000) h.1.1.1.2 h.1.1.2 hs

end CslibFrontierTests.ParametricNetlist
