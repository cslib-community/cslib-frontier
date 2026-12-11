/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Digital.BoolExpr
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright

/-!
# The register model of OpenTitan's first-order masked (DOM) AES S-box

OpenTitan's masked S-box `aes_sbox_dom` (`hw/ip/aes/rtl/aes_sbox_dom.sv`, commit
`5b9b68456fbfad3f23f837c9fe025561b0c6e9a4`, `PipelineMul = 1`, forward operation) computes
Canright's inversion (`Cslib.Crypto.AES.Canright`) on two shares `a`, `b` in five clock cycles
with domain-oriented masking. This file transcribes its datapath, module by module, as the
**input of every register** (`prim_flop_en` instance): a vector of Boolean expressions
(`Cslib.Digital.BoolExpr`) in the register outputs, the input shares and the pseudo-random data
`prd_i`, together with the cycle in which the register loads (its write enable `we_i[k]` is set in
cycle `k` of the evaluation). Bit vectors are lists, least significant bit first; `{x, y}` in the
RTL is `y ++ x`.

* `Cslib.Crypto.AES.DomSBox.domDep`: `aes_dom_dep_mul_gf2pn` with `Pipeline = 1`,
  `PreDomIndep = 0` (the blinded DOM-dependent multiplier), its two registers and its output
  shares.
* `Cslib.Crypto.AES.DomSBox.domIndep`: `aes_dom_indep_mul_gf2pn` with `Pipeline = 1`.
* `Cslib.Crypto.AES.DomSBox.inverse4`: `aes_dom_inverse_gf2p4`.
* `Cslib.Crypto.AES.DomSBox.registers`: `aes_dom_inverse_gf2p8` inside `aes_sbox_dom`, from the
  input shares (`data_i`, `mask_i`, through `A2X`) and `prd_i`.

The register names are the RTL instance paths below `aes_sbox_dom`, as the synthesis keeps them;
a register's output is supplied by the caller (`q`), which ties the model to a netlist. The model
is checked against the netlist of `aes_sbox_dom` register by register and cycle by cycle in the
tests (`CslibFrontierTests.AesMasked.SBoxModel`).
-/

@[expose] public section

namespace Cslib.Crypto.AES.DomSBox

open Cslib.Digital (BoolExpr)

/-- A bit vector of expressions, least significant bit first. -/
abbrev Vec := List BoolExpr

/-- Bit `i` of a vector (`false` beyond its width). -/
def get (v : Vec) (i : ℕ) : BoolExpr := v.getD i (.const false)

/-- Bits `lo` to `lo + w - 1` of a vector. -/
def slice (v : Vec) (lo w : ℕ) : Vec := (List.range w).map fun i => get v (lo + i)

/-- Bitwise `xor` of two vectors of width `w`. -/
def xorV (w : ℕ) (u v : Vec) : Vec := (List.range w).map fun i => .xor (get u i) (get v i)

/-- Multiplication in `GF(2²)` (`aes_mul_gf2p2`). -/
def mul2 (g d : Vec) : Vec :=
  let a := BoolExpr.and (get g 1) (get d 1)
  let b := BoolExpr.and (.xor (get g 1) (get g 0)) (.xor (get d 1) (get d 0))
  let c := BoolExpr.and (get g 0) (get d 0)
  [.xor c b, .xor a b]

/-- Scaling by `Ω²` in `GF(2²)` (`aes_scale_omega2_gf2p2`). -/
def scaleOmega2 (g : Vec) : Vec := [.xor (get g 1) (get g 0), get g 0]

/-- Scaling by `Ω` in `GF(2²)` (`aes_scale_omega_gf2p2`). -/
def scaleOmega (g : Vec) : Vec := [get g 1, .xor (get g 1) (get g 0)]

/-- Squaring in `GF(2²)` (`aes_square_gf2p2`). -/
def square2 (g : Vec) : Vec := [get g 1, get g 0]

/-- Multiplication in `GF(2⁴)` (`aes_mul_gf2p4`). -/
def mul4 (γ δ : Vec) : Vec :=
  let a := mul2 (slice γ 2 2) (slice δ 2 2)
  let b := mul2 (xorV 2 (slice γ 2 2) (slice γ 0 2)) (xorV 2 (slice δ 2 2) (slice δ 0 2))
  let c := mul2 (slice γ 0 2) (slice δ 0 2)
  xorV 2 c (scaleOmega2 b) ++ xorV 2 a (scaleOmega2 b)

/-- Squaring and scaling in `GF(2⁴)` (`aes_square_scale_gf2p4_gf2p2`). -/
def squareScale (γ : Vec) : Vec :=
  scaleOmega (square2 (slice γ 0 2)) ++ square2 (xorV 2 (slice γ 2 2) (slice γ 0 2))

/-- The matrix-vector product `aes_mvm` with a constant matrix `M` (rows `M[j]`, bit `7 - j` of
the vector selecting row `j`). -/
def mvm (v : Vec) (M : List ℕ) : Vec :=
  (List.range 8).map fun i => (List.range 8).foldl (fun acc j =>
    if (M.getD j 0).testBit i then .xor acc (get v (7 - j)) else acc) (.const false)

/-- Two shares of a value. -/
structure Shares where
  /-- Share `a`. -/
  a : Vec
  /-- Share `b`. -/
  b : Vec

/-- A register: its instance path, the cycle in which it loads, and its input `d_i`. -/
abbrev Reg := String × ℕ × Vec

/-- **The DOM-dependent multiplier** `aes_dom_dep_mul_gf2pn` (`Pipeline = 1`, `PreDomIndep = 0`)
of width `n` at instance `p`, loading in cycle `k`: its registers `u_prim_flop_ab_yz0`
(`{a_y ⊕ z₀, b_y ⊕ z₀}`) and `u_prim_flop_abxz0_z1` (`{a_x z₀ ⊕ z₁, b_x z₀ ⊕ z₁}`), and its output
shares from the pipelined inputs `xq`, `yq` and the register outputs `q`. -/
def domDep (p : String) (n k : ℕ) (mul : Vec → Vec → Vec) (q : String → Vec)
    (x y xq yq : Shares) (z₀ z₁ : Vec) : List Reg × Shares :=
  let yz0 := p ++ ".u_prim_flop_ab_yz0"
  let xz := p ++ ".u_prim_flop_abxz0_z1"
  let regs : List Reg :=
    [(yz0, k, xorV n y.b z₀ ++ xorV n y.a z₀),
     (xz, k, xorV n (mul x.b z₀) z₁ ++ xorV n (mul x.a z₀) z₁)]
  let byz0 := slice (q yz0) 0 n
  let ayz0 := slice (q yz0) n n
  let bxz := slice (q xz) 0 n
  let axz := slice (q xz) n n
  (regs, ⟨xorV n axz (mul xq.a (xorV n yq.a byz0)), xorV n bxz (mul xq.b (xorV n yq.b ayz0))⟩)

/-- **The DOM-independent multiplier** `aes_dom_indep_mul_gf2pn` (`NPower = 4`, `Pipeline = 1`) at
instance `p`, loading in cycle `k`: its registers `u_prim_flop_abq_z0` (`{z₀ ⊕ a_x b_y,
z₀ ⊕ a_y b_x}`) and `gen_pipeline.u_prim_flop_mul_abx_aby` (`{a_x a_y, b_x b_y}`). -/
def domIndep (p : String) (k : ℕ) (x y : Shares) (z₀ : Vec) : List Reg :=
  [(p ++ ".u_prim_flop_abq_z0", k, xorV 4 z₀ (mul4 y.a x.b) ++ xorV 4 z₀ (mul4 x.a y.b)),
   (p ++ ".gen_pipeline.u_prim_flop_mul_abx_aby", k, mul4 x.b y.b ++ mul4 x.a y.a)]

/-- **The `GF(2⁴)` inverter** `aes_dom_inverse_gf2p4` at instance `p`, its two stages loading in
cycles `k₀` and `k₁`, on the shares `g` with the randomness `prd₂`, `prd₃`: its registers and the
shares of the inverse. -/
def inverse4 (p : String) (k₀ k₁ : ℕ) (q : String → Vec) (g : Shares) (prd₂ prd₃ : Vec) :
    List Reg × Shares :=
  let ss := p ++ ".u_prim_flop_ab_gamma_ss"
  let g10 := p ++ ".u_prim_flop_ab_gamma10"
  let g10q := p ++ ".gen_prim_flop_omega_gamma10.u_prim_flop_ab_gamma10_q"
  let om := p ++ ".gen_prim_flop_omega_gamma10.u_prim_flop_ab_omega_buf"
  let g1 : Shares := ⟨slice g.a 2 2, slice g.b 2 2⟩
  let g0 : Shares := ⟨slice g.a 0 2, slice g.b 0 2⟩
  let ssD (v1 v0 : Vec) := scaleOmega2 (square2 (xorV 2 v1 v0))
  let g1q : Shares := ⟨slice (q g10) 6 2, slice (q g10) 2 2⟩
  let g0q : Shares := ⟨slice (q g10) 4 2, slice (q g10) 0 2⟩
  let m10 := domDep (p ++ ".u_aes_dom_mul_gamma1_gamma0") 2 k₀ mul2 q g1 g0 g1q g0q
    (slice prd₂ 0 2) (slice prd₂ 2 2)
  let omega : Shares := ⟨square2 (xorV 2 m10.2.a (slice (q ss) 2 2)),
    square2 (xorV 2 m10.2.b (slice (q ss) 0 2))⟩
  let g1qq : Shares := ⟨slice (q g10q) 6 2, slice (q g10q) 2 2⟩
  let g0qq : Shares := ⟨slice (q g10q) 4 2, slice (q g10q) 0 2⟩
  let omq : Shares := ⟨slice (q om) 2 2, slice (q om) 0 2⟩
  let m1 := domDep (p ++ ".u_aes_dom_mul_omega_gamma1") 2 k₁ mul2 q g1q omega g1qq omq
    (slice prd₃ 4 2) (slice prd₃ 6 2)
  let m0 := domDep (p ++ ".u_aes_dom_mul_omega_gamma0") 2 k₁ mul2 q omega g0q omq g0qq
    (slice prd₃ 0 2) (slice prd₃ 2 2)
  ([(ss, k₀, ssD g1.b g0.b ++ ssD g1.a g0.a),
    (g10, k₀, g0.b ++ g1.b ++ g0.a ++ g1.a),
    (g10q, k₁, g0q.b ++ g1q.b ++ g0q.a ++ g1q.a),
    (om, k₁, omega.b ++ omega.a)] ++ m10.1 ++ m1.1 ++ m0.1,
   ⟨m1.2.a ++ m0.2.a, m1.2.b ++ m0.2.b⟩)

/-- **The registers of `aes_sbox_dom`** (forward operation, `PipelineMul = 1`): the inverter
`aes_dom_inverse_gf2p8` on the shares `data · A2X`, `mask · A2X`, with `prd_i` split into
`prd₁ = prd_i[7:0]`, `prd₂ = prd_i[11:8]`, `prd₃ = prd_i[19:12]`, `prd₄ = prd_i[27:20]`. -/
def registers (q : String → Vec) (data mask prd : Vec) : List Reg :=
  let p := "u_aes_dom_inverse_gf2p8"
  let y : Shares := ⟨mvm data Canright.A2X, mvm mask Canright.A2X⟩
  let y1 : Shares := ⟨slice y.a 4 4, slice y.b 4 4⟩
  let y0 : Shares := ⟨slice y.a 0 4, slice y.b 0 4⟩
  let ss := p ++ ".u_prim_flop_ab_y_ss"
  let y10 := p ++ ".gen_prim_flop_ab_y10.u_prim_flop_ab_y10"
  let y10qqq := p ++ ".u_prim_flop_ab_y10_qqq"
  let y1q : Shares := ⟨slice (q y10) 12 4, slice (q y10) 4 4⟩
  let y0q : Shares := ⟨slice (q y10) 8 4, slice (q y10) 0 4⟩
  let m := domDep (p ++ ".u_aes_dom_mul_y1_y0") 4 0 mul4 q y1 y0 y1q y0q (slice prd 0 4)
    (slice prd 4 4)
  let gamma : Shares := ⟨xorV 4 (slice (q ss) 4 4) m.2.a, xorV 4 (slice (q ss) 0 4) m.2.b⟩
  let inv := inverse4 (p ++ ".u_aes_dom_inverse_gf2p4") 1 2 q gamma (slice prd 8 4)
    (slice prd 12 8)
  let y1qqq : Shares := ⟨slice (q y10qqq) 12 4, slice (q y10qqq) 4 4⟩
  let y0qqq : Shares := ⟨slice (q y10qqq) 8 4, slice (q y10qqq) 0 4⟩
  [(ss, 0, squareScale (xorV 4 y1.b y0.b) ++ squareScale (xorV 4 y1.a y0.a)),
   (y10, 0, y0.b ++ y1.b ++ y0.a ++ y1.a),
   (y10qqq, 2, y0.b ++ y1.b ++ y0.a ++ y1.a)] ++ m.1 ++ inv.1 ++
    domIndep (p ++ ".u_aes_dom_mul_theta_y1") 3 y1qqq inv.2 (slice prd 24 4) ++
    domIndep (p ++ ".u_aes_dom_mul_theta_y0") 3 inv.2 y0qqq (slice prd 20 4)

/-- **The input of bit `i` of register `r` in cycle `c`**: its input `d_i` if it loads in cycle
`c`, its output `out` (held) otherwise. -/
def regInput (regs : List Reg) (c : ℕ) (r : String) (i : ℕ) (out : BoolExpr) : BoolExpr :=
  match regs.find? (·.1 = r) with
  | some (_, k, d) => if k = c then get d i else out
  | none => out

end Cslib.Crypto.AES.DomSBox
