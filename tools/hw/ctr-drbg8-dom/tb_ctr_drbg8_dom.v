// Copyright (c) 2026 Matthew Doty.
// Licensed under the Apache License, Version 2.0, see LICENSE.
// SPDX-License-Identifier: Apache-2.0
//
// Test bench for ctr_drbg8_dom, the core with its Kreyvium mask generator (Icarus Verilog, on
// the sv2v output). The key and IV bytes arrive as random 2-share sharings. Tests:
//  1. Kreyvium known answers: an instantiate rekeys Kreyvium with key/IV pair j, and the first
//     512 key-stream bits after the initialisation equal those of kreyvium_ref.py. Pair 0 is the
//     test vector of the authors' reference implementation (its 46 published bits are checked by
//     gen_expected.py), pair 1 is random;
//  2. with random key/IV pairs: the CTR_DRBG sequence of tb_ctr_drbg8_dom_core.v (each
//     instantiate and reseed rekeys Kreyvium), then FIPS 197 C.3.
`timescale 1ns/1ps
module tb;
  reg clk = 0, rst = 1, start = 0, ack = 0, use_kat = 0, cap = 0, warm = 0;
  reg [1:0] cmd = 0;
  reg [7:0] seed = 0, smask = 0, ent = 0, emask = 0;
  wire busy, seed_req, out_valid, ent_req;
  wire [7:0] out;
  ctr_drbg8_dom dut (.clk_i(clk), .rst_i(rst), .start_i(start), .cmd_i(cmd),
    .seed_a_i(seed ^ smask), .seed_b_i(smask), .ent_a_i(ent ^ emask), .ent_b_i(emask),
    .ent_ack_i(ack), .ent_req_o(ent_req), .busy_o(busy), .seed_req_o(seed_req),
    .out_valid_o(out_valid), .out_o(out));
  always #5 clk = ~clk;

  `include "tb_expected.vh"

  integer seedv = 13, errors = 0, nb, i, k, j, ncap;
  integer kbase = 0;
  reg [127:0] block;
  reg [NZ-1:0] zs;
  reg [7:0] m;

  always @(posedge clk) begin
    smask <= $random(seedv);
    if (seed_req && dut.u_core.adv) seed <= seed + 8'd1;
  end
  // key/IV handshake: one byte per request, acknowledged for one cycle, fresh shares each time
  always @(negedge clk) begin
    if (ack) begin ack = 0; k = k + 1; end
    else if (ent_req) begin
      ent = use_kat ? KB[kbase + k] : $random(seedv); emask = $random(seedv); ack = 1;
    end
    // capture from the first cycle after this rekeying's initialisation
    if (cap && dut.pst == 3'd3) warm = 1;
    if (cap && warm && dut.pst == 3'd4 && ncap < NZ / 8) begin
      zs[8 * ncap +: 8] = dut.rnd; ncap = ncap + 1;
    end
  end

  task run(input [1:0] cc);
    begin
      k = 0; @(negedge clk); cmd = cc; start = 1;
      wait (busy); @(negedge clk); start = 0;
      nb = 0; block = 0;
      while (busy || out_valid) begin
        @(negedge clk);
        if (out_valid) begin block = {block[119:0], out}; nb = nb + 1; end
      end
    end
  endtask

  initial begin
    repeat (10) @(negedge clk); rst = 0;
    // 1. Kreyvium known answers
    use_kat = 1;
    for (j = 0; j < NK; j = j + 1) begin
      kbase = 32 * j; ncap = 0; warm = 0; cap = 1; seed = 8'h00; run(2'd3); cap = 0;
      if (k != 32 || ncap != NZ / 8) begin
        $display("KAT %0d: %0d key/IV bytes, %0d bytes captured", j, k, ncap); errors = errors + 1;
      end else if (zs !== KZ[j]) begin
        $display("Kreyvium KAT %0d FAIL: %h", j, zs); errors = errors + 1;
      end else $display("Kreyvium KAT %0d ok: z_1..z_%0d", j, NZ);
    end
    // 2. CTR_DRBG and AES with masks from Kreyvium, rekeyed with random key/IV pairs
    use_kat = 0;
    seed = 8'h00; run(2'd3);
    run(2'd1); if (block !== GEN1) begin $display("GEN1 FAIL %h", block); errors = errors + 1; end
    else $display("GEN1 ok %h", block);
    run(2'd1); if (block !== GEN2) begin $display("GEN2 FAIL %h", block); errors = errors + 1; end
    else $display("GEN2 ok %h", block);
    seed = 8'h80; run(2'd2);
    run(2'd1); if (block !== GEN3) begin $display("GEN3 FAIL %h", block); errors = errors + 1; end
    else $display("GEN3 ok %h", block);
    @(negedge clk); while (dut.u_core.cyc != 5'd0) @(negedge clk);
    for (i = 0; i < 32; i = i + 1) begin
      m = $random(seedv); dut.u_core.u_sa.mk[i] = i ^ m; dut.u_core.u_sb.mk[i] = m;
    end
    for (i = 0; i < 16; i = i + 1) begin
      m = $random(seedv);
      dut.u_core.u_sa.v[i] = ((i == 15) ? 8'hfe : 8'h11 * i) ^ m; dut.u_core.u_sb.v[i] = m;
    end
    run(2'd1);
    if (block !== 128'h8ea2b7ca516745bfeafc49904b496089) begin
      $display("C.3 FAIL %h", block); errors = errors + 1;
    end else $display("C.3 ok: %h", block);
    if (errors == 0) $display("ALL TESTS PASSED");
    else $display("%0d ERRORS", errors);
    $finish;
  end
endmodule
