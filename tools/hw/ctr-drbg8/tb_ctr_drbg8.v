// Copyright (c) 2026 Matthew Doty.
// Licensed under the Apache License, Version 2.0, see LICENSE.
// SPDX-License-Identifier: Apache-2.0
//
// Test bench for ctr_drbg8 (Icarus Verilog, on the sv2v output). Three tests:
//  1. FIPS 197 (2001), Appendix C.3: with Key = 000102..1f and V = 00112233..eefe, a generate
//     outputs AES-256(Key, V + 1) = AES-256(Key, 00112233..ff) = 8ea2b7ca516745bfeafc49904b496089.
//  2. FIPS 197, Appendix A.3: with Key = 603deb10..., the key words w[8..59] produced by the key
//     schedule during that generate's first AES call are those of the appendix.
//  3. CTR_DRBG: instantiate with the seed 00 01 .. 2f, two generates, a reseed with 80 81 .. af and
//     a generate, against ref_ctr_drbg.py (itself checked against FIPS 197 and the NIST CAVP
//     CTR_DRBG AES-256 no-df vectors).
`timescale 1ns/1ps
module tb;
  reg clk = 0, rst = 1, start = 0;
  reg [1:0] cmd = 0;
  reg [7:0] seed = 0;   // the next seed byte; advances after every byte consumed
  wire busy, seed_req, out_valid;
  wire [7:0] out;
  ctr_drbg8 dut (.clk_i(clk), .rst_i(rst), .start_i(start), .cmd_i(cmd), .seed_i(seed),
                 .busy_o(busy), .seed_req_o(seed_req), .out_valid_o(out_valid), .out_o(out));
  always #5 clk = ~clk;
  always @(posedge clk) if (seed_req) seed <= seed + 8'd1;

  `include "tb_expected.vh"

  // A.3: w[8..59], most significant byte first
  reg [31:0] a3 [0:51];
  initial begin
    a3[ 0]=32'h9ba35411; a3[ 1]=32'h8e6925af; a3[ 2]=32'ha51a8b5f; a3[ 3]=32'h2067fcde;
    a3[ 4]=32'ha8b09c1a; a3[ 5]=32'h93d194cd; a3[ 6]=32'hbe49846e; a3[ 7]=32'hb75d5b9a;
    a3[ 8]=32'hd59aecb8; a3[ 9]=32'h5bf3c917; a3[10]=32'hfee94248; a3[11]=32'hde8ebe96;
    a3[12]=32'hb5a9328a; a3[13]=32'h2678a647; a3[14]=32'h98312229; a3[15]=32'h2f6c79b3;
    a3[16]=32'h812c81ad; a3[17]=32'hdadf48ba; a3[18]=32'h24360af2; a3[19]=32'hfab8b464;
    a3[20]=32'h98c5bfc9; a3[21]=32'hbebd198e; a3[22]=32'h268c3ba7; a3[23]=32'h09e04214;
    a3[24]=32'h68007bac; a3[25]=32'hb2df3316; a3[26]=32'h96e939e4; a3[27]=32'h6c518d80;
    a3[28]=32'hc814e204; a3[29]=32'h76a9fb8a; a3[30]=32'h5025c02d; a3[31]=32'h59c58239;
    a3[32]=32'hde136967; a3[33]=32'h6ccc5a71; a3[34]=32'hfa256395; a3[35]=32'h9674ee15;
    a3[36]=32'h5886ca5d; a3[37]=32'h2e2f31d7; a3[38]=32'h7e0af1fa; a3[39]=32'h27cf73c3;
    a3[40]=32'h749c47ab; a3[41]=32'h18501dda; a3[42]=32'he2757e4f; a3[43]=32'h7401905a;
    a3[44]=32'hcafaaae3; a3[45]=32'he4d59b34; a3[46]=32'h9adf6ace; a3[47]=32'hbd10190d;
    a3[48]=32'hfe4890d1; a3[49]=32'he6188d0b; a3[50]=32'h046df344; a3[51]=32'h706c631e;
  end

  integer errors = 0, nk = 0, nb, i;
  reg [127:0] block;
  reg [31:0] word;
  reg watch_keys = 0;

  // capture the key bytes the schedule writes (cycles 16-31 of round frames 1-13), first call
  always @(posedge clk) if (watch_keys && dut.kupd && dut.call == 0) begin
    word = {word[23:0], dut.kt ^ (dut.odd ? dut.kr[16] : dut.kr[0])};
    if (dut.u[1:0] == 2'd3) begin
      if (word !== a3[nk]) begin
        $display("A.3 FAIL w[%0d] = %h, expected %h", nk + 8, word, a3[nk]); errors = errors + 1;
      end
      nk = nk + 1;
    end
  end

  task run(input [1:0] c);
    begin
      @(negedge clk); cmd = c; start = 1;
      wait (busy); @(negedge clk); start = 0;
      nb = 0; block = 0;
      while (busy) begin
        @(negedge clk);
        if (out_valid) begin block = {block[119:0], out}; nb = nb + 1; end
      end
    end
  endtask

  task set_state(input [255:0] key, input [127:0] v);
    begin
      // in cycle 0 of a frame the heads of the rings hold byte 0
      @(negedge clk); while (dut.cyc != 5'd0) @(negedge clk);
      for (i = 0; i < 32; i = i + 1) dut.mk[i] = key[255 - 8 * i -: 8];
      for (i = 0; i < 16; i = i + 1) dut.v[i] = v[127 - 8 * i -: 8];
    end
  endtask

  initial begin
    repeat (40) @(negedge clk); rst = 0;
    // 1. FIPS 197 C.3
    set_state(256'h000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,
              128'h00112233445566778899aabbccddeefe);
    run(2'd1);
    if (block !== 128'h8ea2b7ca516745bfeafc49904b496089 || nb != 16) begin
      $display("C.3 FAIL: %h (%0d bytes)", block, nb); errors = errors + 1;
    end else $display("C.3 ok: %h", block);
    // 2. FIPS 197 A.3
    set_state(256'h603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4, 128'h0);
    watch_keys = 1; run(2'd1); watch_keys = 0;
    if (nk != 52) begin $display("A.3 FAIL: %0d words", nk); errors = errors + 1; end
    else $display("A.3 ok: w[8..59]");
    // 3. CTR_DRBG
    seed = 8'h00; run(2'd3);
    run(2'd1); if (block !== GEN1) begin $display("GEN1 FAIL %h", block); errors = errors + 1; end
    run(2'd1); if (block !== GEN2) begin $display("GEN2 FAIL %h", block); errors = errors + 1; end
    seed = 8'h80; run(2'd2);
    run(2'd1); if (block !== GEN3) begin $display("GEN3 FAIL %h", block); errors = errors + 1; end
    if (errors == 0) $display("ALL TESTS PASSED");
    else $display("%0d ERRORS", errors);
    $finish;
  end
endmodule
