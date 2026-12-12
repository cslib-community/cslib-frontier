// Copyright (c) 2026 Matthew Doty.
// Licensed under the Apache License, Version 2.0, see LICENSE.
// SPDX-License-Identifier: Apache-2.0
//
// Test bench for ctr_drbg8_dom_core (Icarus Verilog, on the sv2v output), with random masks
// everywhere: rnd_i is a fresh $random byte every cycle, Key and V are written as random 2-share
// sharings, and the provided data arrives as a random sharing. A generate request outputs
// AES-256(Key, V + 1), so setting Key and V tests the AES. Tests:
//  1. FIPS 197 (2001), Appendix C.3, as in tb_ctr_drbg8.v;
//  2. FIPS 197, Appendix A.3: the key words w[8..59] (both shares combined);
//  3. NIST CAVP AES-256 encryption vectors (cavp_aes256.vh), with V = plaintext - 1;
//  4. AES-256(K, V + 1) for V with long carries, the 2^128 wrap and random V (gen_expected.py);
//  5. CTR_DRBG: instantiate, two generates, a reseed and a generate against ref_ctr_drbg.py.
`timescale 1ns/1ps
module tb;
  reg clk = 0, rst = 1, start = 0;
  reg [1:0] cmd = 0;
  reg [7:0] seed = 0;
  reg [7:0] smask = 0;
  reg [7:0] rnd = 0;
  wire busy, seed_req, out_valid;
  wire [7:0] out;
  ctr_drbg8_dom_core dut (.clk_i(clk), .rst_i(rst), .start_i(start), .cmd_i(cmd),
    .seed_a_i(seed ^ smask), .seed_b_i(smask), .rnd_i(rnd),
    .busy_o(busy), .seed_req_o(seed_req), .out_valid_o(out_valid), .out_o(out));
  always #5 clk = ~clk;
  integer seedv = 10769;
  always @(posedge clk) begin
    rnd <= $random(seedv);
    smask <= $random(seedv);
    if (seed_req && dut.adv) seed <= seed + 8'd1;
  end

  `include "tb_expected.vh"
  `include "cavp_aes256.vh"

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

  integer errors = 0, nk = 0, nb, i, x, cycles;
  reg [127:0] block;
  reg [31:0] word;
  reg watch_keys = 0;
  reg [7:0] m;

  // the S-box's PRD is held during each evaluation: unchanged after every cycle in which an
  // evaluation runs and does not end (a cycle with sbox_use and no sbox_req)
  reg [27:0] prd_prev; reg prd_hold = 1'b0; integer n_eval = 0;
  always @(posedge clk) begin
    if (prd_hold && dut.prd_q !== prd_prev) begin
      $display("PRD FAIL: changed during an evaluation"); errors = errors + 1;
    end
    if (dut.sbox_use && dut.sbox_req) n_eval = n_eval + 1;
    prd_hold <= dut.sbox_use && !dut.sbox_req;
    prd_prev <= dut.prd_q;
  end

  always @(posedge clk) if (watch_keys && dut.adv && dut.kupd && dut.call == 0) begin
    word = {word[23:0], (dut.u_sa.kt ^ dut.u_sb.kt)
            ^ (dut.odd ? (dut.u_sa.kr[16] ^ dut.u_sb.kr[16]) : (dut.u_sa.kr[0] ^ dut.u_sb.kr[0]))};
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
      nb = 0; block = 0; cycles = 1;
      while (busy || out_valid) begin
        @(negedge clk); cycles = cycles + 1;
        if (out_valid) begin block = {block[119:0], out}; nb = nb + 1; end
      end
    end
  endtask

  task set_state(input [255:0] key, input [127:0] v);
    begin
      @(negedge clk); while (dut.cyc != 5'd0 || dut.busy_o) @(negedge clk);
      for (i = 0; i < 32; i = i + 1) begin
        m = $random(seedv);
        dut.u_sa.mk[i] = key[255 - 8 * i -: 8] ^ m; dut.u_sb.mk[i] = m;
      end
      for (i = 0; i < 16; i = i + 1) begin
        m = $random(seedv);
        dut.u_sa.v[i] = v[127 - 8 * i -: 8] ^ m; dut.u_sb.v[i] = m;
      end
    end
  endtask

  initial begin
    repeat (40) @(negedge clk); rst = 0;
    set_state(256'h000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f,
              128'h00112233445566778899aabbccddeefe);
    run(2'd1);
    if (block !== 128'h8ea2b7ca516745bfeafc49904b496089 || nb != 16) begin
      $display("C.3 FAIL: %h (%0d bytes)", block, nb); errors = errors + 1;
    end else $display("C.3 ok: %h (generate: %0d cycles)", block, cycles);
    set_state(256'h603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4, 128'h0);
    watch_keys = 1; run(2'd1); watch_keys = 0;
    if (nk != 52) begin $display("A.3 FAIL: %0d words", nk); errors = errors + 1; end
    else $display("A.3 ok: w[8..59]");
    for (x = 0; x < NCAVP; x = x + 1) begin
      set_state(CK[x], CP[x] - 128'd1); run(2'd1);
      if (block !== CC[x] || nb != 16) begin
        $display("CAVP %0d FAIL: got %h expected %h", x, block, CC[x]); errors = errors + 1;
      end
    end
    $display("CAVP: %0d vectors checked", NCAVP);
    for (x = 0; x < NX; x = x + 1) begin
      set_state(XK[x], XV[x]); run(2'd1);
      if (block !== XC[x] || nb != 16) begin
        $display("X%0d FAIL: V=%h got %h expected %h", x, XV[x], block, XC[x]); errors = errors + 1;
      end else $display("X%0d ok: V=%h -> %h", x, XV[x], block);
    end
    seed = 8'h00; run(2'd3); $display("instantiate: %0d cycles", cycles);
    run(2'd1); if (block !== GEN1) begin $display("GEN1 FAIL %h", block); errors = errors + 1; end
    else $display("GEN1 ok %h", block);
    run(2'd1); if (block !== GEN2) begin $display("GEN2 FAIL %h", block); errors = errors + 1; end
    else $display("GEN2 ok %h", block);
    seed = 8'h80; run(2'd2); $display("reseed: %0d cycles", cycles);
    run(2'd1); if (block !== GEN3) begin $display("GEN3 FAIL %h", block); errors = errors + 1; end
    else $display("GEN3 ok %h (generate: %0d cycles)", block, cycles);
    $display("PRD held in %0d evaluations", n_eval);
    if (errors == 0) $display("ALL TESTS PASSED");
    else $display("%0d ERRORS", errors);
    $finish;
  end
endmodule
