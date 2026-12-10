// Copyright (c) 2026 Matthew Doty.
// Licensed under the Apache License, Version 2.0, see LICENSE.
// SPDX-License-Identifier: Apache-2.0
//
// CTR_DRBG with AES-256 (NIST SP 800-90A Rev. 1, Sec. 10.2.1, no derivation function, no
// additional input) on an 8-bit serial AES-256 encryption datapath, written for a dual-rail
// (WDDL) netlist on an iCE40 HX8K. The AES S-box (Canright) and MixColumns of one column are
// OpenTitan's `aes_sbox_canright` and `aes_mix_single_column` (lowRISC contributors, Apache-2.0),
// vendored unmodified under tools/hw/opentitan-aes/upstream/; this file instantiates them.
//
// The architecture is a byte-serial datapath in the style of Moradi, Poschmann, Ling, Paar and
// Wang, "Pushing the Limits: A Very Compact and a Threshold Implementation of AES", EUROCRYPT
// 2011, LNCS 6632, pp. 69-88, doi:10.1007/978-3-642-20465-4_6 (bibliographic data checked on
// Crossref; the schedule below is ours, not checked against the paper): one S-box shared by the
// data path and the key schedule, and every wide register a ring that shifts every cycle, with
// data entering only at fixed byte insertion points, so that no register needs a hold or a
// parallel-load multiplexer (in dual rail every multiplexer costs two-input gates per bit).
//
// Registers (all rings, one byte shifted per cycle, head = index 0):
//   s  : AES state, 16 bytes, column-major (byte r + 4c).
//   kr : AES-256 key window, 32 bytes, eight key words w[i-8..i-1] in two halves.
//   mk : the CTR_DRBG Key, 32 bytes.
//   v  : the CTR_DRBG V, 16 bytes (big-endian counter).
//   t  : the new Key while an update is in progress, 32 bytes.
// Timing: frames of 32 cycles. An AES call is 16 frames: a load frame (V := V + 1, s := V,
// kr := mk), 14 round frames, and an output frame. A round frame is SubBytes with the previous
// round key added at the S-box input (cycles 0-15), ShiftRows (cycle 16), MixColumns on one
// column at cycles 19, 23, 27, 31, and the key schedule producing the next four key words
// (cycles 16-31, the S-box in cycles 16-19).
// Commands: generate (one 16-byte block, then the update), reseed (update with 48 seed bytes,
// read on seed_i while seed_req_o is high), instantiate (Key := 0, V := 0, then reseed).

module ctr_drbg8 (
  input  wire       clk_i,
  input  wire       rst_i,       // synchronous reset to idle
  input  wire       start_i,     // start cmd_i when idle
  input  wire [1:0] cmd_i,       // 1 generate, 2 reseed, 3 instantiate
  input  wire [7:0] seed_i,      // provided data, one byte per cycle while seed_req_o
  output wire       busy_o,
  output wire       seed_req_o,
  output wire       out_valid_o,
  output wire [7:0] out_o
);

  // ---------------------------------------------------------------- control
  localparam [1:0] CMD_GEN = 2'd1, CMD_RESEED = 2'd2, CMD_INST = 2'd3;
  localparam [1:0] ST_IDLE = 2'd0, ST_CLEAR = 2'd1, ST_CALL = 2'd2, ST_COMMIT = 2'd3;

  reg [1:0] state;
  reg [1:0] cmd;
  reg [4:0] cyc;      // cycle within the frame
  reg [3:0] frame;    // frame within the AES call: 0 load, 1-14 rounds, 15 output
  reg [1:0] call;     // 0 output block (generate), 1 Key bytes 0-15, 2 Key bytes 16-31, 3 V

  wire frame_end = (cyc == 5'd31);
  wire in_call   = (state == ST_CALL);
  wire load      = in_call && (frame == 4'd0);
  wire rnd       = in_call && (frame != 4'd0) && (frame != 4'd15);
  wire outf      = in_call && (frame == 4'd15);
  wire odd       = frame[0];
  wire phase_a   = !cyc[4];
  wire [3:0] u   = cyc[3:0];   // byte index within a half frame

  always @(posedge clk_i) begin
    if (rst_i) begin
      state <= ST_IDLE; cmd <= 2'd0; cyc <= 5'd0; frame <= 4'd0; call <= 2'd0;
    end else begin
      cyc <= cyc + 5'd1;
      case (state)
        ST_IDLE: if (start_i && cmd_i != 2'd0 && cyc == 5'd31) begin
          cmd <= cmd_i;
          state <= (cmd_i == CMD_INST) ? ST_CLEAR : ST_CALL;
          call <= (cmd_i == CMD_GEN) ? 2'd0 : 2'd1;
          frame <= 4'd0;
        end
        ST_CLEAR: if (frame_end) state <= ST_CALL;
        ST_CALL: if (frame_end) begin
          frame <= frame + 4'd1;
          if (frame == 4'd15) begin
            if (call == 2'd3) state <= ST_COMMIT;
            call <= call + 2'd1;
          end
        end
        ST_COMMIT: if (frame_end) state <= ST_IDLE;
      endcase
    end
  end

  // ---------------------------------------------------------------- rings
  reg [7:0] s  [0:15];
  reg [7:0] kr [0:31];
  reg [7:0] mk [0:31];
  reg [7:0] v  [0:15];
  reg [7:0] t  [0:31];

  // the round key byte added at the S-box input (phase A) and at the output (output frame)
  wire [7:0] rk = (rnd && !odd) ? kr[16] : kr[0];

  // key schedule: update cycles 16-31 of rounds 1-13; word 0 of the group uses the S-box
  wire kupd   = rnd && !phase_a && (frame != 4'd14);
  wire kword0 = kupd && (u[3:2] == 2'd0);
  wire [7:0] ktap = odd ? (kword0 ? ((u[1:0] == 2'd3) ? kr[9] : kr[13]) : kr[12])
                        : kr[28];
  wire [7:0] rcon = 8'd1 << frame[3:1];   // frame 2j+1 -> 2^j
  wire [7:0] sbox_in  = kword0 ? ktap : (s[0] ^ rk);
  wire [7:0] sbox_out;
  wire [7:0] kt = kword0 ? (sbox_out ^ ((odd && u[1:0] == 2'd0) ? rcon : 8'd0)) : ktap;

  aes_sbox_canright u_sbox (
    .op_i   (2'b01),      // CIPH_FWD
    .data_i (sbox_in),
    .data_o (sbox_out)
  );

  // MixColumns on the column at s[1..4]
  wire [31:0] mc_in = {s[4], s[3], s[2], s[1]};
  wire [31:0] mc_out;
  aes_mix_single_column u_mc (
    .op_i   (2'b01),      // CIPH_FWD
    .data_i (mc_in),
    .data_o (mc_out)
  );

  // ShiftRows source index: byte r + 4c takes byte r + 4((c + r) mod 4)
  function automatic [3:0] sr_src(input [3:0] q);
    sr_src = {q[3:2] + q[1:0], q[1:0]};
  endfunction

  wire sr_cyc = rnd && (cyc == 5'd16);
  wire mc_cyc = rnd && (frame != 4'd14) && (cyc[1:0] == 2'd3) && cyc[4];

  // the AES output byte (output frame, cycles 0-15), with the seed added in reseed calls
  wire [7:0] aes_out = s[0] ^ rk;
  wire seed_use = outf && phase_a && (cmd != CMD_GEN) && (call != 2'd0);
  wire [7:0] upd_byte = aes_out ^ (seed_use ? seed_i : 8'd0);

  // V + 1, byte-serially from the most significant byte: byte j gains a carry exactly when all
  // later bytes are 0xff; the flags are computed in the first half of the load frame
  reg [15:0] fl;
  wire [7:0] v_inc = v[0] + {7'd0, fl[0]};

  integer i;
  always @(posedge clk_i) begin
    // state ring
    for (i = 0; i < 15; i = i + 1) s[i] <= s[i + 1];
    s[15] <= s[0];
    if (load && !phase_a) s[15] <= v_inc;
    if (rnd && phase_a) s[15] <= sbox_out;
    if (sr_cyc) for (i = 0; i < 15; i = i + 1) s[i] <= s[sr_src(i + 1)];
    if (mc_cyc) begin
      s[0] <= mc_out[7:0]; s[1] <= mc_out[15:8]; s[2] <= mc_out[23:16]; s[3] <= mc_out[31:24];
    end
    // key window
    for (i = 0; i < 31; i = i + 1) kr[i] <= kr[i + 1];
    kr[31] <= load ? mk[0] : (kr[0] ^ ((kupd && !odd) ? kt : 8'd0));
    kr[15] <= kr[16] ^ ((kupd && odd) ? kt : 8'd0);
    // CTR_DRBG Key: cleared on instantiate, replaced by t at commit
    for (i = 0; i < 31; i = i + 1) mk[i] <= mk[i + 1];
    mk[31] <= (state == ST_CLEAR) ? 8'd0 : ((state == ST_COMMIT) ? t[0] : mk[0]);
    // CTR_DRBG V: cleared on instantiate, incremented in load frames, replaced in call 3
    for (i = 0; i < 15; i = i + 1) v[i] <= v[i + 1];
    v[15] <= (state == ST_CLEAR) ? 8'd0
           : (load && !phase_a) ? v_inc
           : (outf && phase_a && call == 2'd3) ? upd_byte : v[0];
    // new Key: call 1 writes the first half at t[31], call 2 the second at t[15]
    for (i = 0; i < 31; i = i + 1) t[i] <= t[i + 1];
    t[31] <= (outf && phase_a && call == 2'd1) ? upd_byte : t[0];
    t[15] <= (outf && phase_a && call == 2'd2) ? upd_byte : t[16];
    // carry flags
    if (load && phase_a) begin
      for (i = 0; i < 16; i = i + 1)
        fl[i] <= (u == i[3:0]) ? 1'b1 : ((u > i[3:0]) ? (fl[i] & (v[0] == 8'hff)) : fl[i]);
    end else begin
      fl <= {1'b0, fl[15:1]};
    end
  end

  assign busy_o      = (state != ST_IDLE);
  assign seed_req_o  = seed_use;
  assign out_valid_o = outf && phase_a && (call == 2'd0) && (cmd == CMD_GEN);
  assign out_o       = aes_out;

endmodule
