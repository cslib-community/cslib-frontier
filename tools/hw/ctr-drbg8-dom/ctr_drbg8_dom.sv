// Copyright (c) 2026 Matthew Doty.
// Licensed under the Apache License, Version 2.0, see LICENSE.
// SPDX-License-Identifier: Apache-2.0
//
// A first-order masked version of tools/hw/ctr-drbg8/ctr_drbg8.sv: CTR_DRBG with AES-256
// (NIST SP 800-90A Rev. 1, Sec. 10.2.1, no derivation function, no additional input) on the same
// 8-bit serial datapath and schedule, with every secret value held as two Boolean shares
// (domain-oriented masking, DOM) and only the output block unmasked. OpenTitan's masked S-box
// `aes_sbox_dom`, its MixColumns column `aes_mix_single_column` and its DOM AND gadget
// `prim_dom_and_2share` (lowRISC contributors, Apache-2.0) are instantiated unmodified from
// tools/hw/opentitan-aes/upstream/.
//
// Differences from the unmasked core (the frame schedule is the same):
//  * S-box: one `aes_sbox_dom` (five cycles per evaluation, input held) serves the data path and
//    the key schedule. The whole core stalls (`adv` low, clock enables) while it evaluates; a
//    masked netlist needs no dual rail, so the enables cost no logic.
//  * Shares: every ring (s, kr, mk, v, t) and MixColumns exist once per share, in
//    `ctr_drbg8_dom_share`, instantiated twice; synthesis keeps the two instances apart. The round
//    constant enters share A only; the constant 0x63 of the S-box is inside `aes_sbox_dom`.
//  * Key refresh: in every load frame the key window receives each Key byte re-shared with a fresh
//    byte r (both shares XOR r); in every output frame each Key byte itself is re-shared with
//    another fresh byte, so the key window and Key never hold the same sharing. Committing a new
//    Key clears the register t it comes from.
//  * V + 1: the carry flags of the unmasked core are nonlinear in V. Here a bit-serial ripple
//    carry runs at the start of the load frame: one `prim_dom_and_2share` (pipelined), two cycles
//    per bit, 256 cycles; each sum bit is also re-shared with a fresh bit.
//  * Provided data (seed) enters as two shares; the output block leaves through registers that
//    gate each share with out_valid, then one XOR (`ctr_drbg8_dom_unmask`), so update blocks (new
//    Key and V) never reach the recombination.
//  * Randomness: `ctr_drbg8_dom_core` takes 8 fresh bits per cycle on rnd_i (ideal randomness).
//    In the load frame they go to the key window refresh (the byte) and the increment (rnd_i[0]
//    for the DOM AND, rnd_i[1] for the V refresh, rnd_i[7:2] into a 128-bit buffer that
//    re-shares V as it is copied into the state), in the output frame to the Key refresh (the
//    byte); in every other cycle all 8 go into a 28-bit fill register. The S-box's 28-bit PRD
//    input is a register `prd_q`, loaded from the fill only while the S-box is idle or in the
//    last cycle of an evaluation, so it is held for the whole evaluation (as OpenTitan's
//    `prd_sub_bytes_q`, loaded with `state_we`). Between two loads used by evaluations the fill
//    takes at least 5 x 8 = 40 new bits (across the output and load frames, the 16 cycles of
//    frame 14 after its last evaluation), so every evaluation's 28 bits are fresh, and no bit of
//    rnd_i reaches two consumers. `ctr_drbg8_dom` drives rnd_i from the stream cipher Kreyvium
//    (`ctr_drbg8_dom_kreyvium`, 8 key-stream bits per cycle), rekeyed from a 2-share key and IV
//    at every instantiate and reseed; its security as a mask generator is an assumption.
// Throughput: an AES call is 1,872 cycles (load 32, increment 256, 14 round frames 448, S-box
// stalls 1,104, output 32); a generate request is 7,520 cycles, a reseed 5,648, each instantiate
// and reseed preceded by the rekeying (32 key/IV byte handshakes, 1 + 144 cycles).

// One share of every register and of the linear layers. IS_A selects share A, which alone
// receives the round constant. The rings are those of ctr_drbg8.sv; they advance when adv_i is
// high, and V also rotates right by one bit per inc_rot_i during the increment.
module ctr_drbg8_dom_share #(
  parameter bit IS_A = 1'b0
) (
  input  logic       clk_i,
  input  logic       adv_i,
  input  logic       inc_rot_i,   // rotate V right by one bit, MSB := LSB ^ carry ^ refresh
  input  logic       c_i,         // this share of the carry
  input  logic       rv_i,        // V refresh bit
  input  logic [7:0] rk_r_i,      // refresh byte: key window (load frame), Key (output frame)
  input  logic [7:0] rs_i,        // refresh byte of V as it is copied into the state
  input  logic       load_i, rnd_i, outf_i, odd_i, phase_a_i, kupd_i, kword0_i,
  input  logic [3:0] u_i,
  input  logic [3:0] frame_i,
  input  logic       sr_cyc_i, mc_cyc_i, clear_i, commit_i, seed_use_i,
  input  logic [1:0] call_i,
  input  logic       out_en_i,
  input  logic [7:0] sbox_out_i,
  input  logic [7:0] seed_i,
  output logic [7:0] sbox_in_o,
  output logic [7:0] out_q_o,
  output logic       v_lsb_o
);
  logic [7:0] s  [0:15];
  logic [7:0] kr [0:31];
  logic [7:0] mk [0:31];
  logic [7:0] v  [0:15];
  logic [7:0] t  [0:31];

  wire [7:0] rk = (rnd_i && !odd_i) ? kr[16] : kr[0];
  wire [7:0] ktap = odd_i ? (kword0_i ? ((u_i[1:0] == 2'd3) ? kr[9] : kr[13]) : kr[12]) : kr[28];
  wire [7:0] rcon = 8'd1 << frame_i[3:1];
  wire [7:0] kt = kword0_i
      ? (sbox_out_i ^ ((IS_A && odd_i && u_i[1:0] == 2'd0) ? rcon : 8'd0)) : ktap;
  assign sbox_in_o = kword0_i ? ktap : (s[0] ^ rk);

  wire [31:0] mc_in = {s[4], s[3], s[2], s[1]};
  wire [31:0] mc_out;
  aes_mix_single_column u_mc (.op_i(aes_pkg::CIPH_FWD), .data_i(mc_in), .data_o(mc_out));

  function automatic [3:0] sr_src(input [3:0] q);
    sr_src = {q[3:2] + q[1:0], q[1:0]};
  endfunction

  wire [7:0] aes_out = s[0] ^ rk;
  wire [7:0] upd_byte = aes_out ^ (seed_use_i ? seed_i : 8'd0);
  assign v_lsb_o = v[15][0];
  wire y = v[15][0] ^ c_i ^ rv_i;

  always_ff @(posedge clk_i) out_q_o <= out_en_i ? aes_out : 8'd0;

  integer i;
  always_ff @(posedge clk_i) begin
    if (inc_rot_i) begin
      v[0] <= {y, v[0][7:1]};
      for (i = 1; i < 16; i = i + 1) v[i] <= {v[i - 1][0], v[i][7:1]};
    end else if (adv_i) begin
      for (i = 0; i < 15; i = i + 1) v[i] <= v[i + 1];
      v[15] <= clear_i ? 8'd0
             : (outf_i && phase_a_i && call_i == 2'd3) ? upd_byte : v[0];
    end
    if (adv_i) begin
      for (i = 0; i < 15; i = i + 1) s[i] <= s[i + 1];
      s[15] <= s[0];
      if (load_i && !phase_a_i) s[15] <= v[0] ^ rs_i;
      if (rnd_i && phase_a_i) s[15] <= sbox_out_i;
      if (sr_cyc_i) for (i = 0; i < 15; i = i + 1) s[i] <= s[sr_src(i + 1)];
      if (mc_cyc_i) begin
        s[0] <= mc_out[7:0]; s[1] <= mc_out[15:8]; s[2] <= mc_out[23:16]; s[3] <= mc_out[31:24];
      end
      for (i = 0; i < 31; i = i + 1) kr[i] <= kr[i + 1];
      kr[31] <= load_i ? (mk[0] ^ rk_r_i) : (kr[0] ^ ((kupd_i && !odd_i) ? kt : 8'd0));
      kr[15] <= kr[16] ^ ((kupd_i && odd_i) ? kt : 8'd0);
      for (i = 0; i < 31; i = i + 1) mk[i] <= mk[i + 1];
      mk[31] <= clear_i ? 8'd0 : (commit_i ? t[0] : (mk[0] ^ (outf_i ? rk_r_i : 8'd0)));
      for (i = 0; i < 31; i = i + 1) t[i] <= t[i + 1];
      // committing moves each byte of t into Key and clears it, so t never holds a Key share
      t[31] <= commit_i ? 8'd0 : (outf_i && phase_a_i && call_i == 2'd1) ? upd_byte : t[0];
      t[15] <= (outf_i && phase_a_i && call_i == 2'd2) ? upd_byte : t[16];
    end
  end
endmodule

// The masked core with ideal randomness: rnd_i must be 8 fresh uniform bits every cycle.
module ctr_drbg8_dom_core (
  input  logic       clk_i,
  input  logic       rst_i,
  input  logic       start_i,
  input  logic [1:0] cmd_i,
  input  logic [7:0] seed_a_i,   // provided data, share A
  input  logic [7:0] seed_b_i,   // provided data, share B
  input  logic [7:0] rnd_i,      // fresh randomness, every cycle
  output logic       busy_o,
  output logic       seed_req_o,
  output logic       out_valid_o,
  output logic [7:0] out_o
);
  localparam logic [1:0] CMD_GEN = 2'd1, CMD_INST = 2'd3;
  localparam logic [1:0] ST_IDLE = 2'd0, ST_CLEAR = 2'd1, ST_CALL = 2'd2, ST_COMMIT = 2'd3;

  logic [1:0] state, cmd, call;
  logic [4:0] cyc;
  logic [3:0] frame;

  wire frame_end = (cyc == 5'd31);
  wire in_call   = (state == ST_CALL);
  wire load      = in_call && (frame == 4'd0);
  wire rnd       = in_call && (frame != 4'd0) && (frame != 4'd15);
  wire outf      = in_call && (frame == 4'd15);
  wire odd       = frame[0];
  wire phase_a   = !cyc[4];
  wire [3:0] u   = cyc[3:0];
  wire kupd      = rnd && !phase_a && (frame != 4'd14);
  wire kword0    = kupd && (u[3:2] == 2'd0);
  wire sr_cyc    = rnd && (cyc == 5'd16);
  wire mc_cyc    = rnd && (frame != 4'd14) && (cyc[1:0] == 2'd3) && cyc[4];
  wire seed_use  = outf && phase_a && (cmd != CMD_GEN) && (call != 2'd0);

  // the masked S-box and the stall
  wire sbox_use = rnd && (phase_a || kword0);
  logic sbox_req;
  logic inc_done, inc_ph;
  logic [6:0] inc_bit;
  wire inc_act = load && (cyc == 5'd0) && !inc_done;
  wire adv = !inc_act && (!sbox_use || sbox_req);
  wire inc_rot = inc_act && inc_ph;

  // the S-box's PRD: 28 bits held during each evaluation, refilled from rnd_i outside the load
  // frame (key window refresh, increment) and the output frame (Key refresh)
  logic [27:0] prd_fill, prd_q;
  always_ff @(posedge clk_i) begin
    if (rst_i) begin
      prd_fill <= 28'd0; prd_q <= 28'd0;
    end else begin
      if (!load && !outf) prd_fill <= {prd_fill[19:0], rnd_i};
      if (!sbox_use || sbox_req) prd_q <= prd_fill;
    end
  end

  // the refresh of V as it is copied into the state (load frame, second half): 128 bits taken from
  // rnd_i[7:2] during the increment, which uses only rnd_i[1:0], one byte per copied byte
  logic [127:0] vbuf;
  always_ff @(posedge clk_i) begin
    if (rst_i) vbuf <= 128'd0;
    else if (inc_act) vbuf <= {vbuf[121:0], rnd_i[7:2]};
    else if (adv && load && !phase_a) vbuf <= {vbuf[119:0], 8'd0};
  end

  logic [7:0] sbox_in_a, sbox_in_b, sbox_out_a, sbox_out_b;
  aes_sbox_dom u_sbox (
    .clk_i     (clk_i),
    .rst_ni    (!rst_i),
    .en_i      (sbox_use),
    .out_req_o (sbox_req),
    .out_ack_i (1'b1),
    .op_i      (aes_pkg::CIPH_FWD),
    .data_i    (sbox_in_a),
    .mask_i    (sbox_in_b),
    .prd_i     (prd_q),
    .data_o    (sbox_out_a),
    .mask_o    (sbox_out_b),
    .prd_o     ()
  );

  // masked V + 1: carry shares, one DOM AND
  logic c_a, c_b, q_a, q_b, x_a, x_b;
  prim_dom_and_2share #(.DW(1), .Pipeline(1'b1)) u_inc_and (
    .clk_i     (clk_i),
    .rst_ni    (!rst_i),
    .a0_i      (x_a),
    .a1_i      (x_b),
    .b0_i      (c_a),
    .b1_i      (c_b),
    .z_valid_i (inc_act && !inc_ph),
    .z_i       (rnd_i[0]),
    .q0_o      (q_a),
    .q1_o      (q_b),
    .prd_o     ()
  );

  always_ff @(posedge clk_i) begin
    if (rst_i) begin
      state <= ST_IDLE; cmd <= 2'd0; cyc <= 5'd0; frame <= 4'd0; call <= 2'd0;
      inc_done <= 1'b0; inc_ph <= 1'b0; inc_bit <= 7'd0; c_a <= 1'b1; c_b <= 1'b0;
    end else if (inc_act) begin
      inc_ph <= !inc_ph;
      if (inc_ph) begin
        c_a <= q_a; c_b <= q_b;
        inc_bit <= inc_bit + 7'd1;
        if (inc_bit == 7'd127) inc_done <= 1'b1;
      end
    end else if (adv) begin
      cyc <= cyc + 5'd1;
      if (frame_end) begin inc_done <= 1'b0; c_a <= 1'b1; c_b <= 1'b0; end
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
        default: ;
      endcase
    end
  end

  wire out_en = adv && outf && phase_a && (call == 2'd0) && (cmd == CMD_GEN);
  logic [7:0] out_a, out_b;
  logic out_valid_q;
  always_ff @(posedge clk_i) out_valid_q <= rst_i ? 1'b0 : out_en;

  ctr_drbg8_dom_share #(.IS_A(1'b1)) u_sa (
    .clk_i, .adv_i(adv), .inc_rot_i(inc_rot), .c_i(c_a), .rv_i(rnd_i[1]), .rk_r_i(rnd_i),
    .rs_i(vbuf[127:120]),
    .load_i(load), .rnd_i(rnd), .outf_i(outf), .odd_i(odd), .phase_a_i(phase_a), .kupd_i(kupd),
    .kword0_i(kword0), .u_i(u), .frame_i(frame), .sr_cyc_i(sr_cyc), .mc_cyc_i(mc_cyc),
    .clear_i(state == ST_CLEAR), .commit_i(state == ST_COMMIT), .seed_use_i(seed_use),
    .call_i(call), .out_en_i(out_en), .sbox_out_i(sbox_out_a), .seed_i(seed_a_i),
    .sbox_in_o(sbox_in_a), .out_q_o(out_a), .v_lsb_o(x_a));
  ctr_drbg8_dom_share #(.IS_A(1'b0)) u_sb (
    .clk_i, .adv_i(adv), .inc_rot_i(inc_rot), .c_i(c_b), .rv_i(rnd_i[1]), .rk_r_i(rnd_i),
    .rs_i(vbuf[127:120]),
    .load_i(load), .rnd_i(rnd), .outf_i(outf), .odd_i(odd), .phase_a_i(phase_a), .kupd_i(kupd),
    .kword0_i(kword0), .u_i(u), .frame_i(frame), .sr_cyc_i(sr_cyc), .mc_cyc_i(mc_cyc),
    .clear_i(state == ST_CLEAR), .commit_i(state == ST_COMMIT), .seed_use_i(seed_use),
    .call_i(call), .out_en_i(out_en), .sbox_out_i(sbox_out_b), .seed_i(seed_b_i),
    .sbox_in_o(sbox_in_b), .out_q_o(out_b), .v_lsb_o(x_b));

  ctr_drbg8_dom_unmask u_unmask (.a_i(out_a), .b_i(out_b), .y_o(out_o));

  assign busy_o      = (state != ST_IDLE);
  assign seed_req_o  = seed_use;
  assign out_valid_o = out_valid_q;
endmodule

// The one intended recombination of the two shares: the output block (unmasked by design).
module ctr_drbg8_dom_unmask (
  input  logic [7:0] a_i,
  input  logic [7:0] b_i,
  output logic [7:0] y_o
);
  assign y_o = a_i ^ b_i;
endmodule

// Kreyvium (A. Canteaut, S. Carpov, C. Fontaine, T. Lepoint, M. Naya-Plasencia, P. Paillier and
// R. Sirdey, FSE 2016, LNCS 9783, pp. 313-333; IACR ePrint 2015/113, Sec. 3.2), 8 rounds per
// cycle. Key and IV arrive one byte per load_i as two shares (byte = in_a_i ^ in_b_i), key bytes
// 0-15 then IV bytes 16-31, byte k bit b being bit 8k+b. init_i loads the 288-bit state from them;
// en_i runs 8 rounds, z_o[r] being the key-stream bit of round r. The key and IV registers K* and
// IV* advance as in the authors' reference implementation (github.com/renaud1239/Kreyvium): the
// key bit of round i is K_{(i-1) mod 128}, the IV bit IV_{(i-1) mod 128}.
module ctr_drbg8_dom_kreyvium (
  input  logic       clk_i,
  input  logic       load_i,
  input  logic [7:0] in_a_i,
  input  logic [7:0] in_b_i,
  input  logic       init_i,
  input  logic       en_i,
  output logic [7:0] z_o
);
  logic [255:0] ki;          // {IV*, K*}: ki[j] = K*_j, ki[128 + j] = IV*_j
  logic [287:0] s;           // s[i - 1] = s_i of the specification
  logic [287:0] sn;
  always_comb begin
    sn = s;
    for (int r = 0; r < 8; r++) begin
      logic t1, t2, t3;
      t1 = sn[65] ^ sn[92];
      t2 = sn[161] ^ sn[176];
      t3 = sn[242] ^ sn[287] ^ ki[r];
      z_o[r] = t1 ^ t2 ^ t3;
      t1 = t1 ^ (sn[90] & sn[91]) ^ sn[170] ^ ki[128 + r];
      t2 = t2 ^ (sn[174] & sn[175]) ^ sn[263];
      t3 = t3 ^ (sn[285] & sn[286]) ^ sn[68];
      sn = {sn[286:177], t2, sn[175:93], t1, sn[91:0], t3};
    end
  end
  always_ff @(posedge clk_i) begin
    if (load_i) begin
      ki <= {in_a_i ^ in_b_i, ki[255:8]};
    end else if (init_i) begin
      s <= {1'b0, {66{1'b1}}, ki[255:212], ki[211:128], ki[92:0]};
    end else if (en_i) begin
      s <= sn;
      ki <= {ki[135:128], ki[255:136], ki[7:0], ki[127:8]};
    end
  end
endmodule

// The masked core with its mask generator, Kreyvium (8 key-stream bits per cycle). Every
// instantiate and reseed command first rekeys Kreyvium: 32 bytes (128-bit key, then 128-bit IV,
// each byte as two shares on ent_a_i / ent_b_i, one per ent_req_o / ent_ack_i handshake), then
// 144 cycles of 8 rounds (the 4 * 288 initialisation rounds) without using the key stream; only
// then does the core start the command. Generate commands are accepted once Kreyvium is keyed
// (after the first instantiate). Kreyvium runs every cycle while keyed.
module ctr_drbg8_dom (
  input  logic       clk_i,
  input  logic       rst_i,
  input  logic       start_i,     // start cmd_i when idle (held until busy_o)
  input  logic [1:0] cmd_i,       // 1 generate, 2 reseed, 3 instantiate
  input  logic [7:0] seed_a_i,    // provided data, share A
  input  logic [7:0] seed_b_i,    // provided data, share B
  input  logic [7:0] ent_a_i,     // Kreyvium key/IV byte, share A
  input  logic [7:0] ent_b_i,     // Kreyvium key/IV byte, share B
  input  logic       ent_ack_i,
  output logic       ent_req_o,
  output logic       busy_o,
  output logic       seed_req_o,
  output logic       out_valid_o,
  output logic [7:0] out_o
);
  localparam logic [2:0] P_OFF = 3'd0, P_LOAD = 3'd1, P_INIT = 3'd2, P_WARM = 3'd3, P_ON = 3'd4;
  logic [2:0] pst;
  logic [7:0] cnt, rnd;
  logic [1:0] pcmd;
  logic pend, core_busy;

  wire accept = start_i && !busy_o && (cmd_i == 2'd2 || cmd_i == 2'd3 ||
                                      (cmd_i == 2'd1 && pst == P_ON));
  wire take = (pst == P_LOAD) && ent_ack_i;
  assign ent_req_o = (pst == P_LOAD);

  ctr_drbg8_dom_kreyvium u_prng (
    .clk_i, .load_i(take), .in_a_i(ent_a_i), .in_b_i(ent_b_i), .init_i(pst == P_INIT),
    .en_i(pst == P_WARM || pst == P_ON), .z_o(rnd));

  always_ff @(posedge clk_i) begin
    if (rst_i) begin
      pst <= P_OFF; cnt <= '0; pend <= 1'b0; pcmd <= 2'd0;
    end else begin
      if (accept) begin
        pend <= 1'b1; pcmd <= cmd_i;
        if (cmd_i != 2'd1) begin pst <= P_LOAD; cnt <= '0; end
      end else if (pend && core_busy) begin
        pend <= 1'b0;
      end
      case (pst)
        P_LOAD: if (take) begin
          cnt <= cnt + 8'd1;
          if (cnt == 8'd31) pst <= P_INIT;
        end
        P_INIT: begin pst <= P_WARM; cnt <= '0; end
        P_WARM: begin
          cnt <= cnt + 8'd1;
          if (cnt == 8'd143) pst <= P_ON;
        end
        default: ;
      endcase
    end
  end

  ctr_drbg8_dom_core u_core (
    .clk_i, .rst_i,
    .start_i     (pend && pst == P_ON),
    .cmd_i       (pcmd),
    .seed_a_i, .seed_b_i,
    .rnd_i       (rnd),
    .busy_o      (core_busy),
    .seed_req_o, .out_valid_o, .out_o
  );
  assign busy_o = core_busy || pend || (pst != P_OFF && pst != P_ON);
endmodule
