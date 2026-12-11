// SPDX-License-Identifier: Apache-2.0
// A register-only RV64I slice. One instruction uses fetch/decode/execute/writeback.
module decoded_core #(
    parameter logic [159:0] IMAGE = 160'h00008067006645330053733300c5c33340a002b3,
    parameter logic [19:0] MAPPED = 20'hfffff,
    parameter logic [63:0] ENTRY = 64'h10000,
    // Deliberate timing defect used only by negative controls.
    parameter bit EXTRA_WAIT_ON_ONE = 0
)(
    input logic clk,
    input logic reset,
    input logic select_left,
    input logic [63:0] left,
    input logic [63:0] right,
    input logic [63:0] return_address,
    output logic retirement,
    output logic [63:0] retire_pc,
    output logic [31:0] retire_instruction,
    output logic [63:0] retire_next_pc,
    output logic fault,
    output logic [63:0] result,
    output logic [63:0] link_register
);
    localparam logic [63:0] ROM_BASE = 64'h10000;
    typedef enum logic [2:0] {FETCH, DECODE, EXECUTE, WRITEBACK, WAIT, FAULT} phase_t;
    typedef enum logic [2:0] {SUB, XOR_OP, AND_OP, ADDI, JALR} operation_t;
    phase_t phase;
    operation_t operation;
    logic [63:0] pc;
    logic [63:0] registers [0:31];
    logic [31:0] instruction;
    logic [4:0] destination;
    logic [63:0] operand_left, operand_right;
    logic [63:0] write_value, next_pc;
    logic [63:0] jump_target;
    logic [8:0] byte0, byte1, byte2, byte3;
    integer r;

    // The high bit is mapping validity, distinct from a mapped zero byte.
    function automatic logic [8:0] read_byte(input logic [63:0] address);
        logic [63:0] offset;
        begin
            offset = address - ROM_BASE;
            if (address >= ROM_BASE && offset < 20)
                read_byte = {MAPPED[offset[4:0]], IMAGE[8 * offset[4:0] +: 8]};
            else
                read_byte = 9'b0;
        end
    endfunction

    function automatic logic [63:0] read_register(input logic [4:0] index);
        read_register = index == 0 ? 64'b0 : registers[index];
    endfunction

    always_comb begin
        byte0 = read_byte(pc);
        byte1 = read_byte(pc + 1);
        byte2 = read_byte(pc + 2);
        byte3 = read_byte(pc + 3);
        jump_target = (operand_left + operand_right) & ~64'b1;
        result = registers[10];
        link_register = registers[1];
    end

    always_ff @(posedge clk) begin
        retirement <= 0;
        // Silent clocks carry no retired instruction or address in the observer.
        retire_pc <= 0;
        retire_instruction <= 0;
        retire_next_pc <= 0;
        if (reset) begin
            phase <= EXTRA_WAIT_ON_ONE && select_left ? WAIT : FETCH;
            pc <= ENTRY;
            fault <= 0;
            instruction <= 0;
            operation <= ADDI;
            destination <= 0;
            operand_left <= 0;
            operand_right <= 0;
            write_value <= 0;
            next_pc <= 0;
            for (r = 0; r < 32; r = r + 1)
                registers[r] <= 0;
            registers[1] <= return_address;
            registers[10] <= {63'b0, select_left};
            registers[11] <= left;
            registers[12] <= right;
        end else begin
            case (phase)
                WAIT: phase <= FETCH;
                FETCH: begin
                    if (pc[1:0] == 0 && byte0[8] && byte1[8] && byte2[8] && byte3[8]) begin
                        instruction <= {byte3[7:0], byte2[7:0], byte1[7:0], byte0[7:0]};
                        phase <= DECODE;
                    end else begin
                        fault <= 1;
                        phase <= FAULT;
                    end
                end
                DECODE: begin
                    destination <= instruction[11:7];
                    operand_left <= read_register(instruction[19:15]);
                    operand_right <= read_register(instruction[24:20]);
                    phase <= EXECUTE;
                    if (instruction[6:0] == 7'h33 && instruction[31:25] == 7'h20 &&
                            instruction[14:12] == 0)
                        operation <= SUB;
                    else if (instruction[6:0] == 7'h33 && instruction[31:25] == 0 &&
                            instruction[14:12] == 4)
                        operation <= XOR_OP;
                    else if (instruction[6:0] == 7'h33 && instruction[31:25] == 0 &&
                            instruction[14:12] == 7)
                        operation <= AND_OP;
                    else if (instruction[6:0] == 7'h13 && instruction[14:12] == 0) begin
                        operation <= ADDI;
                        operand_right <= {{52{instruction[31]}}, instruction[31:20]};
                    end else if (instruction[6:0] == 7'h67 && instruction[14:12] == 0) begin
                        operation <= JALR;
                        operand_right <= {{52{instruction[31]}}, instruction[31:20]};
                    end else begin
                        fault <= 1;
                        phase <= FAULT;
                    end
                end
                EXECUTE: begin
                    next_pc <= pc + 4;
                    phase <= WRITEBACK;
                    case (operation)
                        SUB: write_value <= operand_left - operand_right;
                        XOR_OP: write_value <= operand_left ^ operand_right;
                        AND_OP: write_value <= operand_left & operand_right;
                        ADDI: write_value <= operand_left + operand_right;
                        JALR: begin
                            // Operands were read before any destination write.
                            write_value <= pc + 4;
                            next_pc <= jump_target;
                            if (jump_target[1:0] != 0) begin
                                fault <= 1;
                                phase <= FAULT;
                            end
                        end
                        default: begin
                            fault <= 1;
                            phase <= FAULT;
                        end
                    endcase
                end
                WRITEBACK: begin
                    if (destination != 0)
                        registers[destination] <= write_value;
                    pc <= next_pc;
                    retirement <= 1;
                    retire_pc <= pc;
                    retire_instruction <= instruction;
                    retire_next_pc <= next_pc;
                    phase <= FETCH;
                end
                FAULT: phase <= FAULT;
                default: begin
                    fault <= 1;
                    phase <= FAULT;
                end
            endcase
        end
    end
endmodule
