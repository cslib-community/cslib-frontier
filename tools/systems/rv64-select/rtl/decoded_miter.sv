// SPDX-License-Identifier: Apache-2.0
// Reset-bounded relational and functional checks for the fixed executable image.
module decoded_miter #(
    parameter bit EXTRA_WAIT_ON_ONE = 0
)(
    input logic clk,
    input logic reset,
    input logic first_bit,
    input logic second_bit,
    input logic [63:0] first_left, first_right, second_left, second_right,
    // All public JALR targets admitted by the Lean slice: bit0 may be set, bit1 is clear.
    input logic [61:0] return_high,
    input logic return_low,
    output logic same_observation,
    output logic correct_execution
);
    logic [63:0] return_address;
    logic first_retired, second_retired, first_fault, second_fault;
    logic [63:0] first_pc, first_next, first_result, second_pc, second_next, second_result;
    logic [31:0] first_instruction, second_instruction;
    logic [63:0] first_expected, second_expected, expected_return;
    logic [5:0] active_cycles;
    logic expected_retirement;
    logic [63:0] expected_pc, expected_next;
    logic [31:0] expected_instruction;
    assign return_address = {return_high, 1'b0, return_low};

    decoded_core #(.EXTRA_WAIT_ON_ONE(EXTRA_WAIT_ON_ONE)) first(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(return_address), .retirement(first_retired), .retire_pc(first_pc),
        .retire_instruction(first_instruction), .retire_next_pc(first_next), .fault(first_fault),
        .result(first_result), .link_register());
    decoded_core #(.EXTRA_WAIT_ON_ONE(EXTRA_WAIT_ON_ONE)) second(
        .clk(clk), .reset(reset), .select_left(second_bit), .left(second_left), .right(second_right),
        .return_address(return_address), .retirement(second_retired), .retire_pc(second_pc),
        .retire_instruction(second_instruction), .retire_next_pc(second_next), .fault(second_fault),
        .result(second_result), .link_register());

    always_ff @(posedge clk) begin
        if (reset) begin
            first_expected <= first_bit ? first_left : first_right;
            second_expected <= second_bit ? second_left : second_right;
            expected_return <= {return_high, 2'b00};
            active_cycles <= 0;
        end else begin
            active_cycles <= active_cycles + 1;
        end
    end

    assign same_observation =
        {first_retired, first_pc, first_instruction, first_next, first_fault} ==
        {second_retired, second_pc, second_instruction, second_next, second_fault};
    assign expected_retirement = active_cycles != 0 && active_cycles <= 20 &&
        active_cycles[1:0] == 0;
    always_comb begin
        expected_pc = 0;
        expected_instruction = 0;
        expected_next = 0;
        case (active_cycles)
             4: begin expected_pc = 64'h10000; expected_instruction = 32'h40a002b3;
                      expected_next = 64'h10004; end
             8: begin expected_pc = 64'h10004; expected_instruction = 32'h00c5c333;
                      expected_next = 64'h10008; end
            12: begin expected_pc = 64'h10008; expected_instruction = 32'h00537333;
                      expected_next = 64'h1000c; end
            16: begin expected_pc = 64'h1000c; expected_instruction = 32'h00664533;
                      expected_next = 64'h10010; end
            20: begin expected_pc = 64'h10010; expected_instruction = 32'h00008067;
                      expected_next = expected_return; end
            default: begin end
        endcase
    end
    // This check concerns the first 20 active clocks only. The core does not halt on JALR.
    assign correct_execution = active_cycles > 20 ||
        (!first_fault && !second_fault &&
         first_retired == expected_retirement && second_retired == expected_retirement &&
         first_pc == expected_pc && second_pc == expected_pc &&
         first_instruction == expected_instruction && second_instruction == expected_instruction &&
         first_next == expected_next && second_next == expected_next &&
         (active_cycles != 20 ||
          (first_result == first_expected && second_result == second_expected)));
endmodule
