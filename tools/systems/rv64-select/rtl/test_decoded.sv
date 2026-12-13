// SPDX-License-Identifier: Apache-2.0
module test_decoded;
    logic clk = 0;
    always #5 clk = ~clk;
    logic reset = 1;
    logic first_bit = 0, second_bit = 1;
    logic [63:0] first_left = 41, first_right = 93, second_left = 17, second_right = 101;
    logic same, correct, flawed_same;
    logic [61:0] return_high = 62'h8000;
    logic return_low = 1;
    logic [63:0] expected_first, expected_second;
    integer trial, cycle;
    bit saw_timing_difference;

    decoded_miter normal(
        .clk(clk), .reset(reset), .first_bit(first_bit), .second_bit(second_bit),
        .first_left(first_left), .first_right(first_right), .second_left(second_left),
        .second_right(second_right), .return_high(return_high), .return_low(return_low),
        .same_observation(same), .correct_execution(correct));
    decoded_miter #(.EXTRA_WAIT_ON_ONE(1)) flawed(
        .clk(clk), .reset(reset), .first_bit(first_bit), .second_bit(second_bit),
        .first_left(first_left), .first_right(first_right), .second_left(second_left),
        .second_right(second_right), .return_high(return_high), .return_low(return_low),
        .same_observation(flawed_same), .correct_execution());

    logic missing_fault, alignment_fault, instruction_fault, zero_fault, target_fault;
    logic zero_retired, sign_retired, alias_retired, signed_jump_retired, bad_jump_retired;
    logic bad_jump_fault;
    logic [63:0] zero_result, sign_result, alias_next, alias_link, signed_jump_next, bad_jump_link;
    decoded_core #(.MAPPED(20'hffff7)) missing_byte(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(missing_fault), .result(), .link_register());
    decoded_core #(.ENTRY(64'h10002)) misaligned_fetch(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(alignment_fault), .result(), .link_register());
    decoded_core #(.IMAGE(160'h00008067006645330053733300c5c33342a002b3)) malformed_instruction(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(instruction_fault), .result(), .link_register());
    decoded_core #(.IMAGE(160'h00008067006645330053733300c5c33300000000)) zero_instruction(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(zero_fault), .result(), .link_register());
    decoded_core misaligned_return(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20002), .retirement(), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(target_fault), .result(), .link_register());
    // addi x0,x0,-1; addi a0,x0,7. A write to x0 cannot affect the second instruction.
    decoded_core #(.IMAGE(160'h00000000000000000000000000700513fff00013)) zero_register(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(zero_retired), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(), .result(zero_result), .link_register());
    decoded_core #(.IMAGE(160'h00000000000000000000000000000000fff00513)) signed_immediate(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(sign_retired), .retire_pc(), .retire_instruction(),
        .retire_next_pc(), .fault(), .result(sign_result), .link_register());
    // jalr ra,ra,0 must use the old ra when computing its target.
    decoded_core #(.IMAGE(160'h00000000000000000000000000000000000080e7)) aliased_jump(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20001), .retirement(alias_retired), .retire_pc(), .retire_instruction(),
        .retire_next_pc(alias_next), .fault(), .result(), .link_register(alias_link));
    // jalr ra,ra,-1: sign extension and addition precede clearing bit zero.
    decoded_core #(.IMAGE(160'h00000000000000000000000000000000fff080e7)) signed_jump(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20002), .retirement(signed_jump_retired), .retire_pc(),
        .retire_instruction(), .retire_next_pc(signed_jump_next), .fault(), .result(),
        .link_register());
    decoded_core #(.IMAGE(160'h00000000000000000000000000000000000080e7)) bad_aliased_jump(
        .clk(clk), .reset(reset), .select_left(first_bit), .left(first_left), .right(first_right),
        .return_address(64'h20002), .retirement(bad_jump_retired), .retire_pc(),
        .retire_instruction(), .retire_next_pc(), .fault(bad_jump_fault), .result(),
        .link_register(bad_jump_link));

    initial begin
        for (trial = 0; trial < 64; trial = trial + 1) begin
            @(negedge clk);
            reset = 1;
            first_bit = trial[0];
            second_bit = ~trial[0];
            first_left = {$urandom, $urandom};
            first_right = {$urandom, $urandom};
            second_left = {$urandom, $urandom};
            second_right = {$urandom, $urandom};
            expected_first = first_bit ? first_left : first_right;
            expected_second = second_bit ? second_left : second_right;
            saw_timing_difference = 0;
            @(negedge clk);
            reset = 0;
            for (cycle = 1; cycle <= 21; cycle = cycle + 1) begin
                @(negedge clk);
                if (cycle <= 20 && (!same || !correct))
                    $fatal(1, "Decoded selector failed on trial %0d cycle %0d", trial, cycle);
                if (!flawed_same) saw_timing_difference = 1;
                if (cycle == 1 && (!missing_fault || !alignment_fault))
                    $fatal(1, "Fetch validity/alignment failure was not detected");
                if (cycle == 2 && (!instruction_fault || !zero_fault))
                    $fatal(1, "Malformed instruction was not rejected");
                if (cycle == 4 && (!sign_retired || sign_result != 64'hffffffffffffffff ||
                        !alias_retired || alias_next != 64'h20000 || alias_link != 64'h10004 ||
                        !signed_jump_retired || signed_jump_next != 64'h20000))
                    $fatal(1, "Sign extension or source-before-destination JALR failed");
                if (cycle >= 3 && (!bad_jump_fault || bad_jump_retired || bad_jump_link != 64'h20002))
                    $fatal(1, "Faulting JALR retired or wrote its destination");
                if (cycle == 8 && (!zero_retired || zero_result != 7))
                    $fatal(1, "Register zero semantics failed");
                if (cycle == 19 && !target_fault)
                    $fatal(1, "Misaligned return target was not rejected");
                if (cycle == 20) begin
                    if (normal.first_result != expected_first || normal.second_result != expected_second)
                        $fatal(1, "Selector returned wrong values");
                end
            end
            if (!saw_timing_difference)
                $fatal(1, "Deliberate secret-dependent stall escaped the timing observer");
            if (flawed.first_result != expected_first || flawed.second_result != expected_second)
                $fatal(1, "Negative timing control did not preserve the final values");
        end
        $display("64 decoded selector pairs passed; 20 clocks, five retirements each");
        $display("Fetch/decode/x0/sign/JALR boundaries passed");
        $display("Secret-dependent one-clock stall changed observations but preserved results");
        $finish;
    end
endmodule
