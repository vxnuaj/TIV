// LoopSplit treats a loop-carried iter_value as loop-invariant (block arguments have no defining op).
// cuda-tile-optimize --opt-level=3 segfaults on this kernel.
cuda_tile.module @loopsplit_itervalue {
  entry @kernel(%out: tile<ptr<i32>>, %s: tile<i32>) {
    %lb = constant <i32: 0> : tile<i32>
    %ub = constant <i32: 4> : tile<i32>
    %st = constant <i32: 1> : tile<i32>
    %one = constant <i32: 1> : tile<i32>
    %r = for %iv in (%lb to %ub, step %st) : tile<i32> iter_values(%acc = %s) -> (tile<i32>) {
      %c = cmpi less_than %acc, %iv, signed : tile<i32> -> tile<i1>
      %v = if %c -> (tile<i32>) {
        %a = addi %acc, %iv : tile<i32>
        yield %a : tile<i32>
      } else {
        %b = addi %acc, %one : tile<i32>
        yield %b : tile<i32>
      }
      continue %v : tile<i32>
    }
    %t = store_ptr_tko weak %out, %r : tile<ptr<i32>>, tile<i32> -> token
    return
  }
}
