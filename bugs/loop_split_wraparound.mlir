// Family 1 witness: signed loop, comparison value equal to INT32_MAX, predicate greater_than.
// Launch with lb=0, ub=4, c=2147483647 (runtime arguments).
// Original: iv > INT32_MAX never holds; out = 0+1+2+3 = 6.
// Model of -O3 split: c+1 wraps to INT32_MIN, every iteration takes then; out = 4006.
// (The then-branch computes a value inside the if so canonicalization cannot turn it into select.)
cuda_tile.module @loopsplit_family1 {
  entry @kernel(%out: tile<ptr<i32>>, %lb: tile<i32>, %ub: tile<i32>, %c: tile<i32>) {
    %step = constant <i32: 1> : tile<i32>
    %zero = constant <i32: 0> : tile<i32>
    %big = constant <i32: 1000> : tile<i32>
    %r = for %iv in (%lb to %ub, step %step) : tile<i32> iter_values(%acc = %zero) -> (tile<i32>) {
      %cond = cmpi greater_than %iv, %c, signed : tile<i32> -> tile<i1>
      %v = if %cond -> (tile<i32>) {
        %m = addi %big, %iv : tile<i32>
        yield %m : tile<i32>
      } else {
        yield %iv : tile<i32>
      }
      %acc2 = addi %acc, %v : tile<i32>
      continue %acc2 : tile<i32>
    }
    %tok = store_ptr_tko weak %out, %r : tile<ptr<i32>>, tile<i32> -> token
    return
  }
}
