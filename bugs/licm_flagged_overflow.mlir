// LICM hoists a multiplication with overflow<no_signed_wrap> out of a loop that may run zero times.
cuda_tile.module @licm_nsw_speculated {
  entry @kernel(%out: tile<ptr<i32>>, %a: tile<i32>, %b: tile<i32>, %n: tile<i32>) {
    %lb = constant <i32: 0> : tile<i32>
    %st = constant <i32: 1> : tile<i32>
    %r = for %iv in (%lb to %n, step %st) : tile<i32> iter_values(%acc = %lb) -> (tile<i32>) {
      %m = muli %a, %b overflow<no_signed_wrap> : tile<i32>
      %acc2 = addi %acc, %m : tile<i32>
      continue %acc2 : tile<i32>
    }
    %t = store_ptr_tko weak %out, %r : tile<ptr<i32>>, tile<i32> -> token
    return
  }
}
