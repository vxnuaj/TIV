// Round-trip defect in cuda-tile v13.5.0 (also on main at 5c968ec): `load_ptr_tko` with a padding value
// and no mask. Generic form (valid): operandSegmentSizes = [source 1, mask 0, paddingValue 1, token 0].
// `cuda-tile-opt` prints it in the custom form as `load_ptr_tko weak %p, %pad : ...`, and parsing that
// text fails: the assembly format `(`,` $mask^)? (`,` $paddingValue^)?` reads %pad as the mask.
"builtin.module"() ({
  "cuda_tile.module"() <{sym_name = "kernels"}> ({
    "cuda_tile.entry"() <{function_type = (!cuda_tile.tile<ptr<f32>>) -> (), sym_name = "k"}> ({
    ^bb0(%arg0: !cuda_tile.tile<ptr<f32>>):
      %p = "cuda_tile.reshape"(%arg0) : (!cuda_tile.tile<ptr<f32>>) -> !cuda_tile.tile<1xptr<f32>>
      %pad = "cuda_tile.constant"() <{value = dense<0.000000e+00> : !cuda_tile.tile<1xf32>}> : () -> !cuda_tile.tile<1xf32>
      %r:2 = "cuda_tile.load_ptr_tko"(%p, %pad) <{memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: 1, 0, 1, 0>}> : (!cuda_tile.tile<1xptr<f32>>, !cuda_tile.tile<1xf32>) -> (!cuda_tile.tile<1xf32>, !cuda_tile.token)
      "cuda_tile.return"() : () -> ()
    }) : () -> ()
  }) : () -> ()
}) : () -> ()
