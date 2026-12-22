# Minimal reproducer: cuTile Python emits `assume div_by<4>` on the constant stride 1 of a size-1 dimension.
# Run with CUDA_TILE_DUMP_TILEIR=<dir> and look for `assume div_by<4>, %cst_1_i32` in the dumped kernel.
import cuda.tile as ct
import torch


@ct.kernel
def copy1(x, y):
    t = ct.load(x, index=(0,), shape=(1,))
    ct.store(y, index=(0,), tile=t)


x = torch.ones(1, device="cuda", dtype=torch.float32)
y = torch.zeros(1, device="cuda", dtype=torch.float32)
ct.launch(torch.cuda.current_stream(), (1, 1, 1), copy1, (x, y))
torch.cuda.synchronize()
print("y =", y.item())
