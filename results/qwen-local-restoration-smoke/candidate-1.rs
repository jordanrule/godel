use vstd::prelude::*;
fn main() {}
verus! {
proof fn target(x: int, y: int)
    ensures (x+y)*(x+y) == x*x + 2*x*y + y*y,
{
    assert((x + y) * (x + y) == x * x + x * y + y * x + y * y);
    assert(x * y == y * x);
    assert(x * x + x * y + y * x + y * y == x * x + 2 * x * y + y * y);
}
}