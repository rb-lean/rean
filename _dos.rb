import CauchySchwarzInequality as csi
set big to []
set i to 0
while i < 100000
    set big to push(big, i)
    set i to i + 1
end
set r to csi.build_finite_sums(big)
say to_text(length(r.left.base.domain.name))
