module
public import FoldAll
public import FoldScore
public import FoldAverage
public import FoldGrid

@[expose] public section

#check FoldAll.finiteSelection
#check FoldAll.rate51
#check FoldAll.rateAmplify
#check FoldAll.coefficient
#check FoldAll.allNEndpoint
#check FoldScore.sq_nonneg
#check FoldScore.sq_bound
#check FoldScore.radix_ge_one
#check FoldScore.digit_bound
#check FoldScore.score_bound
#check FoldScore.quadratic_defect
#check FoldScore.digit_defect_identity
#check FoldScore.nonnegative_digit_defect
#check FoldScore.gap_pays
#check FoldScore.wrap_pays
#check FoldScore.score_defect_step
#check FoldScore.stopped_step
#check FoldScore.stopped_suffix
#check FoldScore.nonnegative_step
#check FoldScore.nonnegative_suffix
#check FoldScore.prefix_nonnegative
#check FoldScore.paid_step
#check FoldScore.shift_eighth
#check FoldScore.full_wrap_prefix_stop
#check FoldScore.full_gap_prefix_stop
#check FoldScore.no_stop_gap_suffix
#check FoldAverage.boundedKeys
#check FoldAverage.endpointBounded
#check FoldAverage.total_mul_left
#check FoldAverage.independentBlockHits
#check FoldAverage.rotationTotal
#check FoldAverage.eighthShiftTotal
#check FoldAverage.total_add_pointwise
#check FoldAverage.swapTotals
#check FoldAverage.constantTotal
#check FoldAverage.parentAverage
#check FoldAverage.endpoint
#check FoldGrid.multipleEarlier
#check FoldGrid.pivotRemainder
#check FoldGrid.diagonalNonzero
#check FoldGrid.gapAtPivot
#check FoldGrid.buildBase
