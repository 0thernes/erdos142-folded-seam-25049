module
public import FoldAll
public import FoldAverage
public import FoldScale
public import OddTransfer

@[expose] public section

#check FoldAll.finiteSelection
#check FoldAll.rate51
#check FoldAll.rateAmplify
#check FoldAll.coefficient
#check FoldAll.allNEndpoint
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
#check FoldScale.B_odd
#check FoldScale.bernoulli
#check FoldScale.doublingChunk
#check FoldScale.symbolicMargin
#check FoldScale.millionMargin
#check FoldScale.Q_odd
#check FoldScale.Q_square
#check FoldScale.capacity
#check FoldScale.endpoint
#check OddTransfer.oddGap
#check OddTransfer.rowsLower
#check OddTransfer.averageLower
#check OddTransfer.acceptedEndpoint
