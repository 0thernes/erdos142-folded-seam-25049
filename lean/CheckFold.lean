module
public import FoldSigned
public import FoldShear
public import FoldMixed
public import FoldGate
public import FoldAll

@[expose] public section

#check FoldSigned.signedFloorCap
#check FoldSigned.signedCommonThreshold
#check FoldSigned.halfSumUnique
#check FoldSigned.forcedAllLow
#check FoldSigned.lowPropagation
#check FoldSigned.freshNegativeSplit
#check FoldSigned.terminalInterval
#check FoldSigned.activatedSeamMidpoint
#check FoldSigned.activatedSeamEndpoint
#check FoldSigned.activatedNextOrdinaryPhase
#check FoldSigned.terminalNarrowInterval
#check FoldSigned.ordinaryWidth
#check FoldSigned.clippedCapWidth
#check FoldShear.negative_u_branches
#check FoldShear.clipped_signed_sum
#check FoldShear.negative_u_opposite_sheets
#check FoldShear.equal_u_same_endpoint_sheet
#check FoldShear.raw_seam_sum
#check FoldShear.seam_shear_zero
#check FoldShear.raw_parent_sum
#check FoldShear.full_shear_zero
#check FoldShear.phase_sum_after_shear
#check FoldShear.fresh_raw_zero
#check FoldShear.inherited_raw_zero
#check FoldShear.common_threshold_branches
#check FoldShear.inherited_all_low
#check FoldMixed.congruent_near
#check FoldMixed.seam_geometry
#check FoldMixed.negative_midpoint_high
#check FoldMixed.endpoint_raw_window
#check FoldMixed.endpoint_sheet_zero_low
#check FoldMixed.endpoint_sheet_one_cut
#check FoldMixed.endpoint_retained_zero
#check FoldMixed.midpoint_raw_signed
#check FoldMixed.endpoint_raw_signed
#check FoldMixed.midpoint_parent_raw_signed
#check FoldMixed.endpoint_parent_raw_signed
#check FoldGate.smallPower
#check FoldGate.overhead
#check FoldGate.lossRatio
#check FoldGate.strictGate
#check FoldGate.below
#check FoldGate.separatingColumn
#check FoldGate.separationNumerator
#check FoldGate.binExclusion
#check FoldAll.finiteSelection
#check FoldAll.rate51
#check FoldAll.rateAmplify
#check FoldAll.coefficient
#check FoldAll.allNEndpoint
