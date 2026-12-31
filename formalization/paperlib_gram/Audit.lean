module

import GaussianRootConfinement
import GaussianStieltjesBound
import GaussianAveragedLocalLaw
import GaussianLocalPencilCount
import GaussianWeightedTruncation
import GaussianRandomLevelTrace

-- These equalities also check the full types, including the implicit arguments.
example : @RidgeCCA.canonicalGaussianGramLimits =
    @RidgeCCA.canonicalGaussianGramLimits_of_standard RidgeCCA.standardGaussianFeatureGramLimits :=
  rfl

example : @RidgeCCA.SphericalDesign.canonicalBulk_schurMinEigenvalue_fixedOffset =
    @RidgeCCA.SphericalDesign.canonicalBulk_schurMinEigenvalue_fixedOffset_of_standardGram
      RidgeCCA.standardGaussianFeatureGramLimits := rfl

#print axioms PaperLib.Probability.RandomMatrix.sampleCovariance_tendsto_ae_marchenkoPastur
#print axioms ProbabilityTheory.isotropicSpiked_sampleCovariance_tendstoInMeasure_bulk
#print axioms RidgeCCA.standardGaussianFeatureGramLimits
#print axioms RidgeCCA.canonicalGaussianGramLimits
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_schurMinEigenvalue_fixedOffset
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_conditionalSchurCenter_regular
#print axioms RidgeCCA.signedSampleSchur_leadingRoot_abs_le_of_center
#print axioms RidgeCCA.signedSampleSchur_leadingRoot_confinement_at_center
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_leadingRoot_confinement
#print axioms RidgeCCA.finiteEdgeMap_upperBranch_localization_bound
#print axioms RidgeCCA.finiteEdgeMap_upperBranch_unique
#print axioms RidgeCCA.finiteSignedStieltjes_spec
#print axioms RidgeCCA.finiteStieltjes_regularEdge_sqrt
#print axioms RidgeCCA.ridgeHatConditionalEdge_stieltjes_sqrt
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_conditionalStieltjes_sqrt
#print axioms RidgeCCA.ridgeHatConditionalEdge_averagedLocalLaw
#print axioms RidgeCCA.ridgeHatConditionalEdge_dyadic_count
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_conditionalAveragedLocalLaw
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_conditionalSchur_dyadic_count
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_typical_conditionalTail
#print axioms RidgeCCA.EdgeRadiusGrid.count_le_of_dyadic
#print axioms RidgeCCA.signedSampleSchur_rootCount_le
#print axioms RidgeCCA.hasLocalEdgeCount_of_schurCount
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_schur_increment
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_schurCount_uniformRadii
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_localPencilCount
#print axioms RidgeCCA.SphericalDesign.ordered_edgeModeWeight_bounds
#print axioms RidgeCCA.OrderedPencilBasis.smoothedEdgeTail_sup_le
#print axioms RidgeCCA.uniformEdgeTruncation_of_selectedLocalEdgeCount
#print axioms RidgeCCA.hasUniformEdgeTruncation_iff_sup
#print axioms RidgeCCA.EdgeTruncationBandwidth.along
#print axioms RidgeCCA.quarticEdgeBandwidth_along
#print axioms RidgeCCA.powerEdgeBandwidth_along
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_weightedEdgeTruncation
#print axioms RidgeCCA.cutoffSmoothedRidgeTraceAtSize_tendsTo
#print axioms RidgeCCA.HasRidgeMatrixWeakLimitAtSize.trace
#print axioms RidgeCCA.ridgeEdgeTraceTest_le_window
#print axioms RidgeCCA.ridgeTrace_boundary_of_windowCounts
#print axioms RidgeCCA.smoothedRidgeTrace_randomLevel_for_measure
#print axioms RidgeCCA.smoothedRidgeTrace_randomLevel_of_weakLimit
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_conditionalEdge_tendsTo
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_leadingRoot_tendsTo
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_fixedWindow_rootCount
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_randomLevelEdgeEstimates
#print axioms RidgeCCA.SphericalDesign.canonicalBulk_smoothedRidgeTrace_randomLevel
