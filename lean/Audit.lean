import Neuschel
import ThisWork
import Lean.Util.CollectAxioms

#print axioms Neuschel.neuschel_theorem_3_1_published
#print axioms ThisWork.asymptotic_extraction
#print axioms ThisWork.paper_saddle_asymptotics
#print axioms ThisWork.paperMomentTransform_entry
#print axioms ThisWork.paperMomentTransform_norm_bounds
#print axioms ThisWork.CompactSaddleFamily.LocalParabolicData.inverse_normalizer_eq_gaussian
#print axioms ThisWork.Analytic.log_norm_Gamma_vertical_ratio_le
#print axioms ThisWork.LateralLocalData.normalized_mesoscopic_real_remainder_tendsto
#print axioms ThisWork.TStar.asymptotic_extraction
#print axioms ThisWork.branch_combination_separationBound
#print axioms ThisWork.equalSlope_mellinBarnes_asymptotics
#print axioms ThisWork.TStar.mellinBarnes_asymptotics
#print axioms ThisWork.OffCutLocalData.normalized_originalMoment_tendsto
#print axioms ThisWork.offCut_noncancellation
#print axioms ThisWork.LateralLocalData.normalized_originalMoment_tendsto
#print axioms ThisWork.LateralLocalData.normalized_mesoscopic_hankel_tendsto
#print axioms ThisWork.CompactSaddleFamily.LocalParabolicData.normalized_modelMoment_tendsto
#print axioms ThisWork.CompactSaddleFamily.LocalParabolicData.vector_growth
#print axioms ThisWork.logDeriv_signedKernel
#print axioms ThisWork.uniform_signedSaddleEquation_region
#print axioms ThisWork.log_norm_signedKernel_error
#print axioms ThisWork.exists_compactSaddleFamily_of_approximation
#print axioms ThisWork.branch_saddle_asymptotics
#print axioms ThisWork.SaddleAsymptotics.scalar_growth
#print axioms ThisWork.SaddleAsymptotics.growth
#print axioms ThisWork.LateralLocalData.normalized_mesoscopic_remainder_tendsto
#print axioms ThisWork.SaddleAsymptotics.normalized_moments
#print axioms ThisWork.SaddleAsymptotics.normalized_recentered_moments
#print axioms ThisWork.canonical_noncancellation
#print axioms ThisWork.branch_linearIndependent
#print axioms ThisWork.branch_stronglyRecessive
#print axioms ThisWork.RankThree.equal_normEstimate
#print axioms ThisWork.RankThree.equal_linearIndependent
#print axioms ThisWork.RankThree.equal_stronglyRecessive
#print axioms ThisWork.lemma8
#print axioms ThisWork.lemma8_one
#print axioms ThisWork.lemma8_with_strongRecessiveness

-- Select by defining module, covering generated declarations and private
-- helpers as well as every named theorem in the consolidated development.
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[``Neuschel.neuschel_theorem_3_1_published,
    ``ThisWork.paper_saddle_asymptotics,
    ``ThisWork.paperMomentTransform_entry,
    ``ThisWork.paperMomentTransform_norm_bounds,
    ``ThisWork.CompactSaddleFamily.LocalParabolicData.inverse_normalizer_eq_gaussian,
    ``ThisWork.Analytic.log_norm_Gamma_vertical_ratio_le,
    ``ThisWork.LateralLocalData.normalized_mesoscopic_real_remainder_tendsto,
    ``ThisWork.asymptotic_extraction, ``ThisWork.TStar.asymptotic_extraction,
    ``ThisWork.paperIntegral_apply, ``ThisWork.paperRho_eq_exp,
    ``ThisWork.paperBranchKernel_eq_kernel, ``ThisWork.branchLabel_paperIndex,
    ``ThisWork.paperNonrecessive_separationBound,
    ``ThisWork.branch_combination_separationBound, ``ThisWork.separationRate_pos,
    ``ThisWork.equalSlope_mellinBarnes_asymptotics,
    ``ThisWork.TStar.mellinBarnes_asymptotics,
    ``ThisWork.branch_normEstimate, ``ThisWork.branch_linearIndependent,
    ``ThisWork.branch_stronglyRecessive,
    ``ThisWork.OffCutLocalData.normalized_originalMoment_tendsto,
    ``ThisWork.offCut_noncancellation,
    ``ThisWork.LateralLocalData.normalized_originalMoment_tendsto,
    ``ThisWork.LateralLocalData.normalized_mesoscopic_hankel_tendsto,
    ``ThisWork.CompactSaddleFamily.LocalParabolicData.normalized_modelMoment_tendsto,
    ``ThisWork.CompactSaddleFamily.LocalParabolicData.vector_growth,
    ``ThisWork.logDeriv_signedKernel,
    ``ThisWork.uniform_signedSaddleEquation_region,
    ``ThisWork.log_norm_signedKernel_error,
    ``ThisWork.exists_compactSaddleFamily_of_approximation,
    ``ThisWork.branch_saddle_asymptotics,
    ``ThisWork.SaddleAsymptotics.scalar_growth,
    ``ThisWork.SaddleAsymptotics.growth,
    ``ThisWork.LateralLocalData.normalized_mesoscopic_remainder_tendsto,
    ``ThisWork.SaddleAsymptotics.normalized_moments,
    ``ThisWork.SaddleAsymptotics.zeroth_growth,
    ``ThisWork.SaddleAsymptotics.normalized_recentered_moments,
    ``ThisWork.canonical_noncancellation,
    ``ThisWork.RankThree.equal_normEstimate,
    ``ThisWork.RankThree.equal_linearIndependent,
    ``ThisWork.RankThree.equal_stronglyRecessive,
    ``ThisWork.lemma8, ``ThisWork.lemma8_one,
    ``ThisWork.lemma8_with_strongRecessiveness]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx]!
      | none => env.mainModule
    if (`Neuschel).isPrefixOf moduleName || (`ThisWork).isPrefixOf moduleName then
      names := names.push name
  for name in required do
    unless names.contains name do
      throwError "Axiom audit did not find required theorem {name}"
  for name in names.qsort Name.lt do
    let dependencies ← Lean.collectAxioms name
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {name}"
  logInfo m!"Axiom audit passed for all {names.size} project declarations."
