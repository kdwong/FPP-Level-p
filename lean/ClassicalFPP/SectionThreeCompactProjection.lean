import SharedGK.Modules.Basic
import ClassicalFPP.CompactDeformationDetection

noncomputable section

open Representation Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionThree

/-- The nonvanishing assertion of Lemma 3.6 on the full isotypic space.
Evaluation at the identity detects the restriction of the compact section map. -/
theorem compact_isotypic_nonvanishing_iff
    {K M F V E : Type*} [Group K] [Group M]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K V)
    (i : M →* K) (σ : Representation ℂ M E) (T : ρ.IntertwiningMap (coind i σ)) :
    (∃ x : isotypic τ ρ, T x ≠ 0) ↔
      ∃ x : isotypic τ ρ, (T x).val 1 ≠ 0 := by
  classical
  simpa only [not_forall] using
    (not_congr (coinduced_isotypic_vanishing_iff τ ρ i σ T)).symm

end ClassicalFPP.SectionThree
