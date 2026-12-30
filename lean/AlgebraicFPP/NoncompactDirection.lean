import SharedGK.Modules.Basic
import ClassicalFPP.RationalFirstLevel

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionThree

set_option autoImplicit false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    {P : CartanPair A₀ g₀}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (D : CompactWeightData P)

/-- The inclusion of the noncompact summand used to evaluate (D4). -/
abbrev noncompactDirection : D.noncompact →ₗ[ℂ] (ℂ ⊗[ℝ] g₀) := by
  letI := P.adjoint
  exact D.noncompact.toSubmodule.subtype

theorem noncompactDirection_span :
    LinearMap.range (noncompactDirection D) ⊔ P.inclusion.range.toSubmodule = ⊤ := by
  letI := P.adjoint
  change LinearMap.range D.noncompact.toSubmodule.subtype ⊔ P.inclusion.range.toSubmodule = ⊤
  rw [Submodule.range_subtype,D.noncompact_carrier,P.range_eq_fixed,sup_comm]
  exact P.isCompl_k_p.sup_eq_top

theorem noncompactDirection_coaction :
    (noncompactDirection D).rTensor (ℂ ⊗[ℝ] A₀) ∘ₗ
      (letI := P.adjoint; D.noncompact.instComodule).coact =
        P.adjoint.coact ∘ₗ noncompactDirection D :=
  letI := P.adjoint
  (TauCeti.Subcomodule.subtype D.noncompact).map_coact

end ClassicalFPP.SectionThree
