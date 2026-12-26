import ClassicalFPP.CartanNoncompactCoaction
import ClassicalFPP.RationalFirstLevel

/-! Occurrence on the actual noncompact Cartan summand gives a compact neighbour. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 100000

namespace ClassicalFPP.CompactWeightData
universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}

/-- The actual rational adjoint coaction on P.p defines the same neighbours
as any compact weight datum on P. This is transport by the existing exact
noncompact-carrier identity. -/
theorem isNeighbor_of_noncompactAdjoint_occurs
    (D : CompactWeightData P) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (δ θ : CompactType A₀)
    (hθ : letI := δ.action
      letI := P.noncompactAdjointComodule hC
      θ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) P.p)) :
    D.IsNeighbor δ θ := by
  letI := P.adjoint
  letI : Module.Free ℂ (ℂ ⊗[ℝ] A₀) := Module.Free.of_divisionRing ℂ _
  letI : Module.Flat ℂ (ℂ ⊗[ℝ] A₀) := Module.Flat.of_free
  have hEq : D.noncompact = P.noncompactAdjointSubcomodule hC := by
    apply TauCeti.Subcomodule.ext
    intro X
    change X ∈ D.noncompact.toSubmodule ↔ X ∈ P.p
    rw [D.noncompact_carrier]
  let occ (S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)) : Prop :=
    letI := δ.action
    letI := S.instComodule
    θ.Occurs (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) S)
  exact (congrArg occ hEq).mpr hθ

end ClassicalFPP.CompactWeightData
