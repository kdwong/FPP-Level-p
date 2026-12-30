import SharedGK.Modules.Basic
import AlgebraicFPP.TransportIsotropy
import ClassicalFPP.RationalTensorOccurrenceTransport

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} {Q : CartanPair A h}
  [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)
  (D : CompactWeightData Q) (W : CompactWeightData P)

local notation "K" => ℂ ⊗[ℝ] A

include i

theorem neighbor_coordinates (τ σ : CompactType A) :
    D.IsNeighbor τ σ ↔ W.IsNeighbor τ σ := by
  letI := Q.adjoint
  letI := P.adjoint
  letI := D.noncompact.instComodule
  letI := W.noncompact.instComodule
  obtain ⟨f,hf⟩ := noncompact_map i D W
  have he (p : K →ₐ[ℂ] ℂ) (x : D.noncompact) :
      f.toLinearMap (atPoint p D.noncompact.instComodule x) =
        atPoint p W.noncompact.instComodule (f.toLinearMap x) := by
    have ha (v : D.noncompact) :
        (atPoint p D.noncompact.instComodule v).val = atPoint p Q.adjoint v.val :=
      (atPoint_natural p D.noncompact.subtype.toLinearMap D.noncompact.subtype.map_coact v).symm
    have hb (v : W.noncompact) :
        (atPoint p W.noncompact.instComodule v).val = atPoint p P.adjoint v.val :=
      (atPoint_natural p W.noncompact.subtype.toLinearMap W.noncompact.subtype.map_coact v).symm
    apply Subtype.ext
    change (f (atPoint p D.noncompact.instComodule x)).val =
      (atPoint p W.noncompact.instComodule (f x)).val
    rw [hf,ha,hb,hf]
    exact i.adjoint p x.val
  let F : Hom ℂ K D.noncompact W.noncompact :=
    ⟨f.toLinearMap,colinear_of_algebraicPoints rP.separates f.toLinearMap he⟩
  exact compactType_occurs_tensor_bijective_right_iff τ.action D.noncompact.instComodule
    W.noncompact.instComodule F f.bijective σ

end CompactWeightData
end ClassicalFPP
