import SharedGK.Modules.Basic
import ClassicalFPP.CartanHermitianCore
import AlgebraicFPP.HCInflation
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.InflatedCartanPair

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000
set_option maxRecDepth 2600

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    (P : CartanPair A g) (Q : CartanPair B g)

local notation "Ac" => ℂ ⊗[ℝ] A
local notation "Bc" => ℂ ⊗[ℝ] B
local notation "gc" => ℂ ⊗[ℝ] g

variable (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (h : Q.adjoint = corestrictRationalComodule f.toCoalgHom P.adjoint)

include h in
/-- A morphism on the compact groups which preserves the adjoint
action preserves the inclusion of their Lie algebras. This uses
faithfulness of the adjoint action of the ambient Lie algebra. -/
theorem tangent_of_adjoint (T : AlgebraicGroupLieAlgebra ℂ Bc) :
    Q.inclusion T = P.inclusion (coordinateTangentMap f T) := by
  letI := P.complex_isKilling
  apply LieDerivation.injective_ad_of_center_eq_bot
    (show LieAlgebra.center ℂ (gc) = ⊥ by simp)
  ext Y
  change -⁅Y,Q.inclusion T⁆ = -⁅Y,P.inclusion (coordinateTangentMap f T)⁆
  rw [lie_skew,lie_skew]
  have hd := Q.adjoint_differential T Y
  rw [h] at hd
  have ht := corestrict_coactComponent f.toCoalgHom P.adjoint (tangentFunctional (Bc) T) Y
  rw [← coordinateTangentMap_functional] at ht
  exact hd.symm.trans (ht.trans (P.adjoint_differential _ _))

include h in
/-- When the Cartan involutions also agree, these inclusions have
the same image. Consequently the differential is bijective. -/
theorem bijective_of_adjoint (hθ : Q.theta = P.theta) :
    Function.Bijective (coordinateTangentMap (A := (Ac)) (B := (Bc)) f) := by
  have he := tangent_of_adjoint P Q f h
  constructor
  · intro X Y hXY
    apply Q.injective_inclusion
    rw [he,he,hXY]
  · intro X
    have hx : P.inclusion X ∈ Q.inclusion.range := by
      rw [Q.range_eq_fixed,hθ,← P.range_eq_fixed]
      exact ⟨X,rfl⟩
    obtain ⟨Y,hY⟩ := hx
    exact ⟨Y,P.injective_inclusion ((he Y).symm.trans hY)⟩

end ClassicalFPP.ABPTV.Inflation
