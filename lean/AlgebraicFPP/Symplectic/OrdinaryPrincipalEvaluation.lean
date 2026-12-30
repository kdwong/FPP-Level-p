import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.CartanOrdinaryReciprocity
import ClassicalFPP.OrdinarySplitData

/-! Compact Frobenius reciprocity at a parabolic with discrete compact intersection. -/

noncomputable section
open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {a : Type u} [AddCommGroup a] [Module ℂ a]
  (D : OrdinaryInduction.SplitData N a) (Z : Representations.{u} M)
  {U : Type u} [AddCommGroup U] [Module ℂ U]

/-- If the compact and parabolic tangent algebras are complementary,
compact evaluation identifies the two spaces of intertwiners for every
continuous inducing parameter. -/
theorem ordinary_principal_evaluation
    (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : N.parabolicData.compact.coordinate = r)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hd : Disjoint N.parabolicData.parabolic.toSubmodule P.k.toSubmodule)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U) (ν : Module.Dual ℂ a) :
    let X := (N.parameterFunctor (D.character ν) P.preservesBracket).obj Z
    let _ := c
    let _ := X.coaction
    let _ : TauCeti.Comodule ℂ B U := Corestrict r.toCoalgHom
    let _ := Z.coaction
    ∃ F : Hom ℂ (ℂ ⊗[ℝ] A₀) U X.V ≃ₗ[ℂ] Hom ℂ B U Z.V,
      ∀ f u, F f u = N.parameterEvaluation P.preservesBracket (D.character ν) Z (f u) := by
  subst r
  have hi (Y : N.parabolicData.parabolic) (hY : Y.val ∈ P.k) :
      Y ∈ N.parabolicData.parabolicPair.inclusion.range := by
    have hz : Y = 0 := Subtype.ext (Submodule.disjoint_def.mp hd Y.val Y.property hY)
    exact ⟨0, (map_zero _).trans hz.symm⟩
  have he := P.ordinaryParameterEvaluation_bijective M N hA hspan hi (D.character ν) Z c
  let e := N.parameterEvaluationFixedFibre P.preservesBracket (D.character ν) Z c
    (D.compact_trivial ν)
  have hb := N.parameterEvaluationFixedFibre_bijective P.preservesBracket (D.character ν) Z c
    (D.compact_trivial ν) he
  exact ⟨LinearEquiv.ofBijective e hb,
    N.parameterEvaluationFixedFibre_apply P.preservesBracket (D.character ν) Z c
      (D.compact_trivial ν)⟩

end ClassicalFPP.CartanPair
