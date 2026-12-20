import ClassicalFPP.ParabolicEnvelopingAction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.AlgebraicPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C B g : Type*} [CommRing C] [Bialgebra ℂ C] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]

/-- A map of compact groups for two algebraic pairs with the same ambient Lie algebra. -/
structure CompactRestriction (P : AlgebraicPair C g) (Q : AlgebraicPair B g) where
  coordinate : C →ₐc[ℂ] B
  tangent : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ C
  inclusion_eq : Q.inclusion = P.inclusion.comp tangent
  tangent_eq : ∀ Y,
    (tangentFunctional B Y).comp coordinate.toCoalgHom.toLinearMap = tangentFunctional C (tangent Y)
  adjoint_eq : Q.adjoint.coact = (coordinate.toCoalgHom.toLinearMap.lTensor g).comp P.adjoint.coact

namespace CompactRestriction

variable {P : AlgebraicPair C g} {Q : AlgebraicPair B g} (r : CompactRestriction P Q)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g

/-- Restriction of the adjoint coaction commutes with passage to the enveloping algebra. -/
theorem enveloping_adjoint (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (u : 𝕌) :
    EnvelopingCoaction.algebraMap Q.adjoint hQ u =
      (r.coordinate.toCoalgHom.toLinearMap.lTensor 𝕌) (EnvelopingCoaction.algebraMap P.adjoint hP u) := by
  let M := Algebra.TensorProduct.map (AlgHom.id ℂ 𝕌) r.coordinate.toAlgHom
  have h : (M.comp (EnvelopingCoaction.algebraMap P.adjoint hP)) =
      EnvelopingCoaction.algebraMap Q.adjoint hQ := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro x
    let j := (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ 𝕌).toLinearMap
    let p := r.coordinate.toCoalgHom.toLinearMap
    change p.lTensor 𝕌
        (EnvelopingCoaction.algebraMap P.adjoint hP (UniversalEnvelopingAlgebra.ι ℂ x)) =
      EnvelopingCoaction.algebraMap Q.adjoint hQ (UniversalEnvelopingAlgebra.ι ℂ x)
    rw [EnvelopingCoaction.algebraMap_ι, EnvelopingCoaction.algebraMap_ι,
      LinearMap.congr_fun r.adjoint_eq x]
    exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor g j p).trans
      (LinearMap.rTensor_comp_lTensor g j p).symm) (P.adjoint.coact x)
  exact (DFunLike.congr_fun h u).symm

end CompactRestriction

end ClassicalFPP.AlgebraicPair

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The compact Levi restriction for a theta-stable parabolic is a compact pair restriction. -/
def compactPairRestriction : AlgebraicPair.CompactRestriction P.algebraicPair Q.ambientPair where
  coordinate := Q.restriction
  tangent := Q.compactInclusion
  inclusion_eq := Q.ambient_inclusion
  tangent_eq Y := (Q.compact_differential Y).symm
  adjoint_eq := by
    rw [Q.ambient_adjoint]
    rfl

end ClassicalFPP.ProperThetaStableParabolic

