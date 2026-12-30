import SharedGK.Modules.Basic
import AlgebraicFPP.LeviFactorWeights
import AlgebraicFPP.LeviHighest

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree.CompactFactors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]


variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    {P : CartanPair A₀ g₀} {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} (C : BottomLayerCartan D Q)

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) (hf : Function.Injective f)

/-- A compact type of a quotient, regarded as a type of the compact
Levi by pullback. -/
def projectedLeviType (δ : CompactType A) : LeviCompactType B where
  dim := δ.dim
  action := corestrictRationalComodule f.toCoalgHom δ.action
  simple := by
    letI := δ.action
    letI := corestrictRationalComodule f.toCoalgHom δ.action
    let E := corestrictSubcomoduleOrderIso f.toCoalgHom hf δ.action
    refine ⟨δ.simple.1,fun S ↦ ?_⟩
    rcases δ.simple.2 (E.symm S) with h | h
    · exact .inl ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_bot))
    · exact .inr ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_top))

include hf in
theorem highestAlong_iff (δ : CompactType A) (ξ : C.Weight) :
    HighestAlong C (coordinateTangentMap f) δ ξ ↔
      C.IsLeviHighestWeight (projectedLeviType f hf δ) ξ := by
  have he (T) (v : Fin δ.dim → ℂ) :
      tangent (projectedLeviType f hf δ).action T v =
        tangent δ.action (coordinateTangentMap f T) v :=
    transportedRationalCoaction_tangent δ.action f T v
  constructor
  · rintro ⟨v,hv,hw,hp⟩
    exact ⟨v,hv,fun T ↦ (he _ v).trans (hw T),fun Y h ↦ (he _ v).trans (hp Y h)⟩
  · rintro ⟨v,hv,hw,hp⟩
    exact ⟨v,hv,fun T ↦ (he _ v).symm.trans (hw T),fun Y h ↦ (he _ v).symm.trans (hp Y h)⟩

include hf in
theorem exists_highestAlong (δ : CompactType A) :
    ∃ ξ : C.Weight, HighestAlong C (coordinateTangentMap f) δ ξ := by
  obtain ⟨ξ,hξ⟩ := C.exists_leviHighestWeight (projectedLeviType f hf δ)
  exact ⟨ξ,(highestAlong_iff C f hf δ ξ).mpr hξ⟩

end ClassicalFPP.SectionThree.CompactFactors
