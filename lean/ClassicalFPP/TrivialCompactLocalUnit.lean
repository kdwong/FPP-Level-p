import ClassicalFPP.PairCompactLocalUnit

noncomputable section
open CategoryTheory ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke
universe u
variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- A compact local identity fixes every vector in an arbitrary trivial coefficient module. -/
theorem hasCommonCompactUnit_trivial (W : ModuleCat.{u} ℂ) :
    HasCommonCompactUnit D hD hDfin hP (trivialCoefficients P W) := by
  let K := ModuleCat.of ℂ (ULift.{u} ℂ)
  let L := trivialCoefficients P K
  letI : FiniteDimensional ℂ L.V := inferInstanceAs (FiniteDimensional ℂ (ULift.{u} ℂ))
  obtain ⟨s, hs⟩ := hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP L
  refine ⟨s, fun w ↦ ?_⟩
  let f : K ⟶ W := ModuleCat.ofHom
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight w).comp ULift.moduleEquiv.toLinearMap)
  let j := (trivialCoefficientsFunctor P).map f
  let t : L.V := ULift.up (1 : ℂ)
  have hj : linearMap j t = w := one_smul ℂ w
  have he := (action_intertwines D hD hDfin hP L (linearMap j)
    (morphism_intertwines j) _ t).symm.trans (congrArg (linearMap j) (hs t))
  exact (congrArg (action D hD hDfin hP (trivialCoefficients P W)
    (tensorQuotient D hD hDfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD s))) hj).symm.trans
      (he.trans hj)

end ClassicalFPP.PairHecke
