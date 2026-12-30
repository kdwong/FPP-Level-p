import ClassicalFPP.PairCompactLocalUnit
import ClassicalFPP.PairTensorCoherence

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
universe u
variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- The existence of a common compact local identity is invariant under pair isomorphisms. -/
theorem hasCommonCompactUnit_of_iso {X Y : Representations.{u} P} (e : X ≅ Y)
    (hX : HasCommonCompactUnit D hD hDfin hP X) :
    HasCommonCompactUnit D hD hDfin hP Y := by
  obtain ⟨s, hs⟩ := hX
  refine ⟨s, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_of_epi e.hom y
  exact (action_intertwines D hD hDfin hP X (linearMap e.hom)
    (morphism_intertwines e.hom) _ x).symm.trans (congrArg (linearMap e.hom) (hs x))

variable (hC : AlgebraicPointsSeparate C) (T U : Representations.{u} P)
  [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V] (W : ModuleCat.{u} ℂ)

/-- Finite tensor products with an arbitrary trivial coefficient have a common compact identity. -/
theorem hasCommonCompactUnit_trivialTensor_tensor :
    HasCommonCompactUnit D hD hDfin hP
      ((tensorRight U hC).obj ((tensorRight T hC).obj (trivialCoefficients P W))) := by
  let V := tensorProduct T U hC
  let _ : FiniteDimensional ℂ V.V := inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
  exact hasCommonCompactUnit_of_iso D hD hDfin hP
    (tensorAssocIso hC (trivialCoefficients P W) T U).symm
    (hasCommonCompactUnit_trivialTensor D hD hDfin hP hC V W
      (hasCommonCompactUnit_of_finiteDimensional D hD hDfin hP V))

end ClassicalFPP.PairHecke
