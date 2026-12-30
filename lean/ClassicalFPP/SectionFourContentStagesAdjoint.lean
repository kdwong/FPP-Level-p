import ClassicalFPP.SectionFourContentStagesParabolic
import ClassicalFPP.SectionFourOriginalLeviCenterFixed
import ClassicalFPP.SectionFourOriginalContentParabolic

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem inheritedAdjointDifferential {B g h : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates B g) (Q : GKCoordinates B h) (j : h →ₗ⁅ℂ⁆ g)
    (hj : Function.Injective j) (hi : j.comp Q.inclusion = P.inclusion)
    (hc : (j.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hd : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (P.adjoint.coact x) =
      ⁅P.inclusion D, x⁆) (D : AlgebraicGroupLieAlgebra ℂ B) (x : h) :
    LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) = ⁅Q.inclusion D, x⁆ := by
  apply hj
  letI := P.adjoint
  letI := Q.adjoint
  let f : TauCeti.Comodule.Hom ℂ B h g := ⟨j.toLinearMap, hc⟩
  have he := differential_natural D f x
  have hr : j ⁅Q.inclusion D, x⁆ = ⁅P.inclusion D, j x⁆ :=
    (j.map_lie _ _).trans (congrArg (fun y ↦ ⁅y, j x⁆) (DFunLike.congr_fun hi D))
  exact he.symm.trans ((hd D (j x)).trans hr.symm)

variable (n : ℕ) (c : Fin n → ℝ) (F : ℝ → ℝ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "L" => originalGradedLevi n (F ∘ c)
local notation "S" => contentStagesParabolicLie n c F
local notation "A" => contentStagesAmbientPair n c (F ∘ c) (fun i j hij ↦ congrArg F hij)
local notation "Q" => contentStagesParabolicPair n c F

theorem contentStagesAmbient_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : L) :
    LinearMap.tensorComponent (tangentFunctional B D) ((A).adjoint.coact x) =
      ⁅(A).inclusion D, x⁆ :=
  inheritedAdjointDifferential (originalCompactLeviAmbientPair n c) (A) (L).incl
    Subtype.val_injective (contentStagesAmbient_inclusion n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij))
    (contentStagesAmbient_adjoint n c (F ∘ c) (fun i j hij ↦ congrArg F hij))
    (ABPTV.compactRestriction_differential («P» := originalSymplecticCartanPair n)
        (originalCompactLeviRestriction n c))
    D x

theorem contentStagesParabolic_preservesBracket : EnvelopingCoaction.PreservesBracket (Q).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (contentStagesAmbient_preservesBracket n c (F ∘ c) (fun i j hij ↦ congrArg F hij))
    (S).incl Subtype.val_injective (contentStagesParabolicPair_adjoint n c F)

theorem contentStagesParabolic_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : S) :
    LinearMap.tensorComponent (tangentFunctional B D) ((Q).adjoint.coact x) =
      ⁅(Q).inclusion D, x⁆ :=
  inheritedAdjointDifferential (A) (Q) (S).incl Subtype.val_injective
    (contentStagesParabolicPair_inclusion n c F) (contentStagesParabolicPair_adjoint n c F)
    (contentStagesAmbient_adjoint_differential n c F) D x

theorem contentStagesLeviProjection_inclusion :
    (contentStagesLeviProjection n c F).comp (Q).inclusion =
      (originalGradedLeviPair n c).inclusion := by
  apply LieHom.ext
  intro D
  have he : contentStagesParabolicLieMap n c F ((Q).inclusion D) =
      LieSubalgebra.inclusion (originalGradedLevi_le_parabolic n c)
        ((originalGradedLeviPair n c).inclusion D) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (contentStagesAmbient_inclusion n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij)) D
  change originalGradedLeviProjection n c
    (contentStagesParabolicLieMap n c F ((Q).inclusion D)) = _
  rw [he]
  exact originalGradedLeviProjection_levis n c _

/-- The actual relative Levi projection is rational for the original
fine compact group. -/
theorem contentStagesLeviProjection_rational (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) :
    ((contentStagesLeviProjection n (signedContent μ) F).toLinearMap.rTensor
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ))).comp
      (contentStagesParabolicPair n (signedContent μ) F).adjoint.coact =
      (originalGradedLeviPair n (signedContent μ)).adjoint.coact.comp
        (contentStagesLeviProjection n (signedContent μ) F).toLinearMap := by
  letI := (contentStagesParabolicPair n (signedContent μ) F).adjoint
  letI := (originalGradedParabolicPair n (signedContent μ)).adjoint
  letI := (originalGradedLeviPair n (signedContent μ)).adjoint
  let f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ))
      (contentStagesParabolicLie n (signedContent μ) F) (originalGradedParabolic n (signedContent μ)) :=
    ⟨(contentStagesParabolicLieMap n (signedContent μ) F).toLinearMap,
      contentStagesParabolicLieMap_rational n (signedContent μ) F⟩
  let g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ))
      (originalGradedParabolic n (signedContent μ)) (originalGradedLevi n (signedContent μ)) :=
    ⟨(originalGradedLeviProjection n (signedContent μ)).toLinearMap,
      (originalContentParabolic n μ hμ hc).projection_rational⟩
  exact (g.comp f).map_coact

end ClassicalFPP.SectionFour
