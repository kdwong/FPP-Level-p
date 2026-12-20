import ClassicalFPP.SectionFourCentralCompactDifferential
import ClassicalFPP.SectionFourCentralExteriorEmbedding
import ClassicalFPP.SectionFourOriginalTangentIntertwiner
import ClassicalFPP.RationalConnectedIntertwiners

/-! The original rational compact type embeds in the actual central exterior power. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

@[implicit_reducible] def centralNativeCompactExterior (n k : ℕ) :
    RationalRepresentation (compactSymplecticCoordinateAlgebra n) (⋀[ℂ]^k (Fin n → ℂ)) :=
  exteriorPowerComodule (centralNativeCompactDefining n) k

theorem centralNativeCompactExterior_matrixAction (n k : ℕ) :
    originalCompactMatrixAction n (centralNativeCompactExterior n k) = centralExteriorMatrixAction n k := by
  apply LieHom.ext
  intro Y
  apply LinearMap.ext
  intro v
  let t := originalCompactTangentEquiv n ((originalNativeCompactLieEquiv n).symm Y)
  change (letI := centralNativeCompactExterior n k;
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) t)) v =
    exteriorAction Y.toLin' k v
  have h := congrArg (fun ρ ↦ ρ Y) (centralNativeCompactDefining_matrixAction n)
  change (letI := centralNativeCompactDefining n;
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) t)) = Y.toLin' at h
  have he := LinearMap.congr_fun
    (differential_exteriorPower (centralNativeCompactDefining n) t k) v
  change (letI := centralNativeCompactExterior n k;
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) t)) v =
    exteriorAction (letI := centralNativeCompactDefining n;
      coactComponent (tangentFunctional (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) t)) k v at he
  rw [h] at he
  exact he

/-- This is a morphism of the original rational compact representations,
with no additional equivariance or realization assumption. -/
theorem original_compact_exterior_highest_rational_embedding {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    letI := δ.action
    letI := centralNativeCompactExterior (n + 1) k
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1))
      (Fin δ.dim → ℂ) (⋀[ℂ]^k (Fin (n + 1) → ℂ)),
      Function.Injective f ∧ ∃ v, v ≠ 0 ∧ f v = centralExteriorHighestVector hk := by
  letI := δ.action
  letI := centralNativeCompactExterior (n + 1) k
  obtain ⟨f, hf, hv, hmatrix⟩ := original_compact_exterior_highest_embedding hk δ hδ
  have ht := (originalMatrix_intertwines_iff_tangent δ.action
    (centralNativeCompactExterior (n + 1) k) f).mp (by
      intro Y v
      rw [centralNativeCompactExterior_matrixAction]
      exact hmatrix Y v)
  let A := ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_surjective (originalCompactTangentEquiv (n + 1)).toLinearMap
      (originalCompactTangentEquiv (n + 1)).surjective
  exact ⟨⟨f, RationalComodule.colinear_of_lieIntertwining_of_connected
    (compactCoordinateAlgebraicPointsSeparate (n + 1))
    (compactOriginalCoordinate_connected (n + 1)) f ht⟩, hf, hv⟩

theorem original_compact_exterior_rational_embedding {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1)
        (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ)))) :
    letI := δ.action
    letI := centralNativeCompactExterior (n + 1) k
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1))
      (Fin δ.dim → ℂ) (⋀[ℂ]^k (Fin (n + 1) → ℂ)), Function.Injective f := by
  obtain ⟨f, hf, _⟩ := original_compact_exterior_highest_rational_embedding hk δ hδ
  exact ⟨f, hf⟩

end ClassicalFPP.SectionFour
