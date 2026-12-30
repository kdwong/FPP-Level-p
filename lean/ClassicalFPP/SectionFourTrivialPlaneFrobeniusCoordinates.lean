import ClassicalFPP.SectionFourTrivialOrthogonalPlaneLaurentModes
import ClassicalFPP.SectionFourLemma47PlanePointSeparation
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.SectionFourTrivialLaurentCircleInvariant
import ClassicalFPP.RationalComoduleProduct

noncomputable section

open WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra

/-- The compact Cartan and the reflection characterize algebraic
orthogonal-plane equivariance for the original pair. -/
theorem planeColinear_of_cartan_and_reflection
    {S D : Representations planeRationalPair} (f : S.V →ₗ[ℂ] D.V)
    (hH : ∀ v, f (S.action planeH v) = D.action planeH (f v))
    (hR : ∀ v, f (atPoint planeOrthogonalReflectionPoint S.coaction v) =
      atPoint planeOrthogonalReflectionPoint D.coaction (f v)) :
    (f.rTensor O).comp S.coact = D.coact.comp f := by
  apply colinear_of_algebraicPoints planeOrthogonalAlgebraicPointsSeparate
  have hweight (q : ℤ) :
      planeTorusWeightSpace S.coaction q ≤ (planeTorusWeightSpace D.coaction q).comap f := by
    rw [planeTorusWeightSpace_eq_eigenspace S, planeTorusWeightSpace_eq_eigenspace D]
    intro v hv
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff] at *
    rw [← hH, hv, map_smul]
  have hdiag (z : ℂˣ) (v : S.V) :
      f (atPoint (planeOrthogonalDiagonalPoint z) S.coaction v) =
        atPoint (planeOrthogonalDiagonalPoint z) D.coaction (f v) := by
    let F := f.comp (atPoint (planeOrthogonalDiagonalPoint z) S.coaction) -
      (atPoint (planeOrthogonalDiagonalPoint z) D.coaction).comp f
    have hF : F.ker = ⊤ := by
      apply top_unique
      rw [← planeTorusWeightSpace_span S.coaction]
      apply iSup_le
      intro q u hu
      have hfu : f u ∈ planeTorusWeightSpace D.coaction q := hweight q hu
      change f (atPoint (planeOrthogonalDiagonalPoint z) S.coaction u) -
        atPoint (planeOrthogonalDiagonalPoint z) D.coaction (f u) = 0
      rw [hu z, hfu z, map_smul, sub_self]
    exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.ker_eq_top.mp hF) v)
  intro p v
  obtain ⟨z, rfl | rfl⟩ := planeOrthogonalPoint_diagonal_or_reflected p
  · exact hdiag z v
  · rw [atPoint_convMul, atPoint_convMul, hdiag, hR]

private theorem planeTorus_contract {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ O M) (u : M) :
    LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
        ((corestrictRationalComodule planeTorusCoordinate.toCoalgHom c).coact u) =
      (letI := c; lieAction M
        (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0)) u) := by
  change LinearMap.tensorComponent (diagonalLaurentExponent (0 : Fin 1))
      (TensorProduct.map LinearMap.id planeTorusCoordinate.toCoalgHom.toLinearMap (c.coact u)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← diagonalLaurentTangent_functional,
    ← coordinateTangentMap_functional]
  rfl

private theorem planeTorus_at_weight {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : TauCeti.Comodule ℂ O M) (u : M) (z : ℂˣ) (β : Fin 1 → ℤ)
    (hu : (corestrictRationalComodule planeTorusCoordinate.toCoalgHom c).coact u =
      u ⊗ₜ[ℂ] diagonalLaurentMonomial β) :
    atPoint (planeOrthogonalDiagonalPoint z) c u =
      (diagonalLaurentEvaluation 1 (fun _ ↦ z) (diagonalLaurentMonomial β)) • u := by
  rw [← planeTorusCoordinate_evaluation, ← pairCoordinate_corestrict_atPoint]
  change LinearMap.tensorComponent (diagonalLaurentEvaluation 1 (fun _ ↦ z)).toLinearMap _ = _
  rw [hu, LinearMap.tensorComponent_tmul]
  rfl

/-- The derivative of a rational circle action determines equivariance
on every rational vector, including in an infinite-dimensional
inducing coefficient. -/
theorem planeColinear_of_tangent_and_reflection
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ O V) (d : TauCeti.Comodule ℂ O W)
    (f : V →ₗ[ℂ] W)
    (hT : ∀ v, (letI := d; lieAction W
      (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0)) (f v)) =
        f (letI := c; lieAction V
          (coordinateTangentMap planeTorusCoordinate (diagonalLaurentTangent 0)) v))
    (hR : ∀ v, f (atPoint planeOrthogonalReflectionPoint c v) =
      atPoint planeOrthogonalReflectionPoint d (f v)) :
    (f.rTensor O).comp c.coact = d.coact.comp f := by
  let c' := corestrictRationalComodule planeTorusCoordinate.toCoalgHom c
  let d' := corestrictRationalComodule planeTorusCoordinate.toCoalgHom d
  let L := diagonalLaurentExponent (0 : Fin 1)
  have hdiag (z : ℂˣ) : f.comp (atPoint (planeOrthogonalDiagonalPoint z) c) =
      (atPoint (planeOrthogonalDiagonalPoint z) d).comp f := by
    let F := f.comp (atPoint (planeOrthogonalDiagonalPoint z) c) -
      (atPoint (planeOrthogonalDiagonalPoint z) d).comp f
    by_contra h
    have hF : F ≠ 0 := fun hz ↦ h (sub_eq_zero.mp hz)
    obtain ⟨β,u,hu,he⟩ := diagonalLaurent_detects_weight c' F hF
    have hβ : d'.coact (f u) = f u ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
      apply diagonalLaurent_coact_of_eigen
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change LinearMap.tensorComponent L (d'.coact (f u)) = _
      rw [planeTorus_contract d, hT, ← planeTorus_contract c]
      change f (LinearMap.tensorComponent L (c'.coact u)) = _
      rw [he, LinearMap.tensorComponent_tmul,diagonalLaurentExponent_monomial,map_smul]
    apply hu
    change f (atPoint (planeOrthogonalDiagonalPoint z) c u) -
      atPoint (planeOrthogonalDiagonalPoint z) d (f u) = 0
    rw [planeTorus_at_weight c u z β he, planeTorus_at_weight d (f u) z β hβ,
      map_smul, sub_self]
  apply colinear_of_algebraicPoints planeOrthogonalAlgebraicPointsSeparate
  intro p v
  obtain ⟨z,rfl | rfl⟩ := planeOrthogonalPoint_diagonal_or_reflected p
  · exact DFunLike.congr_fun (hdiag z) v
  · rw [atPoint_convMul, atPoint_convMul]
    have hz (w : V) : f (atPoint (planeOrthogonalDiagonalPoint z) c w) =
        atPoint (planeOrthogonalDiagonalPoint z) d (f w) :=
      LinearMap.congr_fun (hdiag z) w
    change f (atPoint (planeOrthogonalDiagonalPoint z) c
      (atPoint planeOrthogonalReflectionPoint c v)) = _
    rw [hz, hR]

end ClassicalFPP.SectionFour.RealPlane
