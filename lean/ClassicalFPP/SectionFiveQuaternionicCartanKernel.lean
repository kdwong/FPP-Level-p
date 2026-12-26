import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.DiagonalLaurentPointRestriction
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalTangent

/-! Stability under the actual compact Cartan follows from the original torus points. -/

noncomputable section
open LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- A kernel preserved by the original compact torus points is preserved
by every prescribed diagonal Cartan operator. -/
theorem quaternionicCompact_cartan_kernel_stable
    (r : ℕ) {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V)
    (f : V →ₗ[ℂ] W)
    (hpoint : ∀ z : Fin r → ℂˣ, ∀ u : V, f u = 0 →
      f (atPoint (quaternionicCompactDiagonalPoint r z) c u) = 0)
    (i : Fin r) (u : V) (hu : f u = 0) :
    f (quaternionicCompactMatrixAction r c (minusculeDiagonal (Pi.single i 1)).val u) = 0 := by
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r
  let T := DiagonalLaurentCoordinate (Fin r)
  let φ := quaternionicCompactDiagonalCoordinate r
  let d := corestrictRationalComodule φ.toCoalgHom c
  letI := d
  let S := subcomoduleOfSeparatingPoints (diagonalLaurentEvaluation r)
    (diagonalLaurentEvaluation_separating r) d f.ker (fun z w hw ↦ by
      change f (atPoint (diagonalLaurentEvaluation r z) d w) = 0
      rw [pairCoordinate_corestrict_atPoint]
      exact hpoint z w hw)
  letI := S.instComodule
  let v : S := ⟨u, hu⟩
  have hh : lieAction V (diagonalLaurentTangent i) u =
      (lieAction S (diagonalLaurentTangent i) v).val :=
    differential_natural (diagonalLaurentTangent i) S.subtype v
  have hz : f (lieAction V (diagonalLaurentTangent i) u) = 0 := by
    rw [hh]
    exact (lieAction S (diagonalLaurentTangent i) v).property
  have hD : (quaternionicCompactDefiningLieEquiv r).symm
      (minusculeDiagonal (Pi.single i 1)).val =
      coordinateTangentMap φ (diagonalLaurentTangent i) := by
    exact (congrArg (quaternionicCompactDefiningLieEquiv r).symm
      (quaternionicCompactDiagonalCoordinate_tangent r i)).symm.trans
        ((quaternionicCompactDefiningLieEquiv r).symm_apply_apply
          (coordinateTangentMap φ (diagonalLaurentTangent i)))
  have he : quaternionicCompactMatrixAction r c
      (minusculeDiagonal (Pi.single i 1)).val u =
      lieAction V (diagonalLaurentTangent i) u := by
    change LinearMap.tensorComponent
        (tangentFunctional B ((quaternionicCompactDefiningLieEquiv r).symm
          (minusculeDiagonal (Pi.single i 1)).val)) (c.coact u) =
      LinearMap.tensorComponent (tangentFunctional T (diagonalLaurentTangent i)) (d.coact u)
    rw [hD, coordinateTangentMap_functional, diagonalLaurentTangent_functional]
    change LinearMap.tensorComponent ((diagonalLaurentExponent i).comp φ.toCoalgHom.toLinearMap)
        (c.coact u) =
      LinearMap.tensorComponent (diagonalLaurentExponent i)
        (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap (c.coact u))
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  exact (congrArg f he).trans hz

end ClassicalFPP.SectionFive
