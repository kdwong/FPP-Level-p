import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalCoordinate
import ClassicalFPP.SectionFourLemma47DiagonalCoordinate
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Original symplectic weights and rational characters of the compact Cartan torus. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "T" => DiagonalLaurentCoordinate (Fin r)
local notation "E" => quaternionicCompactDefiningLieEquiv r
local notation "φ" => quaternionicCompactDiagonalCoordinate r

/-- The differentiated original compact action in symplectic matrix coordinates. -/
def quaternionicCompactMatrixAction (c : RationalRepresentation K V) :
    LieAlgebra.Symplectic.sp (Fin r) ℂ →ₗ[ℂ] Module.End ℂ V :=
  letI := c
  (lieAction V).toLinearMap.comp (E).symm.toLinearMap

/-- An integral differential weight has the corresponding rational torus character. -/
theorem quaternionicCompactDiagonalWeight_coact (c : RationalRepresentation K V)
    (β : Fin r → ℤ) (v : V) (h : ∀ i,
      quaternionicCompactMatrixAction r c (minusculeDiagonal (Pi.single i 1)).val v = (β i : ℂ) • v) :
    (corestrictRationalComodule (φ).toCoalgHom c).coact v =
      v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  apply diagonalLaurent_coact_of_eigen
  intro i
  have hi := h i
  have hD : (E).symm (minusculeDiagonal (Pi.single i 1)).val =
      coordinateTangentMap (φ) (diagonalLaurentTangent i) := by
    rw [← quaternionicCompactDiagonalCoordinate_tangent r i, LieEquiv.symm_apply_apply]
  change LinearMap.tensorComponent
    (tangentFunctional B ((E).symm (minusculeDiagonal (Pi.single i 1)).val)) (c.coact v) = _ at hi
  rw [hD, coordinateTangentMap_functional, diagonalLaurentTangent_functional] at hi
  change LinearMap.tensorComponent (diagonalLaurentExponent i)
    (TensorProduct.map LinearMap.id (φ).toCoalgHom.toLinearMap (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  exact hi

/-- A rational point of the original compact Cartan torus. -/
def quaternionicCompactDiagonalPoint (z : Fin r → ℂˣ) : B →ₐ[ℂ] ℂ :=
  (SectionFour.diagonalLaurentEvaluation r z).comp (φ).toAlgHom

theorem quaternionicCompactDiagonalWeight_atPoint (c : RationalRepresentation K V)
    (β : Fin r → ℤ) (v : V) (h : ∀ i,
      quaternionicCompactMatrixAction r c (minusculeDiagonal (Pi.single i 1)).val v = (β i : ℂ) • v)
    (z : Fin r → ℂˣ) :
    atPoint (quaternionicCompactDiagonalPoint r z) c v =
      (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • v := by
  rw [quaternionicCompactDiagonalPoint, ← pairCoordinate_corestrict_atPoint]
  change LinearMap.tensorComponent (SectionFour.diagonalLaurentEvaluation r z).toLinearMap
    ((corestrictRationalComodule (φ).toCoalgHom c).coact v) = _
  rw [quaternionicCompactDiagonalWeight_coact r c β v h, LinearMap.tensorComponent_tmul]
  exact congrArg (fun a : ℂ ↦ a • v) (SectionFour.diagonalLaurentEvaluation_monomial r z β)

/-- The converse follows from the separation of Laurent monomials proved in Section 4. -/
theorem quaternionicCompactDiagonalWeight_of_atPoint (c : RationalRepresentation K V)
    (β : Fin r → ℤ) (v : V)
    (h : ∀ z : Fin r → ℂˣ, atPoint (quaternionicCompactDiagonalPoint r z) c v =
      (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • v) :
    ∀ i, quaternionicCompactMatrixAction r c (minusculeDiagonal (Pi.single i 1)).val v =
      (β i : ℂ) • v := by
  let d := corestrictRationalComodule (φ).toCoalgHom c
  have hd : d.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    apply diagonalLaurent_coact_of_separating_eigenvalues d
      (fun z : Fin r → ℂˣ ↦ (SectionFour.diagonalLaurentEvaluation r z).toLinearMap)
    · exact SectionFour.diagonalLaurentEvaluation_separates_monomials r
    · intro z
      change atPoint (SectionFour.diagonalLaurentEvaluation r z) d v =
        SectionFour.diagonalLaurentEvaluation r z (diagonalLaurentMonomial β) • v
      rw [pairCoordinate_corestrict_atPoint, SectionFour.diagonalLaurentEvaluation_monomial]
      exact h z
  intro i
  have hD : (E).symm (minusculeDiagonal (Pi.single i 1)).val =
      coordinateTangentMap (φ) (diagonalLaurentTangent i) := by
    rw [← quaternionicCompactDiagonalCoordinate_tangent r i, LieEquiv.symm_apply_apply]
  change LinearMap.tensorComponent
    (tangentFunctional B ((E).symm (minusculeDiagonal (Pi.single i 1)).val)) (c.coact v) = _
  rw [hD, coordinateTangentMap_functional, diagonalLaurentTangent_functional]
  have he : LinearMap.tensorComponent (diagonalLaurentExponent i) (d.coact v) =
      LinearMap.tensorComponent ((diagonalLaurentExponent i).comp (φ).toCoalgHom.toLinearMap)
        (c.coact v) := by
    change LinearMap.tensorComponent (diagonalLaurentExponent i)
      (TensorProduct.map LinearMap.id (φ).toCoalgHom.toLinearMap (c.coact v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rw [← he, hd, LinearMap.tensorComponent_tmul, diagonalLaurentExponent_monomial]

end ClassicalFPP.SectionFive
