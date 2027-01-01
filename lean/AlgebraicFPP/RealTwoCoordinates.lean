import SharedGK.Modules.Basic
import AlgebraicFPP.RealTwoInduction
import AlgebraicFPP.VoganRealLines

/-! The real group of degree two, modulo its positive scalar matrices.
In the isotropic basis the compact group consists of the diagonal
torus and its translate by the interchange of the two basis vectors. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine

open Matrix SectionSix SectionNine.TypeBD Rows TypeC TypeBD.Matrices

namespace RealTwo

variable {g A : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing A] [HopfAlgebra ℝ A]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
  {D : CompactWeightData P}

/-- The two isotropic directions, in the indexing of equation (25). -/
abbrev Axis := Fin false.toNat ⊕ Fin 1 ⊕ Fin 1

def rotation (z : ℂˣ) : Matrix Axis Axis ℂ :=
  Matrix.diagonal (Sum.elim 0 (Sum.elim (fun _ ↦ z.val) (fun _ ↦ (z⁻¹).val)))

def reflection (z : ℂˣ) : Matrix Axis Axis ℂ :=
  fun i j ↦ rotation z i (TypeBD.opposite j)

/-- The defining representation in the two isotropic directions. -/
abbrev Defining (A : Type) [CommRing A] [HopfAlgebra ℝ A] :=
  RationalRepresentation A (Axis → ℂ)

variable (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (C : TypeBD.Matrices D 1 false) (d : Defining A)

def matrix (P : CartanPair A g) (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (d : Defining A) (k : (ambientPresentation P ha).K) : Matrix Axis Axis ℂ :=
  LinearMap.toMatrix' ((ambientPresentation P ha).action d k)

/-- Exact orthogonal coordinates, including the component group and
the real structure. No connectedness of the compact group is assumed. -/
structure Coordinates (hr : P.AdjointDefinedOverReal) : Prop where
  real_lie (x i j) : C.phi (complexificationConjugation g x) i j =
    star (C.phi x (TypeBD.opposite i) (TypeBD.opposite j))
  differential : letI := d
                 ∀ x, (C.phi (P.inclusion x)).toLin' = lieAction (Axis → ℂ) x
  faithful : Function.Injective (matrix P ha d)
  image : Set.range (matrix P ha d) = Set.range rotation ∪ Set.range reflection
  real_points (k i j) : matrix P ha d ((ambientPresentation P ha).conjugatedPoint (P.pairCoordinatesConjugation hr) k) i j =
    star (matrix P ha d k (TypeBD.opposite i) (TypeBD.opposite j))
  adjoint (k x) : C.phi ((ambientPresentation P ha).pair.adjoint k x) =
    matrix P ha d k * C.phi x * matrix P ha d (k⁻¹)

/-- The traceless symmetric square in these coordinates. -/
abbrev tangent (D : CompactWeightData P) :=
  letI := P.adjoint
  D.noncompact.instComodule

/-- The absolute rotation degree. Both one-dimensional characters
have degree zero. -/
def circleDegree (μ : Fin 2 → ℕ) := μ 0 - μ 1

/-- Character values of the irreducible orthogonal representations,
with the two extensions at degree zero distinguished by reflection. -/
def Labels (T : OrthogonalTypes (ambientPresentation P ha) (tangent D) 2) : Prop :=
  ∀ μ, Admissible 2 μ → ∀ z : ℂˣ, ∀ k,
    let tr := LinearMap.trace ℂ (Fin (T.label μ).dim → ℂ) ((ambientPresentation P ha).action (T.label μ).action k)
    (matrix P ha d k = rotation z → tr = if circleDegree μ = 0 then 1
      else z.val ^ circleDegree μ + (z⁻¹).val ^ circleDegree μ) ∧
    (matrix P ha d k = reflection z → tr = if circleDegree μ = 0 then (-1 : ℂ) ^ μ 1 else 0)

/-- Minimal absolute circle degree, for the compact group with no roots. -/
def Lowest (T : OrthogonalTypes (ambientPresentation P ha) (tangent D) 2)
    (X : HC.{0} (ambient P ha)) (μ : Fin 2 → ℕ) : Prop :=
  let _ := ambientPresentation P ha
  (T.label μ).Occurs (inCoordinates (ambientPresentation P ha) X).coaction ∧
  ∀ τ, Admissible 2 τ → (T.label τ).Occurs (inCoordinates (ambientPresentation P ha) X).coaction →
    circleDegree μ ≤ circleDegree τ

end RealTwo
end ClassicalFPP.ABPTV
