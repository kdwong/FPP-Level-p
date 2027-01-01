import SharedGK.Modules.Basic
import AlgebraicFPP.RealTwoCoordinates

/-! The specialization of Vogan's correspondence to the full real
group of degree two, with positive scalars removed. The alternate
description by two real characters retains both determinant parities. -/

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


variable (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (C : TypeBD.Matrices D 1 false) (hr : P.AdjointDefinedOverReal)

/-- The shifted infinitesimal character and the full correspondent in
the two-character case. An arbitrary real central translate is immaterial. -/
def Lines (T : OrthogonalTypes (ambientPresentation P ha) (tangent D) 2)
    (X : HC.{0} (ambient P ha)) {μ : Fin 2 → ℕ} (hm : Admissible 2 μ) : Prop :=
  ∃ (u : Fin (2 - column μ 2) → ℝ) (ξ : Module.Dual ℂ C.fullCartan.h),
    HasInfinitesimalCharacter X.obj.lieAction (C.fullCartan.centralCharacter ξ) ∧
    C.HasSpectrum (by decide : 2 = 2*1 + false.toNat) hm u ξ ∧
    ∃ Y : FullLevi, Y.Factors (ambientPresentation P ha) X (T.label μ) (P.pairCoordinatesConjugation hr)
      (realDegrees μ) realKind u (fun k θ ↦ θ = T.label (orthogonalSmall μ k))

/-- Vogan, Proposition 5.17, (5.18)–(5.23), Theorems 6.18(b), 6.19
and Proposition 10.2(b), restricted to the two-dimensional real group.
The orthogonal character and tensor conventions are those of Okada, §3.
In the discrete case the only Levi factor is the complex multiplicative
group. Its angular character is basic in the sense of Definition 3.7. -/
def Correspondence : Prop :=
  ∀ {g A : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing A] [HopfAlgebra ℝ A]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (P : CartanPair A g) (K : CompactRealization A)
    (hr : P.AdjointDefinedOverReal) (D : CompactWeightData P) (C : TypeBD.Matrices D 1 false)
    (d : Defining A), Coordinates K.linearlyReductive C d hr →
    let ha := K.linearlyReductive
    letI := ambientPresentation P ha
    ∃ T : OrthogonalTypes (ambientPresentation P ha) (tangent D) 2,
      Labels ha d T ∧
      ∀ (X : HC.{0} (ambient P ha)), Simple X →
      (∃ B : (inCoordinates (ambientPresentation P ha) X).InvariantHermitianForm
        (P.pairCoordinatesConjugation hr), B.toForm.Nondegenerate) →
      ∀ η : C.fullCartan.DominantRealParameter,
      HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter →
      ∀ (μ : Fin 2 → ℕ) (hm : Admissible 2 μ), Lowest ha T X μ →
        (circleDegree μ < 2 → Lines ha C hr T X hm) ∧
        (2 ≤ circleDegree μ → PlaneInduction ha X (circleDegree μ))

end RealTwo
end ClassicalFPP.ABPTV
