import SharedGK.Modules.Basic
import AlgebraicFPP.SphereCompactSpectrum
import AlgebraicFPP.SphereFrame
import AlgebraicFPP.CompactRealization
import ClassicalFPP.GoodRangeUnitaryReflection

/-! A common compact Casimir spectrum for real orthogonal frames. -/

noncomputable section
open Module LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open RationalComodule ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type} [Fintype ι]

theorem omega_eq_compactSum {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (F : OrthogonalFrame ι g) (T : Option ι → Option ι → AlgebraicGroupLieAlgebra ℂ A)
    (ht : ∀ i j, P.inclusion (T i j) = F.J i j)
    (X : Representations.{0} P) :
    letI := X.coaction
    (F.map X.action).actions.omega = compactSum T X.V := by
  letI := X.coaction
  have he (i j : Option ι) : X.action (F.J i j) = lieAction X.V (T i j) := by
    rw [← ht, X.differential]
    rfl
  rw [← OrthogonalFrame.casimir_eq]
  simp only [OrthogonalFrame.casimir,OrthogonalFrame.map,he,compactSum]

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) [P.pairCoordinates.Presentation]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- The exceptional set can be chosen independently of the test module. -/
theorem simultaneous_sphere_weights (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
    (F : OrthogonalFrame ι (ℂ ⊗[ℝ] g))
    (hc : ∀ i j, F.J i j ∈ P.k)
    (hr : ∀ i j, complexificationConjugation g (F.J i j) = F.J i j) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ X : Representations.{0} P.pairCoordinates,
      Weights (F.map X.action).actions.omega D := by
  have he (i j : Option ι) : ∃ D, P.inclusion D = F.J i j := by
    change F.J i j ∈ P.inclusion.range
    rw [P.range_eq_fixed]
    exact hc i j
  choose T ht using he
  let γ := CoordinateConjugation.complexification A
  have hT (i j : Option ι) : γ.tangent (T i j) = T i j := by
    apply P.injective_inclusion
    refine ((P.pairCoordinatesConjugation hP).inclusion _).symm.trans ?_
    change complexificationConjugation g (P.inclusion (T i j)) = P.inclusion (T i j)
    rw [ht,hr]
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  refine ⟨eigenvalues (compactSum T (ℂ ⊗[ℝ] A)),eigenvalues_countable _,fun X ↦ ?_⟩
  letI := X.coaction
  rw [omega_eq_compactSum F T ht X]
  exact compactSum_weights (V := X.V) T γ K.complexPoints K.separating K.regular
    (fun k ↦ complexificationConjugation_fixed_realPoint (K.point k).ofConv) hT

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
