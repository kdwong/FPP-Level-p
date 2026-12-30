import ClassicalFPP.SectionEightGradedZeroUnitary
import ClassicalFPP.SectionEightDeterminantAdmissible
import AlgebraicFPP.Symplectic.LocalDecomposition

/-! Complete reducibility at zero continuous parameter for the full determinant series. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
namespace StarCoordinates
open RationalComodule Langlands.HarishChandra CategoryTheory DualTraceFamilies
open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  {z : Fin n → ℝ} (T : DiagonalChamber C z) (hδ : δ ≤ 1)

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "H" => C.splitElement hd
local notation "L" => C.defining

open ABPTV OrdinaryGrading Langlands.LinearAlgebraicGroups
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u₀" => rationalStabilizerRestriction P.adjoint H
local notation "L₀" => splitLevi P H
local notation "h₁" => C.real_splitElement hd hr
local notation "h₂" => C.splitElement_theta hd
local notation "N" => splitInduction P H K hP h₁ h₂
local notation "Q" => OrdinaryInduction.NormalizedData.parabolicData (N)
local notation "p₀" => (fun a : (B) →ₐ[ℂ] ℂ ↦ a)
local notation "A₁" => ℂ ⊗[ℝ] A
variable {μ : CompactType A} {t : ℤ} {x : Fin (r+1) → ℝ}
  {S : Representations.{0} P.pairCoordinates}

include T hδ in
/-- The full determinant series has a positive invariant form at
zero exponent, including either genuine character on the cover. -/
theorem determinant_zero_unitary
    (hS : C.IsDeterminantSeries hd K hP hr t 0 μ S) :
    S.IsUnitarizable (P.pairCoordinatesConjugation hP) := by
  letI := splitLeviPresentation P H K hP h₁
  let p : Representations.{0} P.pairCoordinates → Prop :=
    fun Z ↦ Z.IsUnitarizable (P.pairCoordinatesConjugation hP)
  exact Exists.elim hS fun γ h ↦ Exists.elim h fun χ h ↦
    Exists.elim h fun _ h ↦ Exists.elim h fun η a ↦
      Eq.mpr (congrArg p a.1)
        (T.graded_zero_unitary (N) hd hδ (parabolic P H K hP h₁ h₂)
          K hP hr γ χ ((t:ℂ)/2) η a.2.2.2.2.1 a.2.2.2.2.2)

include T hδ in
theorem determinant_zero_semisimple
    (hS : C.IsDeterminantSeries hd K hP hr t 0 μ S) : S.LocallyFiniteSum := by
  refine Representations.locallyFiniteSum_of_unitary K.algebraicPoints
    (C.determinant_zero_unitary hd T hδ K hP hr hS) ?_
  intro U _ _ _ c
  exact finite_hom_finite_source S.coaction
    (C.determinant_series_admissible hd T hδ K hP hr hS) U c

end StarCoordinates

end ClassicalFPP.SectionEight
