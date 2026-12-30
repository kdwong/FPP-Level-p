import ClassicalFPP.SectionEightDeterminantSeries
import ClassicalFPP.SectionEightOrdinaryInfinitesimal
import ClassicalFPP.SectionEightInvariantExtension
import AlgebraicFPP.OccurrenceCharacterIso

/-! Uniqueness of the simple module containing the compact determinant type. -/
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

include hδ in
/-- The compact determinant type and the infinitesimal character
determine at most one simple module. -/
theorem determinant_identification (hS : C.IsDeterminantSeries hd K hP hr t x μ S)
    {M J : HC.{0} R.pair} (hM : Simple M) (hJ : Simple J)
    (hm : μ.Occurs (inCoordinates R M).coaction)
    (hj : μ.Occurs (inCoordinates R J).coaction)
    (hχM : HasInfinitesimalCharacter M.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)))
    (hχJ : HasInfinitesimalCharacter J.obj.lieAction
      (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x))) :
    Nonempty (M ≅ J) := by
  obtain ⟨_,_,b,η,_,_,_,hb,_,_⟩ := hS
  have he (k : R.K) v : b (R.action μ.action k v) = R.point k (η : A₁) * b v := by
    rw [R.action_apply,hb]
  exact iso_of_occurring_character b η he K.linearlyReductive
    (cartan_character_reduction P η (C.invariant_extension hd T hδ) K.linearlyReductive)
    hM hJ hχM hχJ hm hj

end StarCoordinates

end ClassicalFPP.SectionEight
