import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryConjugateAction
import AlgebraicFPP.AdjointReal
import AlgebraicFPP.SpecialUnitaryExtension

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV.ScalarCircle

open Langlands.LinearAlgebraicGroups SectionSix SectionNine MatrixRealization
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (K : CompactRealization A₀)
  {p q : ℕ} [NeZero (p+q)]
  (M : MatrixRealization (ℂ ⊗[ℝ] g₀) (Fin (p+q)))
  (ρ : Representation ℂ (Points (ℂ ⊗[ℝ] A₀)) (Fin (p+q) → ℂ))
  (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
local notation "R" => compactUnitaryMatrixPresentation p q
local notation "F" => ambient P K.linearlyReductive
local notation "T" => ambientPresentation P K.linearlyReductive
local notation "I" => Fin (p+q)

/-- On the special unitary Lie algebra, a unitary defining action
preserving the two summands has real adjoint action. -/
theorem real_adjoint_of_columns
    (hM : ∀ x, M.φ (complexificationConjugation g₀ x) =
      -(unitarySignatureMatrix p q * (M.φ x).conjTranspose * unitarySignatureMatrix p q))
    (hρ : IsGKModule (F) ρ (columns M.φ))
    (hi : ∀ X, (∃ k, ρ k = X) ↔ (∃ b : UnitaryCompactMatrixGroup p q,
      unitaryBlockDiagonal b.1.val b.2.val = arrayOf X) ∧ LinearMap.det X = 1)
    (hu : ∀ k, arrayOf (ρ (realPointsIn (T).pointsEquiv k)) ∈
      unitary (Matrix I I ℂ)) :
    P.AdjointDefinedOverReal := by
  apply (K.adjoint_real_iff (P := P)).mpr
  intro k x
  let t := realPointsIn (T).pointsEquiv (K.point k)
  have ht : (T).point t = (K.complexPoints k).ofConv := by
    change ((T).pointsEquiv ((T).pointsEquiv.symm (K.complexPoints k))).ofConv = _
    rw [MulEquiv.apply_symm_apply]
  have hb (y : (T).K) : arrayOf (ρ y) ∈ UnitarySection.compact (UnitarySection.row p q) := by
    obtain ⟨b,hb⟩ := ((hi _).mp ⟨y,rfl⟩).1
    exact (UnitarySection.compact_iff _).mpr ⟨_,_,hb.symm⟩
  have he (y) : atPoint (K.complexPoints k).ofConv P.adjoint y = (F).adjoint t y := by
    rw [← ht]
    exact LinearMap.congr_fun ((T).adjoint t) y
  rw [he,he]
  apply M.injective
  exact CompactFactor.specialUnitary_conjugate (p := p) (q := q) hρ hb t (hu (K.point k))
    (complexificationConjugation g₀) hM x

end ABPTV.ScalarCircle
end ClassicalFPP
