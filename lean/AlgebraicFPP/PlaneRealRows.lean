import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedSubgroup
import AlgebraicFPP.PlaneFrameColumns

/-! Reality of the diagonal directions in a real orthonormal frame. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

open scoped ComplexConjugate
namespace PairedFrame
variable (P : PairedFrame Q ι)

open RationalComodule PlaneRotation CompactFactor ABPTV
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (J → ℂ))
local notation "A₁" => ℂ ⊗[ℝ] A₀
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ (A₁)

theorem spread_real (he : ∀ i j, conj (P.E i j) = P.E i j)
    (ht : ∀ i j, conj (P.T i j) = P.T i j)
    (M : Matrix ι ι ℂ) (i j : J) :
    conj (P.spread M i j) = P.spread (M.map (starRingEnd ℂ)) i j := by
  simp only [spread,Matrix.add_apply,Matrix.mul_apply,transpose_apply,Matrix.map_apply,
    map_add,map_sum,map_mul,he,ht]

end PairedFrame

namespace PairedLines.Signed
open RationalComodule PlaneRotation
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (J → ℂ))
    {R : PairedLines ι J} (S : Signed R Q 1)
theorem paired_real
    (hr : ∀ D i j, deriv c ((CoordinateConjugation.complexification A₀).tangent D) i j =
      conj (deriv c D i j)) :
    ∀ D ∈ S.pair.paired c,
      (CoordinateConjugation.complexification A₀).tangent D ∈ S.pair.paired c := by
  have he : ∀ i j, conj (S.pair.E i j) = S.pair.E i j := by
    simp [pair,cols,apply_ite]
  have ht : ∀ i j, conj (S.pair.T i j) = S.pair.T i j := by
    simp [pair,cols,apply_ite]
  rintro D ⟨M,hM,e⟩
  refine ⟨M.map (starRingEnd ℂ),?_,?_⟩
  · change Mᵀ.map (starRingEnd ℂ) = _
    rw [hM]
    ext i j
    simp
  ext i j
  rw [hr,e,S.pair.spread_real he ht]

#print axioms paired_real
end PairedLines.Signed
end ClassicalFPP.OrdinaryGrading
