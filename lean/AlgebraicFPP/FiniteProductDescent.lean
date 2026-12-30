import SharedGK.Modules.Basic
import AlgebraicFPP.LeftCentralCover
import AlgebraicFPP.ConnectedCentralQuotient
import AlgebraicFPP.CompactQuotientRealization

noncomputable section
open LieAlgebra WithConv Langlands.RealCoveringGroups
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule ABPTV

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]

namespace ABPTV.Inflation
open CategoryTheory Langlands.HarishChandra SectionTen

variable {P : CartanPair A g} (p : Inflation A B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (K : CompactRealization B)

local notation "R" => ambientPresentation P ha
local notation "S" => ambientPresentation (p.upstairs P) K.linearlyReductive

/-- Lemma 10.1 for a connected covering group. The coordinate inclusion
and the differential determine a finite central quotient. Inflation is
the identity on the underlying space of the form and on the first level. -/
theorem lemma101_left_connected
    (hc : ∀ e : ℂ ⊗[ℝ] B, e * e = e → e = 0 ∨ e = 1)
    (D : CompactWeightData P) (X : HC.{0} (ambient P ha)) [Simple X]
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn R X H) :
    Simple (p.inflate R S X) ∧ HermitianOn S (p.inflate R S X) H ∧
    firstLevel S (p.weights D) (p.inflate R S X) = firstLevel R D X ∧
    (HasProperLeftWeaklyGood K.linearlyReductive (p.inflate R S X) ↔
      HasProperLeftWeaklyGood ha X) :=
  p.lemma101_left ha K.linearlyReductive (p.central_quotient ha K.linearlyReductive P K hc)
    D X H hH

end ABPTV.Inflation
end ClassicalFPP
