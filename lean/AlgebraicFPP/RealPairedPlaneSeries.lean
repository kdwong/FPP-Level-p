import SharedGK.Modules.Basic
import AlgebraicFPP.RealPairedPlaneSubquotient
import ClassicalFPP.SectionNinePlaneEvaluation

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

variable (M : Matrices D (m+1) false)


open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

variable [R : P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

/-- A positive last coordinate singles out the even summand on restriction
from the full orthogonal group. On the opposite summand, evaluation on the
sum of the rotation axes would give an eigenvalue at least the sum of all
the plane degrees, contrary to the negative last coordinate. -/
theorem even_of_paired {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    {δ : CompactType A₀} (C : BottomLayerCartan M.centeredData Q)
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (hx : Representations.IsIrreducible (P := P.pairCoordinates) (R := R) X)
    (ho : δ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X))
    (hδ : D.IsHighestWeight δ (weight M.q (row ℓ)))
    (hpos : 0 < ℓ (Fin.last m))
    (h : M.IsPairedPlaneSubquotient (R := R) ℓ X) :
    M.IsPlaneSubquotient (R := R) ℓ X := by
  rcases h.cases_of_simple hx with h|h
  · exact h
  let L := M.otherOrientation
  have hs := L.support_of_evaluation C
    (IsPlaneSubquotient.evaluation (R := R) (M := L) h ha C.ambientPoints)
  obtain ⟨b,hb⟩ := hs δ ho
  exact (hb (excludes_negative C L.e L.ones L.eval_ones L.negative_ones
    (ℓ := ℓ) (κ := ℓ) rfl hpos δ (M.other_highest hδ) b)).elim

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
