import AlgebraicFPP.UnitaryAngularConstituent
import AlgebraicFPP.SubquotientEigenMultiplicity

/-! The compact angular eigenspace in the Levi principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q


/-- The angular character has multiplicity at most one
in the full principal series of the inducing Levi. -/
theorem principal_eigen_proportional (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    let χ (x : Q.levi) := d.angularTrace 0 (C.lie x.val)
    ∀ v w, v ≠ 0 → Z.CompactEigen χ v → Z.CompactEigen χ w →
      ∃ a : ℂ, w = a • v := by
  intro χ
  obtain ⟨⟨u,_,hu⟩,_⟩ := Q.principal_angular_constituent hd Z hZ
  have hw (w : Z.V) (hw : Z.CompactEigen χ w) : ∃ a : ℂ, w = a • u := by
    apply (hu w).mp
    intro x a b h
    exact hw x ((Q.compact_levi x).mpr ((UnitarySection.compact_iff _).mpr ⟨a,b,h⟩))
  intro y w hy hy' hw'
  obtain ⟨a,ha⟩ := hw y hy'
  obtain ⟨b,hb⟩ := hw w hw'
  have hn : a ≠ 0 := fun h ↦ hy (ha.trans (by rw [h,zero_smul]))
  exact ⟨b/a,by rw [ha,smul_smul,div_mul_cancel₀ _ hn,hb]⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
