import AlgebraicFPP.UnitaryInductionGrading
import AlgebraicFPP.UnitaryPrincipalAngular
import AlgebraicFPP.UnitaryBlockConnected

/-! The height scalar of the unitary principal series. -/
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


/-- Scalar by which the central element defining the parabolic
acts on the inducing representation. -/
def HasHeightScalar (Z : Representations.{0} Q.leviPair) : Prop :=
  ∀ T : AlgebraicGroupLieAlgebra ℂ B, C.lie (Q.ambientPair.inclusion T) = heightMatrix d →
    ∀ v, Z.action (Q.leviPair.inclusion T) v = d.angularTrace 0 (heightMatrix d) • v

theorem height_lift (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    ∃ X : Q.borel, LieSubalgebra.inclusion Q.borel_le X = Q.leviPair.inclusion H ∧
      C.lie X.val = heightMatrix d := by
  refine ⟨⟨_,Q.height_borel _ hH⟩,Subtype.ext ?_,hH⟩
  exact (DFunLike.congr_fun Q.levi_inclusion.1 H).symm

theorem height_tangent_central (H : AlgebraicGroupLieAlgebra ℂ B)
    (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d)
    (T : AlgebraicGroupLieAlgebra ℂ B) : ⁅H,T⁆ = 0 := by
  apply Q.leviPairPresentation.injective
  rw [LieHom.map_lie,map_zero]
  apply Q.height_central
  exact (congrArg C.lie (DFunLike.congr_fun Q.levi_inclusion.1 H)).trans hH

/-- The principal series has the prescribed height scalar even
when it is reducible. Its angular line determines the scalar. -/
theorem principal_height (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    Q.HasHeightScalar Z := by
  intro H hH
  obtain ⟨X,hx,hX⟩ := Q.height_lift H hH
  let L := LieSubalgebra.inclusion Q.borel_le X
  obtain ⟨t,ht⟩ := Q.principal_scalar Q.connected Z hZ X (Q.height_central L hX)
  obtain ⟨v,hv,hw⟩ := Q.principal_angular_line hd Z hZ
  obtain ⟨a,b,e⟩ := (UnitarySection.compact_iff _).mp ((Q.compact_levi L).mp ⟨H,hx.symm⟩)
  have h : t = d.angularTrace 0 (heightMatrix d) := by
    apply smul_left_injective ℂ hv
    exact ((ht v).symm.trans (hw L a b e)).trans
      (congrArg (fun Y ↦ d.angularTrace 0 Y • v) hX)
  rw [← hx,← h]
  exact ht

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
