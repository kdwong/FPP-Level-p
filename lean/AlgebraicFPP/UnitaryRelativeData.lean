import AlgebraicFPP.ConnectedAlgebraicCover
import AlgebraicFPP.Symplectic.RelativeBlockCoordinates
import ClassicalFPP.RelativeProjectionData

/-! The block projection and the associated relative induction. -/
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
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

theorem projection_compact :
    Q.projection.comp Q.parabolicPair.inclusion = Q.leviPair.inclusion := by
  refine DFunLike.ext _ _ fun t ↦ ?_
  have ht : Q.parabolicPair.inclusion t =
      LieSubalgebra.inclusion Q.levi_le (Q.leviPair.inclusion t) :=
    Subtype.ext ((DFunLike.congr_fun Q.parabolic_inclusion.1 t).trans
      (DFunLike.congr_fun Q.levi_inclusion.1 t).symm)
  exact (congrArg Q.projection ht).trans (Q.projection_levi _)

variable (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)

/-- The ordinary parabolic, normalized by its actual adjoint kernel. -/
def relativeData : RelativeNormalizedInductionData P Q.leviPair := by
  letI := R.pair.finite
  let U : Q.ambientPair.Presentation := inferInstance
  let V : Q.parabolicPair.Presentation := inferInstance
  let W : Q.leviPair.Presentation := inferInstance
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.ambientPair.inclusion.toLinearMap U.injective
  exact relativeDataOfProjection P Q.leviPair Q.ambientPair Q.compactRestriction
    Q.parabolic Q.parabolicPair Q.parabolic_inclusion.1 Q.parabolic_inclusion.2
    Q.projection Q.projection_compact
    (GKCoordinates.inclusion_adjoint Q.parabolicPair Q.leviPair hc Q.projection
      Q.projection_compact)
    U.preservesBracket V.preservesBracket (fun t x ↦ V.adjoint_differential t x)
    W.preservesBracket (fun t x ↦ W.adjoint_differential t x)

private theorem identity_identifies (P : GKCoordinates (ℂ ⊗[ℝ] A) g) :
    SectionTen.Identifies P P (BialgEquiv.refl ℂ _) LieEquiv.refl where
  tangent t := by
    change P.inclusion t = P.inclusion (coordinateTangentMap (BialgHom.id ℂ (ℂ ⊗[ℝ] A)) t)
    rw [coordinateTangentMap_id] <;> rfl
  adjoint _ _ := rfl

def relativeCoordinates :
    Q.RelativeCoordinates (Q.relativeData hc) (identity_identifies P) where
  subgroup := BialgEquiv.refl ℂ B
  square := DFunLike.ext _ _ fun _ ↦ rfl
  parabolic := LieEquiv.refl
  parabolic_eq _ := rfl
  levi := LieEquiv.refl
  projection _ := rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
