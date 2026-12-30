import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryCoordinateChange
import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.SectionSevenPairCover
import ClassicalFPP.ProductCoordinateTangent

/-! Matrix coordinates of the unitary group determine the same
algebraic pair, with the real involutions. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

private theorem change_coordinate (x : UnitaryCompactCoordinateAlgebra p q) :
    (φ) (C.compact.coordinate.symm x) = D.compact.coordinate.symm x :=
  congrArg D.compact.coordinate.symm (C.compact.coordinate.apply_symm_apply x)

theorem change_lie (x : h) : C.lie ((j₀) x) = D.lie x :=
  C.lie.apply_symm_apply _

theorem identifies : SectionTen.Identifies P Q (φ) (j₀) where
  tangent T := by
    apply (show Function.Injective C.lie from C.lie.injective)
    rw [change_lie,D.inclusion,C.inclusion,coordinateTangentMap_functional]
    apply congrArg₂ unitaryBlockDiagonal
    · funext i k
      exact congrArg (tangentFunctional (B₀) T)
        (change_coordinate C D _).symm
    funext i k
    exact congrArg (tangentFunctional (B₀) T)
      (change_coordinate C D _).symm
  adjoint k x := by
    apply (show Function.Injective C.lie from C.lie.injective)
    rw [change_lie]
    refine (D.adjoint (toConv k) x).trans (Eq.trans ?_
      (C.adjoint (toConv (k.comp (φ).toBialgHom.toAlgHom)) ((j₀) x)).symm)
    rw [change_lie,C.compact.change_points D.compact]

theorem change_lie_real (x : h) :
    (j₀) (G.conjugation.lie x) = F.conjugation.lie ((j₀) x) := by
  apply (show Function.Injective C.lie from C.lie.injective)
  rw [change_lie,D.lieConjugation,C.lieConjugation,change_lie]

theorem change_point_real (k : WithConv ((B₀) →ₐ[ℂ] ℂ)) :
    F.conjugation.coordinate.point (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) =
      toConv ((G.conjugation.coordinate.point k).ofConv.comp (φ).toBialgHom.toAlgHom) := by
  apply C.compact.points.injective
  have he := C.compactConjugation (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom))
  rw [C.compact.change_points D.compact k] at he
  rw [C.compact.change_points D.compact (G.conjugation.coordinate.point k)]
  exact Prod.ext (Units.ext (he.1.trans (D.compactConjugation k).1.symm))
    (Units.ext (he.2.trans (D.compactConjugation k).2.symm))

theorem change_compact_real (z : A₀) :
    (φ) (F.conjugation.coordinate.equiv z) = G.conjugation.coordinate.equiv ((φ) z) := by
  apply RQ.separates
  intro k
  exact (starRingEnd ℂ).injective
    (congrArg (fun l : WithConv ((A₀) →ₐ[ℂ] ℂ) ↦ l.ofConv z)
      (change_point_real C D (toConv k)))

def matrixCover : SectionSeven.PairCover F.conjugation G.conjugation :=
  ⟨(φ).toBialgHom,(φ).injective,RQ.separates,(j₀),(identifies C D).tangent,
    (identifies C D).adjoint,change_lie_real C D,change_compact_real C D⟩

end ClassicalFPP.UnitaryMatrixCoordinates
