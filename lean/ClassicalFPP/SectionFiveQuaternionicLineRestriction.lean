import ClassicalFPP.SectionFiveQuaternionicComplexPointEquiv
import ClassicalFPP.RationalPointHomBialgebra
import ClassicalFPP.SymplecticLineInclusion
import ClassicalFPP.SectionFiveQuaternionicPointSeparation

/-! Rational restriction from the original compact symplectic factor to one prescribed line. -/

noncomputable section
open Matrix WithConv Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

local notation "B₁" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1

private def lineUniversal : Matrix.symplecticGroup (Fin 1) B₁ :=
  ⟨toSymplecticBlocks 1 B₁ (quaternionicCompactUniversal 1).val,
    quaternionicCompactUniversal_symplectic 1⟩

variable (r : ℕ) (i : Fin r)
local notation "B" => ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r

/-- Pullback along the prescribed original coordinate-line inclusion. -/
def quaternionicCompactLineCoordinate : B →ₐ[ℂ] B₁ :=
  quaternionicCompactComplexEval r (symplecticLineInclusion (Fin r) B₁ i lineUniversal)

theorem quaternionicCompactLineCoordinate_matrix :
    toSymplecticBlocks r B₁
      ((quaternionicCompactUniversal r).val.map (quaternionicCompactLineCoordinate r i)) =
        (symplecticLineInclusion (Fin r) B₁ i lineUniversal).val :=
  quaternionicCompactComplexEval_matrix r _

/-- Pullback on every complex point is exactly the prescribed line
inclusion, with identity on its complement. -/
theorem quaternionicCompactLineCoordinate_point (p : B₁ →ₐ[ℂ] ℂ) :
    p.comp (quaternionicCompactLineCoordinate r i) =
      quaternionicCompactComplexEval r (symplecticLineInclusion (Fin r) ℂ i
        (quaternionicCompactSymplecticPointHom 1 (toConv p))) := by
  apply quaternionicCompactUpperCoordinate_ext r
  apply (toSymplecticBlocks r ℂ).injective
  rw [quaternionicCompactComplexEval_matrix]
  have hp : (⟨lineUniversal.val.map p,
      SymplecticGroup.map_mem lineUniversal.property p⟩ : Matrix.symplecticGroup (Fin 1) ℂ) =
        quaternionicCompactSymplecticPointHom 1 (toConv p) := by
    apply Subtype.ext
    exact (quaternionicCompactSymplecticPointHom_matrix 1 (toConv p)).symm
  calc
    _ = (symplecticLineInclusion (Fin r) B₁ i lineUniversal).val.map p := by
      have h := congrArg (fun M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) B₁ ↦ M.map p)
        (quaternionicCompactLineCoordinate_matrix r i)
      exact h
    _ = _ := (symplecticLineInclusion_map (Fin r) B₁ i p.toRingHom lineUniversal).trans
      (congrArg (fun g : Matrix.symplecticGroup (Fin 1) ℂ ↦
        (symplecticLineInclusion (Fin r) ℂ i g).val) hp)

private def linePointPullback : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B →ₐ[ℂ] ℂ) :=
  (quaternionicCompactSymplecticPointEquiv r).symm.toMonoidHom.comp
    ((symplecticLineInclusion (Fin r) ℂ i).comp (quaternionicCompactSymplecticPointHom 1))

/-- Restriction to the prescribed line preserves the full original
coordinate bialgebra, so every original rational representation restricts. -/
def quaternionicCompactLineRestriction : B →ₐc[ℂ] B₁ :=
  bialgHomOfPointHom (quaternionicCompactAlgebraicPointsSeparate 1)
    (quaternionicCompactLineCoordinate r i) (linePointPullback r i) (by
      intro p
      change ((quaternionicCompactSymplecticPointEquiv r).symm
        (symplecticLineInclusion (Fin r) ℂ i
          (quaternionicCompactSymplecticPointHom 1 p))).ofConv = _
      rw [quaternionicCompactSymplecticPointEquiv_symm]
      exact (quaternionicCompactLineCoordinate_point r i p.ofConv).symm)

theorem quaternionicCompactLineRestriction_toAlgHom :
    (quaternionicCompactLineRestriction r i).toAlgHom = quaternionicCompactLineCoordinate r i := rfl

end ClassicalFPP.SectionFive
