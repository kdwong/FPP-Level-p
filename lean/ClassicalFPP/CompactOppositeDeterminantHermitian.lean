import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.HermitianLineTensor
import ClassicalFPP.HermitianDeterminant
import ClassicalFPP.CompactRadicalKillingDuality
import ClassicalFPP.NoncompactRadicalCoaction

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (hP : P.AdjointDefinedOverReal)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => Q.compactOppositeNilradical
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "δ" => Q.compactLeviCoordinateConjugation hP
local notation "θ" => complexificationLieEquiv P.theta
local notation "c₀" => complexificationConjugation g₀

private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

private abbrev nilradicalAmbientIncl : (N) →ₗ⁅ℂ⁆ 𝔤 :=
  P.k.incl.comp ((J).incl.comp (LieSubalgebra.incl (N)))

include hC in
private theorem ambientTheta_atPoint (p : B →ₐ[ℂ] ℂ) (x : 𝔤) :
    (θ) (atPoint p Q.ambientPair.adjoint x) = atPoint p Q.ambientPair.adjoint ((θ) x) := by
  rw [Q.ambient_atPoint_restriction, Q.ambient_atPoint_restriction]
  exact P.complexificationTheta_atPoint hC _ _

include hC in
private theorem ambientCartanHermitian_atPoint (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : 𝔤) :
    P.cartanHermitianForm (atPoint ((δ).point p).ofConv Q.ambientPair.adjoint x)
      (atPoint p.ofConv Q.ambientPair.adjoint y) = P.cartanHermitianForm x y := by
  have hc : c₀ (atPoint ((δ).point p).ofConv Q.ambientPair.adjoint x) =
      atPoint p.ofConv Q.ambientPair.adjoint (c₀ x) := by
    have he := (Q.ambientPairConjugation hP).adjoint ((δ).point p) x
    change c₀ (atPoint ((δ).point p).ofConv Q.ambientPair.adjoint x) =
      atPoint ((δ).point ((δ).point p)).ofConv Q.ambientPair.adjoint (c₀ x) at he
    rw [(δ).point_involutive p] at he
    exact he
  rw [P.cartanHermitianForm_eq, hc, Q.ambientTheta_atPoint hC]
  have he := killingForm_of_equiv_apply
    (atPointLieEquiv p.ofConv Q.ambientPair.adjoint Q.ambient_preservesBracket) (c₀ x) ((θ) y)
  simp only [atPointLieEquiv_apply] at he
  rw [he, P.cartanHermitianForm_eq]

private theorem nilradicalAmbient_atPoint (p : B →ₐ[ℂ] ℂ) (x : N) :
    atPoint p Q.ambientPair.adjoint (Q.nilradicalAmbientIncl x) =
      Q.nilradicalAmbientIncl (atPoint p (cN) x) :=
  (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x.val.val).trans
    (congrArg P.k.incl
      ((atPoint_natural p (J).incl.toLinearMap (Q.compactOppositeParabolicPair_adjoint hC hB) x.val).trans
        (congrArg (J).incl (atPoint_natural p (N).incl.toLinearMap
          (Q.compactOppositeNilradicalIncl_colinear hC hB) x))))

/-- The actual compact opposite nilradical carries the restricted positive Cartan form. -/
def compactOppositeCartanHermitianForm : (N) →ₗ⋆[ℂ] (N) →ₗ[ℂ] ℂ :=
  (LinearMap.comp P.cartanHermitianForm Q.nilradicalAmbientIncl.toLinearMap).compl₂
    Q.nilradicalAmbientIncl.toLinearMap

theorem compactOppositeCartanHermitianForm_symm : Q.compactOppositeCartanHermitianForm.IsSymm :=
  ⟨fun x y ↦ P.cartanHermitianForm_symm.eq (Q.nilradicalAmbientIncl x) (Q.nilradicalAmbientIncl y)⟩

theorem compactOppositeCartanHermitianForm_positive (x : N) (hx : x ≠ 0) :
    0 < (Q.compactOppositeCartanHermitianForm x x).re := by
  have hi : Function.Injective Q.nilradicalAmbientIncl :=
    fun x y he ↦ Subtype.ext (Subtype.ext (Subtype.ext he))
  exact P.cartanHermitianForm_positive _ (fun he ↦ hx (hi (he.trans (map_zero Q.nilradicalAmbientIncl).symm)))

theorem compactOppositeCartanHermitianForm_separating : Q.compactOppositeCartanHermitianForm.SeparatingLeft :=
  separatingLeft_of_positive_re _ Q.compactOppositeCartanHermitianForm_positive

/-- The positive nilradical form respects all conjugate algebraic compact Levi point pairs. -/
theorem compactOppositeCartanHermitianForm_atPoint (p : WithConv (B →ₐ[ℂ] ℂ)) (x y : N) :
    Q.compactOppositeCartanHermitianForm (atPoint ((δ).point p).ofConv (cN) x)
      (atPoint p.ofConv (cN) y) = Q.compactOppositeCartanHermitianForm x y := by
  change P.cartanHermitianForm (Q.nilradicalAmbientIncl (atPoint ((δ).point p).ofConv (cN) x))
    (Q.nilradicalAmbientIncl (atPoint p.ofConv (cN) y)) = _
  rw [← Q.nilradicalAmbient_atPoint hC hB, ← Q.nilradicalAmbient_atPoint hC hB]
  exact Q.ambientCartanHermitian_atPoint hC hP p _ _

/-- The actual compact opposite nilradical determinant is unitary for the
algebraic compact Levi real form. -/
theorem compactOpposite_det_conjugate_mul (p : WithConv (B →ₐ[ℂ] ℂ)) :
    conj (atPoint ((δ).point p).ofConv (cN)).det * (atPoint p.ofConv (cN)).det = 1 := by
  letI : FiniteDimensional ℂ (N) :=
    Module.Finite.of_injective Q.compactOppositeNilradicalSpaceEquiv.toLinearMap
      Q.compactOppositeNilradicalSpaceEquiv.injective
  exact det_atPoint_conjugate_mul (cN) (δ) Q.compactOppositeCartanHermitianForm
    Q.compactOppositeCartanHermitianForm_separating
    (Q.compactOppositeCartanHermitianForm_atPoint hC hB hP) p

end ClassicalFPP.ProperThetaStableParabolic
