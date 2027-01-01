import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalMap
import AlgebraicFPP.IntegralTerminalStabilizer
import AlgebraicFPP.IntegralTerminalCharacters
import ClassicalFPP.SectionSixOrdinaryFrame

/-! The corrected Cartan involution in the integral series of Section 6. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

open SplitMatrices
namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable (a : Grade R.blockNumber) [P.pairCoordinates.Presentation] [pr : (splitLevi P (M.F.H a.val)).Presentation]
    {I : Finset (Fin R.f)}
local notation "H₀" => M.F.H a.val

open IntegralDatum SectionFour WithConv
local notation "B₀" => rationalStabilizerCoordinate P.adjoint (H₀)
local notation "u₀" => rationalStabilizerRestriction P.adjoint (H₀)
local notation "L₀" => SRV.elementCentralizer (H₀)
local notation "ι" => fun q : B₀ →ₐ[ℂ] ℂ ↦ toConv (q.comp (u₀).toAlgHom)
local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I
local notation "Pts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

variable (N : NormalizedData P.pairCoordinates (splitLevi P (M.F.H a.val)))
    (S : SplitData N (Fin R.blockNumber → ℂ))
    (Z : Representations.{0} (splitLevi P (M.F.H a.val)))

def correction (k : Pts) : (G) ≃ₗ⁅ℂ⁆ (G) :=
  (complexificationLieEquiv P.theta).trans (atPointLieEquiv k.ofConv P.adjoint P.preservesBracket)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [P.pairCoordinates.Presentation] in
theorem correction_apply (k : Pts) (X : G) :
    correction (P := P) k X = atPoint k.ofConv P.adjoint (complexificationLieEquiv P.theta X) :=
  atPointLieEquiv_apply _ _ _ _

variable (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
local notation "φ" => correction (P := P) k

/-- Only the action of the original inducing coefficient on the Levi
is needed. Both deformed character identities and the action on the
unipotent radical follow from the action on the split axes. -/
theorem frame_of_correction
    (hF : IsFlag P (u₀) (H₀) N)
    (hD : ∀ X, S.projection X = (M.dual a).coordinates X.val)
    (b : Grade R.blockNumber)
    (ha : φ (H₀) = M.F.H b.val)
    (hb : nonnegativeAdjointSubalgebra (M.F.H b.val) = nonnegativeAdjointSubalgebra (H₀))
    (hf : ∀ i, R.exponents i ≠ 0 ∨ i ∈ R.movingBlocks I →
      φ (M.F.axis i) = M.F.axis i)
    (hZ : ∀ x y : L₀, φ x.val = y.val → Z.action y = Z.action x)
    (hK : ∀ p q : B₀ →ₐ[ℂ] ℂ, k * (ι) p = (ι) q * k →
      atPoint q Z.coaction = atPoint p Z.coaction) :
    FrameSymmetry N Z S (ν) (ξ) := by
  have hk : pointRepresentation P.adjoint k (H₀) = -M.F.H b.val := by
    rw [correction_apply,M.F.split,map_neg] at ha
    exact neg_eq_iff_eq_neg.mp ha
  obtain ⟨β,hβ⟩ := M.F.stabilizer_permutation a b k hk
  obtain ⟨j,hj,hπ,hr⟩ := M.F.reflected_parabolic (a := a) (d := b) hF (φ) ha hb
  have hc (x) := M.preserves_line (φ) a hf x
  refine .reflection pr.separates k j ?_ β ?_ (LinearEquiv.refl ℂ Z.V) ?_ ?_ hr ?_ ?_
  · intro x
    exact (correction_apply k x.val).symm.trans (hj x)
  · intro q
    rw [hF.compact]
    exact hβ q
  · intro x z
    rw [hZ _ _ (hπ x).symm]
    rfl
  · intro q z
    rw [hK _ _ (hβ q)]
    rfl
  · intro x
    rw [hD,hD,← hj]; exact (hc x.val).1
  intro x
  rw [hD,hD,← hj]; exact (hc x.val).2

#print axioms frame_of_correction
end BlockAxes
end ClassicalFPP.OrdinaryGrading
