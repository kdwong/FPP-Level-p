import ClassicalFPP.SectionSixOriginalLeviProduct
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.RationalComoduleProduct

/-! The original rational Levi module in the proved product Lie coordinates. -/

noncomputable section
open Matrix Module TauCeti.Comodule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [LieAlgebra.IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)

local notation "L" => (ℂ ⊗[ℝ] SignatureResidualRealLie I K E F a b) × SignaturePositiveMatrixLie I K a b
local notation "e" => signatureOriginalLeviProductEquiv I K E F Q a b ha hb hgrading

/-- The original compact Levi and its full adjoint coaction are retained;
only the Lie coordinates are changed by the established equivalence. -/
def signatureOriginalLeviProductPair : PairCoordinates B L where
  inclusion := (e).symm.toLieHom.comp Q.leviPair.inclusion
  adjoint := transport Q.leviPair.adjoint (e).toLinearEquiv

def signatureOriginalLeviProductModule (Z : GKModule.{u} Q.leviPair) :
    GKModule.{u} (signatureOriginalLeviProductPair E I F K Q a b ha hb hgrading) := by
  letI := Q.leviPair.adjoint
  letI := transport Q.leviPair.adjoint (e).toLinearEquiv
  exact GKModule.inflate (e).toLieHom (by
    apply DFunLike.ext
    intro D
    exact (e).apply_symm_apply (Q.leviPair.inclusion D))
    (transportHom Q.leviPair.adjoint (e).toLinearEquiv).map_coact Z

theorem signatureOriginalLeviProductModule_action (Z : GKModule.{u} Q.leviPair)
    (X : L) (z : Z.V) :
    (signatureOriginalLeviProductModule E I F K Q a b ha hb hgrading Z).action X z =
      Z.action (e X) z := rfl

theorem signatureOriginalLeviProductModule_irreducible (Z : GKModule.{u} Q.leviPair)
    (hZ : Z.IsIrreducible) :
    (signatureOriginalLeviProductModule E I F K Q a b ha hb hgrading Z).IsIrreducible := by
  refine ⟨hZ.1, ?_⟩
  intro S hS
  apply hZ.2 S
  intro X z hz
  obtain ⟨X', rfl⟩ := (e).surjective X
  exact hS X' z hz

end ClassicalFPP.SectionSix
