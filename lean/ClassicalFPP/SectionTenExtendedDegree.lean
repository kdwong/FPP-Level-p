import ClassicalFPP.SectionTenExtendedGrading
import ClassicalFPP.SectionTenParabolicFactors

/-! Cohomological degree of the product parabolic. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


namespace RealFactors
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  [IsKilling ℂ (ℂ ⊗[ℝ] n)] {I : Type} [CommRing I] [HopfAlgebra ℂ I]
  (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I)
  (D : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "T" => cartan F.e Q.C D
local notation "C₀" => positive F.e Q.C D
local notation "z₀" => grading F.e Q.C D Q.grading 0


variable {J : Type} [CommRing J] [HopfAlgebra ℂ J]
  (f : (ℂ ⊗[ℝ] U) →ₐc[ℂ] J) (hs : Function.Surjective f)
  (hf : RingHom.ker f.toAlgHom.toRingHom =
    rationalStabilizerIdeal R.adjoint.coact (grading F.e Q.C D Q.grading 0).val)

local notation "Q₀" => F.extend Q D f hs hf
local notation "W₀" => join F.e Q.C D


/-- The extended grading gives the product decomposition of all
three Lie subalgebras required for cohomological induction. -/
theorem factors : ParabolicFactors F Q (Q₀) :=
  ⟨F.parabolic_mem Q D,F.levi_mem Q D,F.radical_mem Q D⟩

theorem degree : (Q₀).degree = Q.degree :=
  (F.factors Q D f hs hf).degree

end RealFactors
end ClassicalFPP.SectionTen
