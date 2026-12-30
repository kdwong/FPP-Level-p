import AlgebraicFPP.SpinChamberInduction
import AlgebraicFPP.SpinSplitEvaluations
import ClassicalFPP.SectionSixOrdinaryAction
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.RationalComoduleHomFinite

/-! Compact models of ordinary rays for a split element. -/

noncomputable section
open LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

open OrdinaryInduction SectionSix OrdinaryGrading

namespace OrdinaryVariation

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν ξ : Module.Dual ℂ a) (f : Z.V →ₗ[ℂ] E)

/-- The same coefficient and the same compact restriction are used along
the ray with parameter $ν+tξ$. -/
def of_ray (he : P.AllParameterEvaluations M N)
    (hZ : FiniteTypeMultiplicities Z.coaction) : OrdinaryVariation P E where
  B := B
  l := l
  M := M
  N := N
  reciprocity := he
  Z := Z
  admissible := hZ
  χ t := splitLine N S ν ξ (t.val : ℂ)
  trivial t := S.compact_trivial _
  fibre := f

theorem of_ray_member (he : P.AllParameterEvaluations M N)
    (hZ : FiniteTypeMultiplicities Z.coaction) (t : Ray) :
    (of_ray N Z S ν ξ f he hZ).member t = ordinaryRay N Z (splitLine N S ν ξ) t := rfl

theorem finite_of_line (hZ : Module.finrank ℂ Z.V = 1) :
    FiniteTypeMultiplicities Z.coaction := by
  letI : Module.Finite ℂ Z.V := Module.finite_of_finrank_pos (by rw [hZ]; exact Nat.one_pos)
  exact fun _ c _ ↦ hom_finite c Z.coaction

end OrdinaryVariation

section
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (H : ℂ ⊗[ℝ] g)
  (K : ABPTV.CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  [(splitLevi P H).Presentation]
set_option quotPrecheck false
local notation "N" => splitInduction P H K hP hr hp

/-- A one-dimensional coefficient on the full stabilizer of a split
element yields a family with finite compact multiplicities. -/
def splitLineVariation (Z : Representations.{0} (splitLevi P H))
    {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
    (ν ξ : Module.Dual ℂ a) (f : Z.V →ₗ[ℂ] E) (hZ : Module.finrank ℂ Z.V = 1) :
    OrdinaryVariation P E :=
  OrdinaryVariation.of_ray (P := P) (M := splitLevi P H) (N) Z S ν ξ f
    (split_allParameterEvaluations P H K hP hr hp) (OrdinaryVariation.finite_of_line Z hZ)

end
end ClassicalFPP.SectionSeven
