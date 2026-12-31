import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalApplied
import AlgebraicFPP.PrincipalLowest

/-! The ordinary induction theorems applied to associated minimal parabolics. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


open CompactFactor SectionSeven.Axes Langlands.LinearAlgebraicGroups Langlands.HarishChandra

variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (H : ℂ ⊗[ℝ] g) [pc : (splitLevi P H).Presentation] {d : ℕ}
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
    (hr : complexificationConjugation g H = H)
    (hp : complexificationLieEquiv P.theta H = -H)
    (T : PositiveCartan (ℂ ⊗[ℝ] g)) (ht : T.positiveElement.val = H)
    (G₁ : PlaneFlags P (splitLevi P H) (Fin r → ℂ) r)
    (Z : Representations.{0} (splitLevi P H))
    {X : HC.{0} ρP.pair}
    (q : Grade r) (x : Fin r → ℝ)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
open SplitMatrices

theorem initial_member (ξ : Dual ℂ (Fin r → ℂ)) :
    G₁.member Z (parameter 1 x) ξ origin q = G₁.series Z (parameter 1 x) q := by
  simp only [PlaneFlags.member,PlaneFlags.series,ordinaryRay,splitLine,origin,
    Complex.ofReal_zero,zero_smul,add_zero]

local notation "Λ" => rationalStabilizerRestriction P.adjoint H
local notation "S" => splitLevi P H
local notation "η" => parameter 1 x
local notation "N₀" => splitInduction P H K hP hr hp
local notation "L" => ABPTV.inCoordinates ρP X
variable (E : IsFlag.DualAxes P (rationalStabilizerRestriction P.adjoint H)
  (OrdinaryInduction.SRV.elementCentralizer H) (Fin r))

include K in
theorem lowest_on_principal
    {D : CompactWeightData P} {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
    {Q : ProperThetaStableParabolic P B₀} (C : BottomLayerCartan D Q)
    {s b : ℕ} (e : Basis (Fin s ⊕ Fin b) ℂ D.h) (R : SpinTorus D e)
    {μ : CompactType A} {χ : Dual ℂ D.h}
    (hF : IsFlag P (Λ) H (G₁.flag q)) (hW : finrank ℂ Z.V = 1)
    (hs : Representations.IsSubquotient (L) (G₁.series Z (η) q))
    (ho : μ.Occurs (L).coaction)
    (hz : ∀ Y, atPoint R.z P.adjoint Y = Y)
    (hw : D.IsHighestWeight μ χ)
    (hi : ∀ i, |(e.dualBasis.repr χ i).re| = 1/2)
    (ne : Nonempty (Fin s ⊕ Fin b))
    (hb : ∀ {τ : CompactType A} {ψ : Dual ℂ D.h}, D.IsHighestWeight τ ψ →
      (∀ w, atPoint R.z μ.action w = -w) → (∀ w, atPoint R.z τ.action w = -w) →
      D.cost χ ≤ D.cost ψ)
    (ξ : Dual ℂ (Fin r → ℂ)) :
    D.IsLowest (G₁.member Z (η) ξ origin q).coaction μ := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  refine G₁.lowest_of_spin (η) ξ K C e R H q hF Z hW (L) ?_ ho hz hw hi ne hb
  rw [initial_member]
  exact hs

#print axioms lowest_on_principal
end ClassicalFPP.OrdinaryGrading
