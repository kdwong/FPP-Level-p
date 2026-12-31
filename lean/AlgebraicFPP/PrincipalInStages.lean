import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalOrigin
import AlgebraicFPP.PrincipalTypeNorm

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
namespace SplitMatrices
open Grouped
variable [ρP : P.pairCoordinates.Presentation] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

    (F : SplitMatrices P r J)
    {d : ℕ} (U₀ : SpinPlanes (r+d) r → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
    (C₀ : CartanEquivariant P)
    (E : CompactWeightData P) {μ : CompactType A} {allowed : CompactType A → Prop}
    {x y : Fin r → ℝ} {I : Finset (Fin r)}
    (hm : LineMotion d x I) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
    [pc : (splitLevi P (F.H (initial hy hi).val)).Presentation]
    (hs : ∀ i, F.axis i ≠ 0)
    (hper : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)
    (G₁ : PlaneFlags P (splitLevi P (F.H (initial hy hi).val)) (Fin r → ℂ) r)
    (Z : Representations.{0} (splitLevi P (F.H (initial hy hi).val)))

local notation "u₀" => rationalStabilizerRestriction P.adjoint (F.H (initial hy hi).val)
local notation "ν₀" => parameter 1 x
local notation "ξ₀" => parameter 1 (slope I)
local notation "q₀" => initial hy hi
local notation "W₀" => G₁.member Z ν₀ ξ₀
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 3950


variable {ε δ : ℕ} {X : HC.{0} ρP.pair}
local notation "H" => F.H (initial hy hi).val
local notation "e₀" => F.dualAxes (q₀) hs hper
local notation "J₀" => (Fin (r+d) → ℂ) ⊗[ℂ] (Fin r → ℂ)

include hm ho hn in
theorem initial_from_factors
    (hF : IsFlag P (u₀) (H) (G₁.flag (q₀)))
    (hD : ∀ X, (G₁.split (q₀)).projection X = (e₀).coordinates X.val)
    (hW : finrank ℂ Z.V = 1)
    (hsub : Representations.IsSubquotient (ABPTV.inCoordinates ρP X)
      (G₁.series Z (ν₀) (q₀)))
    (hl : E.IsLowest ((W₀) origin (q₀)).coaction μ)
    (hcomp : F.PrincipalFactors (q₀) K C₀ E n U₀ G₁ Z)
    (hd₁ : ∀ τ, allowed τ → LineDecomposition U₀ τ)
    (hd₂ : ∀ τ, allowed τ → EndDecomposition U₀ τ)
    (hr : ∀ (τ : CompactType A) p q, ∃ p' q',
      angularGenerator U₀ τ.action p' q' = -angularGenerator U₀ τ.action p q)
    (h₀ : d = 0 → ∀ a b : Grade r, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.ClosedCone η b a)
    (hodd : ε = 1 → δ = 1 → d = 0 ∧ r % 2 = 1)
    (J₁ : (J₀) ≃ₗ[ℂ] P.p)
    (he : (ξ₀).comp (e₀).coordinates = pairedCovector J₁ (firstAxes r d) I)
    (hb : G₁.flag (q₀) = splitInduction P (H) K hP (F.real _) (F.split _))
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H) :
    SpinPrincipalImages (I := I) (H) K hP (F.real _) (F.split _) J₁ C hc U₀ X μ ε δ x y allowed := by
  refine initial_spin_series P (H) (e₀) (ν₀) K hP (F.real _) (F.split _) C hc Z J₁ U₀
    (ξ₀) he G₁ (q₀) hb hD hW ?_ ?_
  · rw [initial_member]
    exact hsub
  · exact F.selected_images (allowed := allowed) U₀ K hP C₀ E hm hy hi ho hs hper hn
      G₁ Z hF hD hW hl hcomp hd₁ hd₂ hr h₀ hodd

#print axioms initial_from_factors
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
