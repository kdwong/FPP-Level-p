import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalFactors
import AlgebraicFPP.PrincipalInitialSeries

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
    (K : ABPTV.CompactRealization A) (hP : P.AdjointDefinedOverReal)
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

include hm ho hn hP in
theorem selected_images
    (hF : IsFlag P (u₀) (F.H (initial hy hi).val) (G₁.flag (q₀)))
    (hD : ∀ X, (G₁.split (q₀)).projection X = (F.dualAxes (q₀) hs hper).coordinates X.val)
    (hf : finrank ℂ Z.V = 1)
    (hl : E.IsLowest ((W₀) origin (q₀)).coaction μ)
    (H : F.PrincipalFactors (q₀) K C₀ E n U₀ G₁ Z)
    (hd₁ : ∀ τ, allowed τ → LineDecomposition U₀ τ)
    (hd₂ : ∀ τ, allowed τ → EndDecomposition U₀ τ)
    (hr : ∀ (τ : CompactType A) p q, ∃ p' q',
      angularGenerator U₀ τ.action p' q' = -angularGenerator U₀ τ.action p q)
    (h₀ : d = 0 → ∀ a b : Grade r, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.ClosedCone η b a)
    {ε δ : ℕ} {X : HC.{0} ρP.pair}
    (hodd : ε = 1 → δ = 1 → d = 0 ∧ r % 2 = 1) :
    (ε = 1 → δ = 1 → OddOpposition (P := P) K x I ε δ X μ (fun t ↦ (W₀) t (q₀))) ∧
    SpinPositiveSeries (P := P) K U₀ x y I μ allowed (fun t ↦ (W₀) t (q₀)) := by
  let := splitLeviPresentation P (F.H (interiorParameter x I)) K hP (F.real _)
  let T := Classical.choice (F.grouped_at (q₀) K hP hs hper hn 1
    (initial_refines hm hy hi ho) G₁ hF hD)
  obtain ⟨L,hr₀,hL⟩ := H
  obtain ⟨h,hT⟩ := hL hm hy hi ho T
  exact images (P := P) (X := X) (allowed := allowed) U₀ K C₀ E hm hy hi ho L T h
    hT (OrdinaryVariation.finite_of_line Z hf) hl hd₁ hd₂ hr hr₀ h₀ hodd

#print axioms selected_images
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
