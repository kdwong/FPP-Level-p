import SharedGK.Modules.Basic
import AlgebraicFPP.RealOrthogonalData
import AlgebraicFPP.RealRestrictedLowest
import AlgebraicFPP.RealOrthogonalRestriction
import AlgebraicFPP.RealExtensionAlternative
import AlgebraicFPP.HermitianReflectionLift
import ClassicalFPP.SectionNineTwoSummands

/-! Section 9.3, p. 66. The test of the reflection precedes
the application of Proposition 9.2 on the disconnected group. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {N : ℕ}

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : S.Presentation)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
variable {W : Type} [AddCommGroup W] [Module ℂ W]
local notation "E₀" => ambientPresentation P ha

variable (M : Matrices D (m+1) odd) (hD : D.HasKillingNorm)
  (hn : 2 ≤ m+1 ∨ odd = true) (hN : N = 2*(m+1) + odd.toNat)
  (K : CompactRealization A₀) (hP : P.AdjointDefinedOverReal)
  {σ : RationalRepresentation A W} (T : OrthogonalTypes R σ N)
  (X : HC.{0} (ambient P ha)) (hX : Simple X)
  {δ : CompactType A₀} {μ : Fin N → ℕ} (hm : Admissible N μ)
  (hl : letI := ambientPresentation P ha
    D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) (ambientPresentation P ha) X).coaction δ)
  (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))


variable {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀]
  {Q : ProperThetaStableParabolic P B₀} (L : BottomLayerCartan D Q)

include hD hn K hX hm hl hδ L in
/-- The reflection either gives both signs on the lowest types
of the connected group, or the full module carries a nondegenerate
invariant Hermitian form. No inducing spectrum is assumed. -/
theorem full_form_or_indefinite (hs : column μ 1 ≤ m+1)
    (G : OrthogonalData R ha M hP (by omega : m+1 ≤ N) σ T)
    (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) (hH : HermitianOn (P := P) (E₀) X H)
    (Z : HC.{0} R.pair)
    (f : Representation.IntertwiningMap (Z.obj.compactAction.comp G.cover.i) X.obj.compactAction)
    (hlie : ∀ x v, f (Z.obj.lieAction x v) = X.obj.lieAction (G.cover.p x) (f v))
    (hf : Function.Bijective f ∨
      Function.Bijective fun v ↦ (f v,f (Z.obj.compactAction G.cover.cosets.r v)))
    (ho : (T.label μ).Occurs (inCoordinates R Z).coaction) :
    (∃ B : (inCoordinates R Z).InvariantHermitianForm G.conjugation, B.toForm.Nondegenerate) ∨
      IndefiniteOn H (ABPTV.firstLevel (E₀) D X) := by
  rcases hf with hf|hf
  · have hlow := M.restricted_lowest L (E₀) X R Z hD hn hN (by omega) hm hs hδ hl
      G.cover.i f hf.1 (T.label μ) ho (G.branching μ hm)
    letI : Nontrivial (Fin (T.label μ).dim → ℂ) := (T.label μ).simple.1
    rcases TwoComponents.extension_form_or_indefinite R G.conjugation (E₀) K hP Z X
      G.cover.i f H hH G.subgroup G.cover.p G.lie hlie G.cover.cosets.det
      G.cover.cosets.signs G.cover.cosets.kernel G.cover.cosets.r G.reflection
      G.cover.cosets.negative G.cover.cosets.injective G.cover.cosets.positive
      G.cover.cosets.square G.cover.surjective hf hX D ha (R.action (T.label μ).action)
      (rational_compact_restriction R (E₀) (ReflectionPair.coordinateMap (E₀) R G.cover)
        G.cover.i (ReflectionPair.coordinate_point (E₀) R G.cover) (T.label μ).action)
      hlow with ⟨B,hB⟩|hneg
    · left
      refine ⟨B,?_,?_⟩
      · intro v hv
        apply hf.1
        rw [map_zero]
        apply hH.2.2.1
        intro w
        obtain ⟨u,rfl⟩ := hf.2 w
        exact (hB v u).symm.trans (hv u)
      · intro v hv
        apply hf.1
        rw [map_zero]
        apply hH.2.2.2
        intro w
        obtain ⟨u,rfl⟩ := hf.2 w
        exact (hB u v).symm.trans (hv u)
    · exact Or.inr hneg
  left
  obtain ⟨B,hB⟩ := TwoComponents.exists_induced_form R G.conjugation (E₀) K hP Z X
    G.cover.i f H hH G.subgroup G.cover.p G.lie hlie G.cover.cosets.det
    G.cover.cosets.signs G.cover.cosets.kernel G.cover.cosets.r G.reflection
    G.cover.cosets.negative G.cover.cosets.square
  exact ⟨B,two_summands_nondegenerate f.toLinearMap
    (f.toLinearMap.comp (Z.obj.compactAction G.cover.cosets.r)) hf H hH.2.2 B.toForm hB⟩

#print axioms full_form_or_indefinite

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
