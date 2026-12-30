import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.Symplectic.NormalizedCoefficient

/-! The evaluation map of the unitary principal series and its separation property. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The composite of the two counits is equivariant for the Borel
and detects endomorphisms of the inducing Levi module. -/
theorem principal_evaluation (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    ∃ (W : Representations.{0} Q.borelPair) (f : Z.V →ₗ[ℂ] W.V),
      Q.HasInducingCharacter W ∧
      (∀ x y, f (Z.action (LieSubalgebra.inclusion Q.borel_le x) y) = W.action x (f y)) ∧
      ∀ T : Module.End ℂ Z.V, (∀ x y, T (Z.action x y) = Z.action x (T y)) →
        (∀ y, f (T y) = 0) → T = 0 := by
  obtain ⟨W,M,e,hW,hM,he⟩ := hZ
  obtain ⟨b,hb⟩ := hM.separating
  refine ⟨W,b.comp e,hW,?_,?_⟩
  · intro x y
    exact (congrArg b (he.1.1 (LieSubalgebra.inclusion Q.borel_le x) y)).trans (hb.1.1 x (e y))
  intro T ht h₀
  let U := Q.leviPairPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap U.injective
  have hT := intertwines_of_lie Q.connected Z Z T ht
  let L := restrictCompact Q.splitCompactRestriction Z
  have he' : L.Intertwines M e :=
    (restrictCompact_intertwines_iff Q.splitCompactRestriction Z M e).mpr he.1
  have hF : L.Intertwines M (e.comp T) :=
    intertwines_comp he' (restrictCompact_map Q.splitCompactRestriction hT)
  have he₀ : e.comp T = 0 := hb.2 L _ hF h₀
  exact he.map_ext hT (intertwines_zero Z Z) (he₀.trans (LinearMap.comp_zero e).symm)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
