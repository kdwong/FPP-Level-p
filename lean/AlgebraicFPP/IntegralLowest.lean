import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.GenuineLowest
import AlgebraicFPP.Main

/-! The first-level assertion for integral compact weights,
expressed on the algebraic Harish–Chandra category. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven


variable {A₀ g : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A₀ g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (J : PositiveCartan (ℂ ⊗[ℝ] g))

def ValidIntegral (W : AtLowest D) : Prop :=
  ∀ {X : HC.{0} ρP.pair}
      {μ : CompactType A₀} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
      (Λ : Q.C.DominantRealParameter),
      ∀ H : ABPTV.InvariantHermitianForm ρP X, H.Nondegenerate →
      HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter → W Q C hi hlow Λ →
      ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X → Λ.OutsideFPP →
      IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)

def GivenIntegral (W : AtLowest D) : Prop :=
  ∀ (X : HC.{0} ρP.pair)
      (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) (_ : ABPTV.IsHermitian ρP X)
      (Λ : J.DominantRealParameter) (_ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
      (_ : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X)
      (μ : CompactType A₀) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ),
      ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
        (Q : ProperThetaStableParabolic P B) (T : Q.ambientPair.Presentation),
        letI := T
        ∃ C : BottomLayerCartan D Q, ∀ ν : Q.C.DominantRealParameter,
          ν.centralCharacter = Λ.centralCharacter → W Q C hi hlow ν

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

theorem firstLevel_of_lowest (W : AtLowest D)
    (aux : ValidIntegral (D := D) W) (hs : GivenIntegral (D := D) J W) :
    ABPTV.PresentedFirstLevelAssertion (T := ρP) D J := by
  intro X H Λ hi hH hχ hno hout
  let : Nontrivial X.obj.V := hi.1
  obtain ⟨μ,hlow⟩ := D.exists_lowest (ABPTV.inCoordinates ρP X).coaction
  obtain ⟨B,hB,hHopf,Q,T,C,series⟩ := hs X hi ⟨H,hH⟩ Λ hχ hno μ hlow
  letI := T
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q.C Λ
  exact aux Q C hi hlow ν H hH (by rw [hν]; exact hχ)
    (series ν hν) hno ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)

end ClassicalFPP.SectionSix
