import AlgebraicFPP.Symplectic.DominantParameter
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.HCSectionThree
import AlgebraicFPP.SpinReduction
import AlgebraicFPP.ChamberParameter
import AlgebraicFPP.CompactTorusLattice
import AlgebraicFPP.GeneralLowest
import ClassicalFPP.ExternalBottomLayer

/-! Passage from a statement at a chosen compact type and Cartan
to a statement about the given genuine module. -/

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

namespace ClassicalFPP.SectionSeven

variable {I A₀ g : Type} [Fintype I] [DecidableEq I]
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A₀ g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {e : Basis I ℂ D.h}
  (R : SpinTorus D e) (J : PositiveCartan (ℂ ⊗[ℝ] g))

/-- Conditions at a chosen module, lowest type and dominant
infinitesimal character of a compatible Cartan. -/
abbrev AtLowest (D : CompactWeightData P) :=
  ∀ {X : HC.{0} ρP.pair}
    {μ : CompactType A₀} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (_ : BottomLayerCartan D Q),
    (ABPTV.inCoordinates ρP X).IsIrreducible → D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ → Q.C.DominantRealParameter → Prop

def ValidAtLowest (W : AtLowest D) : Prop :=
  ∀ {X : HC.{0} ρP.pair}
      {μ : CompactType A₀} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
      (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
      (Λ : Q.C.DominantRealParameter), R.Genuine X →
      ∀ H : ABPTV.InvariantHermitianForm ρP X, H.Nondegenerate →
      HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter → W Q C hi hlow Λ →
      ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X → Λ.OutsideFPP →
      IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)

def GivenAtLowest (W : AtLowest D) : Prop :=
  ∀ (X : HC.{0} ρP.pair)
      (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) (_ : R.Genuine X) (_ : ABPTV.IsHermitian ρP X)
      (Λ : J.DominantRealParameter) (_ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
      (_ : ¬ ABPTV.HasProperWeaklyGoodRangeRealization ρP X)
      (μ : CompactType A₀) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ),
      ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
        (Q : ProperThetaStableParabolic P B) (T : Q.ambientPair.Presentation),
        letI := T
        ∃ C : BottomLayerCartan D Q, ∀ ν : Q.C.DominantRealParameter,
          ν.centralCharacter = Λ.centralCharacter → W Q C hi hlow ν

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]

theorem genuine_of_lowest (W : AtLowest D)
    (aux : ValidAtLowest R W) (hs : GivenAtLowest R J W) :
    ABPTV.GenuineAssertion R.z D J := by
  intro X H Λ hi hg hH hχ hno hout
  letI : Nontrivial X.obj.V := hi.1
  obtain ⟨μ,hlow⟩ := D.exists_lowest (ABPTV.inCoordinates ρP X).coaction
  obtain ⟨B,hB,hHopf,Q,T,C,series⟩ := hs X hi hg ⟨H,hH⟩ Λ hχ hno μ hlow
  letI := T
  obtain ⟨ν,hν,_⟩ := PositiveCartan.existsUnique_dominantParameter Q.C Λ
  exact aux Q C hi hlow ν hg H hH (by rw [hν]; exact hχ)
    (series ν hν) hno ((PositiveCartan.outside_iff_of_same_character hν).mpr hout)

end ClassicalFPP.SectionSeven
