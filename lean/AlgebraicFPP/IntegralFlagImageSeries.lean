import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRetainedSeries
import AlgebraicFPP.IntegralFlagProduct

set_option Elab.async false

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open SectionFour SectionFive

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : ABPTV.CompactRealization A)

variable {m n ε δ : ℕ} {α : Weight m} {β : Weight n}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D₀ : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin m ⊕ Fin n) ℂ (Dual ℂ D₀.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}

/- The ordinary series of the retained factor is determined by the
original subquotient, its inducing axes, and the long integral formulas.
No family of irreducible subquotients is assumed. -/
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

theorem series_of_image [PreconnectedSpace K.K]
    (hα : Antitone α)
    (shape : R.HasShape (smallRow β (zeroLength α) ε δ) (zeroLength α) ε δ)
    (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hZ : Z.IsIrreducible) (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (Y : InducingAxes N Z G.small hP)
    (D' : CompactWeightData P)
    (e' : Basis (Fin (zeroLength α) ⊕ Fin (retainedRank β (zeroLength α) ε δ)) ℂ (Dual ℂ D'.h))
    (X₁ : RationalAction K.complexPoints G.large)
    (X₂ : RationalAction K.complexPoints (G.small.comp K.complexPoints))
    (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (left : RowOrder D'.positiveElement (fun i ↦ e' (.inl i)))
    (right : RowOrder D'.positiveElement (fun i ↦ e' (.inr i)))
    (large : LargeRowAxes e' X₁ (G.small.comp K.complexPoints) ε)
    (small : SmallRowAxes e' G.large X₂ δ)
    (r : D₀.h →ₗ[ℂ] D'.h)
    (cartan : TailCartan e e' (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ) r)
    (J₀ : Representations.{0} P.pairCoordinates)
    (hb : IntegralPlanes D₀ e)
    (F : RetainedPositions D₀ X μ (integralRows e α β) h23 D' r
      (integralRows e' (tailWeight α (SectionFive.zeroLength_le α))
        (smallRow β (zeroLength α) ε δ)) hP J₀)
    (hn : D'.HasKillingNorm)
    (hs : J₀.IsIrreducible)
    (h₀ : Representations.IsSubquotient J₀
      ((N.parameterFunctor (S.character (R.parameterAt E R.x)) P.preservesBracket).obj Z))
    (hd : ∀ I, R.Admissible I →
      InducingWeight N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (hf : ∀ I, R.Admissible I →
      FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (hL : ∀ I, R.Admissible I → ∀ U, D'.IsHighestWeight U
      (integralRows e' 0 (smallRow β (zeroLength α) ε δ)) →
        U.Occurs J₀.coaction → FixedImage (P := P) K G.large (G.small.comp K.complexPoints)
        (columnTypes (R := R) K G.large (G.small.comp K.complexPoints)) U I
        (ordinaryRay N Z (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I)))) :
    R.OrdinarySeries e X μ h23 α β ε δ := by
  refine series_of_positions N Z S E K hα shape hP h24 hZ hproj hspan hinter D G Y D' e'
    X₁ X₂ hr left right large small r cartan J₀ hb F hn hs h₀ hd hf ?_
  intro I hI U hU ho
  exact longProduct_of_axes N Z S E K hI hP hspan D G Y X₂ hr hn right small shape U hU
    (ordered_of_image N Z S E K D G U (hL I hI U hU ho))

#print axioms series_of_image
end IntegralDatum
end ClassicalFPP.SectionSix
