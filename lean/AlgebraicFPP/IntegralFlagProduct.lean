import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagImage
import AlgebraicFPP.OrientedStandardSeries

/-! Recovering Proposition 6.4 from the image, with the order fixed from the outset. -/
noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2048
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

open ABPTV SectionFour

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : CompactRealization A)


open CategoryTheory Representations

local notation "RAY" I:arg => ordinaryRay N Z
  (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I))


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

def columnTypes {A : Type} [CommRing A] [HopfAlgebra ℝ A] (K : CompactRealization A)
    (α : Representation ℂ K.K R.LargeSpace)
    (β : Representation ℂ K.K R.SmallSpace) (τ : CompactType A) : Prop :=
  ∃ n : ℕ, ∃ S : Subrepresentation (α.tprod (R.columnRepresentation β n)),
    Occurs (V := ↥S.toSubmodule) (typeAt K.complexPoints τ) S.toRepresentation

theorem ordered_of_image
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (U : CompactType A)
    (h : FixedImage (P := P) K G.large (G.small.comp K.complexPoints)
      (columnTypes (R := R) K G.large (G.small.comp K.complexPoints)) U I (RAY I)) :
    HasOrderedProduct N Z S E K I D G U := by
  obtain ⟨Y,op,hi,hμ,W,_,_,ω,p,q,hf⟩ := h
  exact ⟨Y,op,hi,hμ,W,inferInstance,inferInstance,ω,p,q,fun T τ hτ ↦
    hf τ ⟨T.op.degree R.odd.card,T.target K.complexPoints G,hτ⟩⟩

#print axioms ordered_of_image
end IntegralDatum
end ClassicalFPP.SectionSix
