import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedOrdinarySeries
import AlgebraicFPP.OrientedColumnWeight
import ClassicalFPP.SectionSixConnectedCenter

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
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

open SectionFour SectionFive

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : ABPTV.CompactRealization A)

variable [PreconnectedSpace K.K]

/-- The inducing axes give the signed copy for any chosen representative
of the lowest compact type. No deformation of the compact type is needed. -/
theorem deformedSeries_of_axes
    {u s ε δ : ℕ} {D' : CompactWeightData P}
    {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D'.h)} {lam : Weight s}
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (d : InducingWeight N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (hf : FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (Y : InducingAxes N Z G.small hP)
    (X₂ : RationalAction K.complexPoints (G.small.comp K.complexPoints))
    (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (hD : D'.HasKillingNorm)
    (ord : RowOrder D'.positiveElement (fun i ↦ e (.inr i)))
    (small : SmallRowAxes e G.large X₂ δ)
    (shape : R.HasShape lam u ε δ)
    (U : CompactType A) (hU : D'.IsHighestWeight U (integralRows e 0 lam))
    (J₀ : Representations.{0} P.pairCoordinates) (hs : J₀.IsIrreducible)
    (h₀ : Representations.IsSubquotient J₀
      ((N.parameterFunctor (S.character (R.parameterAt E R.x)) P.preservesBracket).obj Z))
    (ho : U.Occurs J₀.coaction)
    (hL : HasLongProduct N Z S E K I D G U) :
    DeformedSeries N Z K.complexPoints S E D G U J₀ I := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨T⟩ := hI.column
  obtain ⟨V, hV, ⟨L⟩⟩ := InducingAxes.lowest N Z K.complexPoints Y X₂ hr
    G.orthogonal K.separating K.regular ord small (Nat.zero_lt_of_lt T.i.isLt) shape
  obtain ⟨L'⟩ := InducingColumns.of_same_weight N Z L hD K.algebraicPoints
    (connected_coordinates K.complexPoints K.separating K.regular) hV hU
  exact deformedSeries_of_long N Z S E K hI hP hspan hi D G d hf U L' J₀ hs h₀ ho hL

end IntegralDatum
end ClassicalFPP.SectionSix
