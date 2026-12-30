import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedSortedAxes
import AlgebraicFPP.OrientedOrderedStandard

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 555000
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


/-- In a fixed ordering it is enough to normalize on one realization
of the prescribed lowest compact type. The same image then works for
every realization of this weight. -/
theorem longProduct_of_one_column
    {u s ε δ : ℕ} {D' : CompactWeightData P}
    {e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D'.h)} {lam : Weight s}
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (Y : InducingAxes N Z G.small hP)
    (X₂ : RationalAction K.complexPoints (G.small.comp K.complexPoints))
    (hr : G.small = pointRepresentation (B := ℂ ⊗[ℝ] A) (V := R.SmallSpace) X₂.action)
    (hD : D'.HasKillingNorm)
    (ord : RowOrder D'.positiveElement (fun i ↦ e (.inr i)))
    (small : SmallRowAxes e G.large X₂ δ)
    (shape : R.HasShape lam u ε δ)
    (h : ∃ U₀, D'.IsHighestWeight U₀ (integralRows e 0 lam) ∧
      HasSortedProduct N Z S E K I D G U₀)
    (U : CompactType A) (hU : D'.IsHighestWeight U (integralRows e 0 lam)) :
    HasLongProduct N Z S E K I D G U := by
  obtain ⟨U₀,hU₀,h₀⟩ := h
  have L := longProduct_of_sorted_axes N Z S E K hI hP hspan D G Y X₂ hr
    hD ord small shape U₀ hU₀ h₀
  letI := U₀.action
  letI := U.action
  obtain ⟨g,hg⟩ := D'.same_highest_equiv K.algebraicPoints
    (connected_coordinates K.complexPoints K.separating K.regular)
    (D'.compact_root_action hD) hU₀ hU
  intro J hJ hs ho
  refine L J hJ hs ?_
  intro t
  letI := (J t).coaction
  obtain ⟨f,hf⟩ := ho t
  refine ⟨f.comp g, fun hz ↦ hf ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hg.surjective y
  exact LinearMap.congr_fun hz x

end IntegralDatum
end ClassicalFPP.SectionSix

#print axioms ClassicalFPP.SectionSix.IntegralDatum.longProduct_of_one_column
