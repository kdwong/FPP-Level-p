import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixOrdinaryData
import AlgebraicFPP.OrientedConstituents
import AlgebraicFPP.OrientedUniqueness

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

open ABPTV SectionFour

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : CompactRealization A)

/-- The compact multiplicity formula for a standard intertwining
integral in the ordered chamber. The ray is fixed by the inducing
coefficient and by the moving lines, independently of the constituent. -/
def HasLongProduct (I : Finset (Fin R.f)) (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P) (U : CompactType A) : Prop :=
  ∀ J : Ray → Representations.{0} P.pairCoordinates,
      (∀ t, (J t).IsIrreducible) →
      (∀ t, Representations.IsSubquotient (J t)
        (ordinaryRay N Z (splitLine N S (R.parameterAt E R.x) (R.lineDirection E I)) t)) →
      (∀ t, U.Occurs (J t).coaction) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ω : Representation ℂ K.K W),
      ∀ (T : R.Column I) (τ : CompactType A),
        Occurs (V := ↥(T.target K.complexPoints G).toSubmodule)
          (typeAt K.complexPoints τ) (T.target K.complexPoints G).toRepresentation →
        Nonempty (R.LongOperator I G.large (G.small.comp K.complexPoints) (typeAt K.complexPoints τ)
          (compactAt K.complexPoints (ordinaryRay N Z (splitLine N S
            (R.parameterAt E R.x) (R.lineDirection E I)) o)) ω
          (fun t ↦ compactAt K.complexPoints (J t)))

/-- It suffices to verify the long intertwining formula on the simple
constituents containing the given compact column. The existence of the
constituents, including their admissibility at singular parameters,
follows from the plane weights and compact reciprocity. -/
theorem deformedSeries_of_long
    (hI : R.Admissible I)
    (hP : P.AdjointDefinedOverReal)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (d : InducingWeight N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (hf : FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I))
    (U : CompactType A) (Y : InducingColumns N Z U G.small hP)
    (J₀ : Representations.{0} P.pairCoordinates) (hs : J₀.IsIrreducible)
    (h₀ : Representations.IsSubquotient J₀
      ((N.parameterFunctor (S.character (R.parameterAt E R.x)) P.preservesBracket).obj Z))
    (ho : U.Occurs J₀.coaction)
    (hL : HasLongProduct N Z S E K I D G U) :
    DeformedSeries N Z K.complexPoints S E D G U J₀ I := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  obtain ⟨T⟩ := hI.column
  obtain ⟨C, _⟩ := InducingColumns.coefficients N Z K.complexPoints Y K.separating K.regular
    (fun k ↦ ⟨(K.point k).ofConv, rfl⟩)
  obtain ⟨J, hJ, hirr, hadm, hsub, hu⟩ := oriented_constituents N Z S K
    (R.parameterAt E R.x) (R.lineDirection E I) hspan hi U Y.fibre C
    (Nat.zero_lt_of_lt T.i.isLt) J₀ hs h₀ ho
  obtain ⟨W, _, _, ω, hω⟩ := hL J hirr hsub hu
  exact .mk d hf J hJ hirr hadm hsub (fun t _ ↦ hu t) ω hω

end IntegralDatum
end ClassicalFPP.SectionSix
