import AlgebraicFPP.SpinLineAction
import AlgebraicFPP.SpinSplitOrdinaryLine

/-! The standard intertwiners on the specified compact constituents
of the split spin family. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A} 
  (J₀ : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)

local notation "ξ₀" => pairedCovector J₀ (firstAxes c d) I
local notation "hξ" => pairedCovector_compact J₀ (firstAxes c d) I
local notation "N" => splitInduction P H K hP hreal hp
local notation "κ" => K.complexPoints

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

variable {X : HC.{0} ρP.pair} {x : Fin c → ℝ} {ε δ : ℕ}

variable {allowed : CompactType A → Prop}

theorem OrdinaryLineData.of_action
    (Z : Representations.{0} (splitLevi P H))
    (ν : Dual ℂ (splitQuotient (splitLevi P H)))
    (hJ : ∀ u, complexificationConjugation g₀ (J₀ (pairedBasis (c+d) c u)).val =
      (J₀ (pairedBasis (c+d) c u)).val)
    (hZ : finrank ℂ Z.V = 1) (D : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (hD : D.positiveElement.val = H)
    (hC : SpinLineCriterion N Z K (regularSplitData P H K hP hreal hp D hD) ν
      (splitFunctional P H ξ₀ hξ) hP ξ₀ d I μ allowed)
    (hχ : ∃ C₀ : PositiveCartan (ℂ ⊗[ℝ] g₀),
      C₀.HasRealInfinitesimalCharacter (ABPTV.inCoordinates ρP X).action)
    (hX : Simple X)
    (hsub : Representations.IsSubquotient (ABPTV.inCoordinates ρP X)
      (ordinaryRay N Z (splitLine N (regularSplitData P H K hP hreal hp D hD) ν
          (splitFunctional P H ξ₀ hξ)) origin))
    (ho : μ.Occurs (ABPTV.inCoordinates ρP X).coaction)
    (hframe : SpinLineAction (P := P) K J₀ μ allowed)
    (y : Fin c → ℂ) (hH : H = (J₀ (pairedElement (firstAxes c d) y)).val)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (hstd : SpinRayExchanges (P := P) K x I ε δ d X μ allowed
      (ordinaryRay N Z (splitLine N (regularSplitData P H K hP hreal hp D hD) ν
        (splitFunctional P H ξ₀ hξ)))) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  obtain ⟨V,g,m,hV,r,σ,F,G,z,w,Ω,hz,hw,rfl,⟨e⟩,⟨e'⟩,⟨u⟩,j,hj⟩ := hframe
  exact OrdinaryLineData.of_split H K hP hreal hp J₀ Z ν hJ hZ D hD hχ hX hsub ho
    r σ hz hw Ω e u e' j y (hH.trans (hj _).symm) hj hC hd hI hstd

end ClassicalFPP.SectionSeven
