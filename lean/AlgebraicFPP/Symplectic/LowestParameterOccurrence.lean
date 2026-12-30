import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ParameterOccurrence

/-! Lowest compact types of an ordinary induction from the compact restriction criterion. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

variable {A₀ B g₀ l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

variable (χ : PairCharacter N.parabolicData.parabolicPair)

variable (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)

theorem isLowest_of_parameter_occurs
    (Z : Representations.{0} M)
    (D : CompactWeightData P) (δ : CompactType A₀) (μ : Module.Dual ℂ D.h)
    (hδ : D.IsHighestWeight δ μ)
    (ho : ∀ σ : CompactType A₀, P.ParameterOccurs M N χ r Z σ)
    (hn : letI := corestrictRationalComodule r.toCoalgHom δ.action
          letI := Z.coaction
          ∃ f : Hom ℂ B (Fin δ.dim → ℂ) Z.V, f ≠ 0)
    (hcost : ∀ (σ : CompactType A₀) ν, D.IsHighestWeight σ ν →
      letI := corestrictRationalComodule r.toCoalgHom σ.action
      letI := Z.coaction
      ∀ f : Hom ℂ B (Fin σ.dim → ℂ) Z.V, f ≠ 0 → D.cost μ ≤ D.cost ν) :
    D.IsLowest (P.ordinaryMember M N χ Z).coaction δ := by
  refine ⟨(ho δ).mpr hn, μ, hδ, ?_⟩
  intro σ ν hσ hν
  obtain ⟨f,hf⟩ := (ho σ).mp hσ
  exact hcost σ ν hν f hf

end ClassicalFPP.CartanPair
