import AlgebraicFPP.SpinCompactProduct
import ClassicalFPP.SectionSevenConstituent
import ClassicalFPP.SectionSevenEvaluation
import AlgebraicFPP.CompactRealization

/-! The two spin rows and the defining module on a common compact group. -/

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
open LieAlgebra
set_option quotPrecheck false
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {n c : ℕ} {P : CartanPair A g₀} [P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A)
local notation "κ" => K.complexPoints

private local instance (m : ℕ) : Module.Finite ℂ (standardSpace (Fin m)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin m) / 2))).ExteriorAlgebra

local notation "Cl₀" m:max => CliffordAlgebra (form (Fin m)) →ₐ[ℂ]
  End ℂ (standardSpace (Fin m))

/-- All three isomorphisms use the same covering group and the same
real linear coordinates on the noncompact summand. -/
def SpinLineAction (J₀ : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
    (μ : CompactType A) (allowed : CompactType A → Prop) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (c₀ : RationalRepresentation A V) (σ : CompactType A) (F : Cl₀ n) (G : Cl₀ c)
      (z w : ℂ) (Ω : SpinPairMap n c K.K),
    z*z = 1 ∧ w*w = 1 ∧ (allowed = fun τ ↦ τ.Occurs (compactTensor c₀ σ)) ∧
      Nonempty (Representation.Equiv ((typeAt κ μ).dual.comp Ω.p)
        ((Ω.first F z).tprod (Ω.second G w))) ∧
      Nonempty (Representation.Equiv ((typeAt κ σ).dual.comp Ω.p)
        ((Ω.first F (-z)).tprod (Ω.second G w))) ∧
      Nonempty (Representation.Equiv ((Representation.dual ((pointRepresentation c₀).comp κ)).comp Ω.p)
        Ω.small) ∧
      ∃ j : IntertwiningMap (Ω.large.tprod Ω.small)
        ((adjointAt κ P.pairCoordinates).comp Ω.p), ∀ v, j v = (J₀ v).val

end ClassicalFPP.SectionSeven
