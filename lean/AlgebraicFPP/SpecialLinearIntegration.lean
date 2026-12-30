import SharedGK.Modules.Basic
import AlgebraicFPP.LinearPrincipalMinors
import AlgebraicFPP.IntegratedCartanAction
import AlgebraicFPP.TypeACartan

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionNine
set_option maxHeartbeats 680000

variable {L I : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [Fintype I] [DecidableEq I] {C : PositiveCartan L}

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] (P : CartanPair A g)

/-- For a real form of the special linear Lie algebra, it suffices
that its natural representation integrate on the compact subgroup. -/
theorem integratesFinite_typeA (K : CompactRealization A)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ L)
    (M : MatrixRealization L I)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (I → ℂ))
    (hd : letI := c
          ∀ D, (M.φ (e (P.inclusion D))).toLin' = lieAction (I → ℂ) D) :
    IntegratesFinite P := by
  let C := M.positive 0
  apply integratesFinite_of_fundamental P K hc e C.h C.positiveElement C.regular C.rootBase
    (fun i ↦ (C.rootBase_isPos_iff _).mp (RootPairing.Base.isPos_of_mem_support i.property))
  exact occursOn_linear_column (M.coordinates 0) (e.toLieHom.comp P.inclusion) c hd

end InvariantDifferentials
end ABPTV
end ClassicalFPP
