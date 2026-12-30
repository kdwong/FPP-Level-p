import SharedGK.Modules.Basic
import AlgebraicFPP.SymplecticIntegration
import AlgebraicFPP.IntegratedMatrixCoordinates
import ClassicalFPP.SectionFiveExchangePlaneEmbedding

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
open SectionFive
attribute [local instance] isKilling_sp
set_option maxHeartbeats 560000

variable {n : ℕ}

local notation "𝔥" => minusculeCartan (I := Fin (n + 1))
local notation "𝔰" => LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] (P : CartanPair A g)

theorem integratesFinite_symplectic_indices {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (K : CompactRealization A)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp I ℂ)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (I ⊕ I → ℂ))
    (hd : letI := c
          ∀ D, minusculeDefiningLieHom (e (P.inclusion D)) = lieAction _ D) :
    IntegratesFinite P := by
  classical
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
  let p := Fintype.equivFinOfCardEq hr
  let u := Equiv.sumCongr p p
  exact integratesFinite_symplectic P K hc (e.trans (symplecticCoordinateLieEquiv p))
    (transport c (LinearEquiv.funCongrLeft ℂ ℂ u))
    (fun D ↦ reindex_differential u c D (e (P.inclusion D)).val (hd D))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
