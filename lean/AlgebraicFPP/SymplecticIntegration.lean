import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedCartanAction
import AlgebraicFPP.SymplecticPrincipalMinors
import ClassicalFPP.SectionFiveMinusculePositive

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

/-- In type C it suffices that the defining representation integrate
on the proposed compact factor. Each fundamental representation then
occurs in an exterior power, including at the last node. -/
theorem integratesFinite_symplectic (K : CompactRealization A)
    (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ 𝔰)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin (n+1) ⊕ Fin (n+1) → ℂ))
    (hd : letI := c
          ∀ D, minusculeDefiningLieHom (e (P.inclusion D)) = lieAction _ D) :
    IntegratesFinite P := by
  obtain ⟨b,s,H,hs,hpos,hreg,hp⟩ := exists_minusculePositiveAlgebra n
  apply integratesFinite_of_fundamental P K hc e 𝔥 H hreg b
    (fun i ↦ (hpos i.val).mp (RootPairing.Base.isPos_of_mem_support i.property))
  intro i
  rw [symplectic_fundamental_coordinate b s hs i]
  exact occursOn_symplectic_column (e.toLieHom.comp P.inclusion) c hd H hp (s i)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
