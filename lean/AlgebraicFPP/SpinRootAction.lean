import SharedGK.Modules.Basic
import AlgebraicFPP.SpinAxisAction
import ClassicalFPP.InfinitesimalCharacter

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Module ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2300
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {I A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {B : Basis I ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => DiagonalLaurentCoordinate I

namespace SpinTorus
variable (R : SpinTorus D B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Nonempty I]

/-- The common half-turn fixes the entire Lie algebra if every root
is integral on the compact axes. The zero weight is included. -/
theorem adjoint_fixed (C : PositiveCartan (𝔤)) (b : I → C.h)
    (he : ∀ i, (b i).val = (B i).val.val)
    (hi : ∀ (a : C.h.root) i, ∃ m : ℤ, a.val (b i) = (m : ℂ)) :
    ∀ X, atPoint R.z P.adjoint X = X := by
  letI := P.adjoint
  let S := LinearMap.ker (atPoint R.z P.adjoint - LinearMap.id)
  suffices ⊤ ≤ S by
    intro X
    have h := LinearMap.mem_ker.mp (this (show X ∈ (⊤ : Submodule ℂ (𝔤)) from trivial))
    exact sub_eq_zero.mp h
  have hs := congrArg LieSubmodule.toSubmodule
    (LieModule.iSup_genWeightSpace_eq_top' ℂ C.h (𝔤))
  simp only [LieSubmodule.iSup_toSubmodule,LieSubmodule.top_toSubmodule] at hs
  rw [← hs]
  refine iSup_le fun a X hX ↦ ?_
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  apply R.on_integral P.adjoint X (fun i ↦ a (b i))
  · intro i
    have h := P.adjoint_differential (P.compactTangentEquiv (B i)) X
    rw [P.compactTangentEquiv_inclusion,← he i] at h
    exact h.trans (IsKilling.lie_eq_smul_of_mem_rootSpace hX (b i))
  · intro i
    by_cases ha : a.IsNonZero
    · exact hi ⟨a,by simpa [LieSubalgebra.root] using ha⟩ i
    · have hz : a.IsZero := not_not.mp ha
      exact ⟨0,by rw [hz.eq,Pi.zero_apply,Int.cast_zero]⟩

end SpinTorus
end ClassicalFPP.SectionSeven
