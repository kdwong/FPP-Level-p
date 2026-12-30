import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPointWeights
import ClassicalFPP.CompactTypeHighestComparison
import AlgebraicFPP.CompactCartanRoots

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open RationalComodule Representations

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

theorem PointWeight.unique
    (hK : ∀ e : (B), e * e = e → e = 0 ∨ e = 1) (hD : D.HasKillingNorm)
    {p : (B) →ₐ[ℂ] ℂ} {μ : Λ} {z w : ℂ}
    (h : D.PointWeight hA p μ z) (h' : D.PointWeight hA p μ w) : z = w := by
  obtain ⟨δ,hδ,hz⟩ := PointWeight.simple D hA h
  obtain ⟨τ,hτ,hw⟩ := PointWeight.simple D hA h'
  letI := δ.action
  letI := τ.action
  obtain ⟨f,hf⟩ := D.same_highest_equiv hA hK (D.compact_root_action hD) hδ hτ
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨v,hv⟩ := exists_ne (0 : Fin δ.dim → ℂ)
  have hn : f.toLinearMap v ≠ 0 :=
    fun e ↦ hv (hf.1 (e.trans f.toLinearMap.map_zero.symm))
  have he := atPoint_natural p f.toLinearMap f.2 v
  rw [hw,hz,map_smul] at he
  exact smul_left_injective ℂ hn he.symm

end ClassicalFPP.CompactWeightData
