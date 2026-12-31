import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalDualAxes
import AlgebraicFPP.PlaneKillingParameter
import AlgebraicFPP.PairedCovector

/-! The derivative of the moving parameter in the basis of a split Cartan. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 172000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u


open SectionSeven SectionSeven.SignedOrder SectionSeven.Axes
namespace IsFlag
variable {H : ℂ ⊗[ℝ] g} {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {L : GKCoordinates B W} [pL : L.Presentation] {F : NormalizedData P.pairCoordinates L}
    (D : IsFlag P u H F)
local notation "κ" => killingForm ℂ (G)
local notation "q" => F.parabolicData.parabolic
local notation "π" => F.parabolicData.projection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (E : DualAxes P u W ι)

variable {c n : ℕ}
    (J : ((Fin n → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
    (e : Fin c ↪ Fin n)
    (B₁ : DualAxes P u W (Fin c))

local notation "b₀" => pairedBasis n c

theorem DualAxes.direction
    (hm : ∀ i l k, B₁.coordinates (J ((b₀) (l,k))).val i =
      if i = k ∧ e i = l then 1 else 0)
    (I : Finset (Fin c)) :
    (SplitMatrices.parameter 1 (slope I)).comp B₁.coordinates = pairedCovector J e I := by
  let ζ := (SplitMatrices.parameter 1 (slope I)).comp B₁.coordinates
  let η := pairedCovector J e I
  let w := P.p.subtype.comp J.toLinearMap
  have he : ζ.comp w = η.comp w := by
    apply (b₀).ext
    rintro ⟨l,k⟩
    change SplitMatrices.parameter 1 (slope I) (B₁.coordinates (J ((b₀) (l,k))).val) =
      pairedCovector J e I (J ((b₀) (l,k))).val
    rw [pairedCovector_matrix,SplitMatrices.parameter,LinearMap.sum_apply,Finset.sum_eq_single k]
    · simp only [LinearMap.smul_apply,LinearMap.proj_apply,hm,SignedOrder.slope,smul_eq_mul]
      by_cases hk : k ∈ I <;> by_cases hl : e k = l <;> simp [hk,hl]
    · intro i _ hi
      simp only [LinearMap.smul_apply,LinearMap.proj_apply,hm,hi,false_and,if_false,smul_zero]
    · simp
  apply LinearMap.ext
  intro X
  have hx : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨k,hk,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  have h₁ : ζ k = 0 := by
    change SplitMatrices.parameter 1 (slope I) (B₁.coordinates (⟨k,hk⟩ : P.k).val) = 0
    rw [B₁.compact,map_zero]
  have h₂ : η k = 0 := pairedCovector_compact J e I ⟨k,hk⟩
  change ζ (k+z) = η (k+z)
  rw [map_add,h₁,map_add,h₂]
  obtain ⟨t,ht⟩ := J.surjective ⟨z,hz⟩
  have hw : w t = z := congrArg Subtype.val ht
  rw [← hw]
  exact congrArg (0 + ·) (LinearMap.congr_fun he t)

#print axioms DualAxes.direction
end IsFlag
end ClassicalFPP.OrdinaryGrading
