import SharedGK.Modules.Basic
import AlgebraicFPP.UnitarySignatureFixed
import AlgebraicFPP.CompactColumnInvolution

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix SectionSix
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q

open Langlands.HarishChandra ABPTV.ScalarCircle
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g}
  {ρ : Representation ℂ K (Fin (p+q) → ℂ)}
  {f : g →ₗ⁅ℂ⁆ Matrix (Fin (p+q)) (Fin (p+q)) ℂ}

/-- Conjugation by a unitary matrix preserving the two blocks
commutes with the real form of the special unitary Lie algebra. -/
theorem specialUnitary_conjugate
    (hρ : IsGKModule H ρ (columns f))
    (hblock : ∀ t, arrayOf (ρ t) ∈ UnitarySection.compact (UnitarySection.row p q))
    (k : K) (hu : arrayOf (ρ k) ∈ unitary (UnitaryMatrixLie p q))
    (σ : g → g) (hσ : ∀ x, f (σ x) = -((J) * (f x).conjTranspose * (J))) (x : g) :
    f (H.adjoint k (σ x)) = f (σ (H.adjoint k x)) := by
  have h₀ := arrayOf_unitary_inverse ρ k hu
  have h₁ : (arrayOf (ρ k)).conjTranspose = arrayOf (ρ k⁻¹) := by
    rw [h₀,conjTranspose_conjTranspose]
  have ha := (signature_commutes _ (hblock k)).symm.eq
  have hb := (signature_commutes _ (hblock k⁻¹)).eq
  rw [array_conjugation hρ,hσ,hσ,array_conjugation hρ,conjTranspose_mul,
    conjTranspose_mul,← h₀,h₁]
  calc
    _ = -((arrayOf (ρ k) * (J)) * (f x).conjTranspose * ((J) * arrayOf (ρ k⁻¹))) := by
      simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    _ = _ := by rw [ha,hb]; simp only [Matrix.mul_assoc]

end ClassicalFPP.CompactFactor
