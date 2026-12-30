import SharedGK.Modules.Basic
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.RealPointHermitianAlgebraic
import AlgebraicFPP.ScalarCircleCompactConjugation

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open Matrix
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [Group K] {n : ℕ}
  (e : K ≃* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
local notation "γ" => CoordinateConjugation.complexification A
local notation "I" => Fin n

def realPointsIn : WithConv (A →ₐ[ℝ] ℝ) →* K :=
  e.symm.toMonoidHom.comp (complexPointHom A)

def compactSigma : K →* K :=
  (e.trans ((γ).pointEquiv.trans e.symm)).toMonoidHom

theorem compactSigma_apply (k : K) :
    e (compactSigma e k) = (γ).point (e k) :=
  e.apply_symm_apply _

theorem compactSigma_real (k : WithConv (A →ₐ[ℝ] ℝ)) :
    compactSigma e (realPointsIn e k) = realPointsIn e k := by
  apply e.injective
  rw [compactSigma_apply]
  change (γ).point (e (e.symm (toConv (complexPoint A k.ofConv)))) =
    e (e.symm (toConv (complexPoint A k.ofConv)))
  rw [e.apply_symm_apply,complexificationConjugation_fixed_realPoint]

theorem arrayOf_unitary_inverse (ρ : Representation ℂ K (Fin n → ℂ)) (k : K)
    (h : arrayOf (ρ k) ∈ unitary (Matrix I I ℂ)) :
    arrayOf (ρ k) = (arrayOf (ρ k⁻¹))ᴴ := by
  have hinv : (arrayOf (ρ k))ᴴ = arrayOf (ρ k⁻¹) := by
    have t : arrayOf (ρ k) * arrayOf (ρ k⁻¹) = 1 := by
      unfold arrayOf
      rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]
    calc
      (arrayOf (ρ k))ᴴ = (arrayOf (ρ k))ᴴ * (arrayOf (ρ k) * arrayOf (ρ k⁻¹)) := by
        rw [t,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,show (arrayOf (ρ k))ᴴ * arrayOf (ρ k) = 1 from h.1,
        Matrix.one_mul]
  rw [← hinv,conjTranspose_conjTranspose]

/-- A rational action which is unitary on a separating family of real points
has compact conjugation on all complex points. -/
theorem conjugation_of_real_points (ρ : Representation ℂ K (Fin n → ℂ))
    (hsep : SeparatingPointFamily (fun k : A →ₐ[ℝ] ℝ ↦ complexPoint A k))
    (hreg : ∀ i j, ∃ a : ℂ ⊗[ℝ] A, ∀ k, (e k).ofConv a = arrayOf (ρ k) i j)
    (hr : ∀ k, arrayOf (ρ (realPointsIn e k)) ∈ unitary (Matrix I I ℂ)) :
    CompactConjugation ρ (compactSigma e) := by
  intro k
  ext i j
  obtain ⟨a,ha⟩ := hreg i j
  obtain ⟨b,hb⟩ := hreg j i
  have step (u : K) :
      arrayOf (ρ (compactSigma e u)) i j = (arrayOf (ρ u⁻¹))ᴴ i j ↔
      (e u).ofConv ((γ).equiv a) = (e u).ofConv (HopfAlgebra.antipode ℂ b) := by
    rw [← ha, compactSigma_apply, CoordinateConjugation.point_apply,
      Matrix.conjTranspose_apply,← hb,map_inv]
    exact (star_injective : Function.Injective (star : ℂ → ℂ)).eq_iff
  apply (step k).mpr
  apply congrArg (e k).ofConv
  apply hsep
  intro f
  have t := (step (realPointsIn e (toConv f))).mp (by
    rw [compactSigma_real, arrayOf_unitary_inverse ρ _ (hr _)])
  change (e (e.symm (toConv (complexPoint A f)))).ofConv _ =
    (e (e.symm (toConv (complexPoint A f)))).ofConv _ at t
  rwa [e.apply_symm_apply] at t

end ABPTV.ScalarCircle
end ClassicalFPP
