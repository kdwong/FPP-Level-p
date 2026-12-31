import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneNormalizes
import AlgebraicFPP.PlaneSpreadMatrix
import AlgebraicFPP.PlaneRowConjugation

/-! The normalizer of the simultaneous rotation subgroup inside the compact Levi. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q ι)

open PlaneRotation RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (c : TauCeti.Comodule ℂ A (J → ℂ)) (a : TauCeti.Comodule ℂ B (ι → ℂ))
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

theorem skew_conj (X : Matrix J J ℂ) (M : Matrix ι ι ℂ) (he : X * P.E = P.E * M)
    (ht : X * P.T = P.T * M) (Y : Matrix ι ι ℂ) (hy : Yᵀ = -Y) :
    ∃ Z, Zᵀ = -Z ∧ P.spread Z = X * P.spread Y * Xᵀ := by
  have hz : (M * Y * Mᵀ)ᵀ = -(M * Y * Mᵀ) := by
    simp only [transpose_mul,transpose_transpose,hy,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have hh : ∀ V : Matrix ι ι ℂ, Vᵀ = -V → P.frame.gl V = P.spread V := P.skew
  exact ⟨_,hz,by rw [←hh _ hz,←hh _ hy,P.conjugate X M he ht]⟩

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (π : A →ₐc[ℂ] B) (hs : Function.Surjective π) (hb : AlgebraicPointsSeparate B)
    (hc : ∀ x : B, x*x=x → x=0 ∨ x=1)
    (hi : Function.Injective (deriv c))
    (ha : ∀ Y, (∃ D, deriv a D = Y) ↔ Yᵀ = -Y)
    (ht : ∀ D, deriv c (coordinateTangentMap π D) = P.spread (deriv a D))

include hs hb hc hi ha ht in
theorem normalizes_row (p : G A)
    (hx : ⁅P.frame.gl 1,array c p⁆ = 0)
    (hq : Q * array c p = array c p * Q)
    (ho : (array c p)ᵀ * array c p = 1)
    (q : G B) : ∃ q' : G B, pointPullback π q' = p * pointPullback π q * p⁻¹ := by
  refine normalizes π hs hb hc p ?_ q
  intro D
  obtain ⟨he,hT⟩ := P.action_rows _ hx hq
  obtain ⟨Z,hz,h⟩ := P.skew_conj _ _ he hT (deriv a D) ((ha _).mp ⟨D,rfl⟩)
  obtain ⟨E,rfl⟩ := (ha Z).mpr hz
  refine ⟨E,hi ?_⟩
  rw [ht,h,←ht,←deriv_conj,Matrix.mul_assoc,mul_eq_one_comm.mp ho,Matrix.mul_one]

#print axioms normalizes_row
end PairedFrame
end ClassicalFPP.OrdinaryGrading
