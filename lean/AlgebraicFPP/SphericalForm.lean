import AlgebraicFPP.FixedLineQuotient
import ClassicalFPP.PairFormScaling

/-! Normalization on the spherical line in an irreducible quotient. -/

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV

variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) l} (R : P.Presentation)

open RationalComodule Representation

open SectionFour
namespace ABPTV

variable {γ : PairConjugation P} {X J : HC.{0} R.pair}

/-- A surviving fixed vector spanning the fixed subspace before taking
the quotient has nonzero norm under any nondegenerate invariant form. -/
theorem fixed_quotient_norm_ne_zero
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
    (q : X ⟶ J) (hq : Function.Surjective (GK.linear q.hom))
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate)
    (u : X.obj.V) (hu : ∀ k, X.obj.compactAction k u = u)
    (hline : ∀ x : X.obj.V, (∀ k, X.obj.compactAction k x = x) → ∃ a : ℂ, x = a • u)
    (hne : GK.linear q.hom u ≠ 0) :
    H.toForm (GK.linear q.hom u) (GK.linear q.hom u) ≠ 0 := by
  intro h
  apply hne
  apply hH.1
  intro w
  obtain ⟨v,rfl⟩ := hq w
  exact (fixed_quotient_row R ha q H u hu hline 0 (fun _ _ ↦ rfl) h.symm v).symm

/-- There is a unique real scaling which makes the value at the
specified nonisotropic vector equal to one. -/
theorem unique_real_normalization
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm γ)
    (u : J.obj.V) (hu : H.toForm u u ≠ 0) :
    ∃! r : ℝ, (pairFormRealScale H r).toForm u u = 1 := by
  have he : ((H.toForm u u).re : ℂ) = H.toForm u u :=
    Complex.conj_eq_iff_re.mp (H.hermitian.eq u u)
  refine ⟨(H.toForm u u).re⁻¹,?_,?_⟩
  · change (((H.toForm u u).re⁻¹ : ℝ) : ℂ) * H.toForm u u = 1
    rw [Complex.ofReal_inv,he,inv_mul_cancel₀ hu]
  · intro s hs
    rw [pairFormRealScale_apply] at hs
    apply Complex.ofReal_injective
    rw [Complex.ofReal_inv,he]
    exact mul_right_cancel₀ hu (hs.trans (inv_mul_cancel₀ hu).symm)

end ABPTV
end ClassicalFPP
