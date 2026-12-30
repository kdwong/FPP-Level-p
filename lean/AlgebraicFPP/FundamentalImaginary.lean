import SharedGK.Modules.Basic
import AlgebraicFPP.FundamentalRootRestriction

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open SectionSix CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (h : ∀ T : D.h, T.val.val ∈ C.h)
local notation "j" => D.includeInCartan C h

/-- Within the chosen compact chamber one may take an imaginary element
regular for the full root system. All full roots then take real values. -/
theorem fundamental_imaginary (hD : D.HasKillingNorm)
    (he : C.h = D.fundamentalCentralizer) :
    ∃ U : D.h, σ U.val.val = -U.val.val ∧
      (∀ a : D.h.root, 0 < (a.val U).re ↔ 0 < (a.val D.positiveElement).re) ∧
      (∀ a : C.h.root, (a.val (j U)).re ≠ 0) ∧
      (∀ a : C.h.root, (a.val (j U)).im = 0) := by
  obtain ⟨T,hT,hp⟩ := D.regular_fundamental_element C h he
  have hs : P.StableCartan C := by
    intro X
    have hm : X.val ∈ D.fundamentalCentralizer := he ▸ X.property
    exact (show D.fundamentalCentralizer ≤ C.h from he.ge) (D.fundamental_adjoint hD ⟨_,hm⟩)
  obtain ⟨J,hJ⟩ := hD.1 T
  have hh : σ J.val.val = T.val.val := by rw [hJ,complexificationConjugation_involutive]
  have h₁ : σ (T-J : D.h).val.val = -(T-J : D.h).val.val := by
    change σ (T.val.val-J.val.val) = -(T.val.val-J.val.val)
    rw [map_sub,hh,← hJ,neg_sub]
  have h₂ : σ (Complex.I • (T+J) : D.h).val.val = -(Complex.I • (T+J) : D.h).val.val := by
    change σ (Complex.I • (T.val.val+J.val.val)) = -(Complex.I • (T.val.val+J.val.val))
    rw [complexificationConjugation_smul,map_add,hh,← hJ,add_comm J.val.val,Complex.conj_I,neg_smul]
  have val (a : D.h.root) : (a.val (T-J)).re = 2 * (a.val T).re := by
    have h := Complex.conj_eq_iff_im.mp (D.imaginary_root_real a h₂)
    let f := a.val.toLinear
    change (f (Complex.I • (T+J))).im = 0 at h
    change (f (T-J)).re = 2 * (f T).re
    simp only [map_smul,map_add,smul_eq_mul,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_add,Complex.add_re] at h
    rw [map_sub,Complex.sub_re]
    linarith
  have hv (a : C.h.root) :
      (a.val (j (T-J))).re ≠ 0 ∧ (a.val (j (T-J))).im = 0 := by
    let f := C.rootSystem.root a
    have had : P.adjointCartan C hs (j T) = j (-J) := by
      apply Subtype.ext
      change P.compactAdjoint T.val.val = -J.val.val
      rw [compact_star_eq,hJ]
    have hj : f (j (-J)) = conj (f (j T)) := by
      rw [← had]
      exact P.adjointCartan_root C hs a (j T)
    have hne : (f (j T)).re ≠ 0 := hT a
    change (f (j (T-J))).re ≠ 0 ∧ (f (j (T-J))).im = 0
    rw [sub_eq_add_neg,map_add,map_add,hj,Complex.add_re,Complex.conj_re,
      Complex.add_im,Complex.conj_im,add_neg_cancel,← two_mul]
    exact ⟨mul_ne_zero (by norm_num) hne,rfl⟩
  refine ⟨T-J,h₁,?_,fun a ↦ (hv a).1,fun a ↦ (hv a).2⟩
  intro a
  rw [val a,mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]
  exact hp a

end ClassicalFPP.CompactWeightData
