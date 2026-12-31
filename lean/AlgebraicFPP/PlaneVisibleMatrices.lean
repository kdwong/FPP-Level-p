import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneVisibleLine
import AlgebraicFPP.PlaneShortBracket
import ClassicalFPP.SectionSevenRestriction

/-! Pairing the short root vector with the infinitesimal displacement on a paired plane. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)
local notation "G" => ℂ ⊗[ℝ] g

open Axes
open scoped ComplexConjugate
variable {I J : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (E : Basis I ℂ D.h) (p : I × Bool ↪ J) (c : J) (hc : ∀ z, c ≠ p z)
    (L : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix J J ℂ) (hi : Function.Injective L)
    (ht : ∀ i, L ((E i : P.k).val) = turn p i)

include hi ht in
theorem weight_of_turns (ν : Dual ℂ D.h) (z : G)
    (h : ∀ i, ⁅turn p i,L z⁆ = ν (E i) • L z) :
    ∀ X : D.h, ⁅(X : P.k).val,z⁆ = ν X • z := by
  let d := ((LieAlgebra.ad ℂ (G)).toLinearMap.flip z).comp (P.k.incl.comp D.h.incl).toLinearMap
  have he : d = ν.smulRight z := by
    refine E.ext fun i ↦ hi ?_
    change L ⁅(E i : P.k).val,z⁆ = L (ν (E i) • z)
    rw [LieHom.map_lie,ht,map_smul,h]
  exact fun X ↦ LinearMap.congr_fun he X

include C hi ht hc in
theorem visible_matrices (hr : finrank ℂ D.h = finrank ℂ Q.C.h)
    (i j : I) (hne : i ≠ j) (hj : 0 < (E.dualBasis j D.positiveElement).re)
    (hL : ∀ X s t, L (complexificationConjugation g X) s t = conj (L X s t))
    (ζ : Dual ℂ (G)) (hζ : ∀ X, ζ (complexificationConjugation g X) = conj (ζ X))
    (Z : G) (hZ : L Z = pair p i j) (hz : ζ Z ≠ 0)
    (u : Bool → P.k) (hu : ∀ a, L (u a).val = skewUnit c (p (j,a))) :
    Visible D (E.dualBasis i) ζ := by
  let ω := ⁅(u false).val + Complex.I • (u true).val,Z⁆
  let Y : P.k := -(u false) + Complex.I • (u true)
  have hω : L ω = extended p c i := by
    unfold ω
    rw [LieHom.map_lie,map_add,map_smul,hu,hu,hZ]
    exact bracket_axis p c hc i j hne
  have hY : L Y.val = short p c j := by
    change L (-(u false).val + Complex.I • (u true).val) = _
    rw [map_add,map_neg,map_smul,hu,hu,PlaneEnd.skew_neg c,PlaneEnd.skew_neg c,short,
      neg_neg,smul_neg,sub_eq_add_neg]
  have hν : E.dualBasis i ≠ 0 := E.dualBasis.ne_zero i
  refine visible_of_rank C hr _ _ _ hν hj ω Y ?_ ?_ ?_
  · apply weight_of_turns E p L hi ht
    intro k
    rw [hω,extended_weight p c hc,E.dualBasis_apply_self]
    split <;> simp_all only [one_smul,zero_smul,ite_true,ite_false,eq_comm]
  · have h₁ : ∀ X : D.h, ⁅(X : P.k).val,Y.val⁆ = (-E.dualBasis j) X • Y.val := by
      apply weight_of_turns E p L hi ht
      intro k
      rw [hY,short_weight p c hc,LinearMap.neg_apply,E.dualBasis_apply_self]
      split <;> simp_all only [one_smul,zero_smul,neg_smul,neg_zero,ite_true,ite_false,eq_comm]
    exact fun X ↦ Subtype.ext (h₁ X)
  · let b := ⁅Y.val,ω⁆
    have hb : L b = pair p i j + Complex.I • cross p i j := by
      exact (L.map_lie Y.val ω).trans (by rw [hY,hω,short_action p c hc i j hne])
    have hs : b + complexificationConjugation g b = (2:ℂ) • Z := by
      apply hi
      rw [map_add,map_smul,hZ]
      ext s t
      rw [Matrix.add_apply,hL,hb]
      exact short_real_part p i j s t
    intro h
    change ζ b = 0 at h
    have hv := congrArg ζ hs
    rw [map_add,hζ,h,map_zero,zero_add,map_smul,smul_eq_mul] at hv
    exact (mul_ne_zero two_ne_zero hz) hv.symm

#print axioms visible_matrices
end ClassicalFPP.SectionSeven.LeadingTerm
