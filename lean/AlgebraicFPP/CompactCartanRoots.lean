import AlgebraicFPP.HermitianGeneralized
import AlgebraicFPP.CompactPair
import ClassicalFPP.CartanHermitianCore
import Mathlib.Algebra.Lie.Weights.Chain

/-! Compact root spaces for a Cartan subalgebra defined over the real form.
The ambient Lie algebra is semisimple. Its compact subalgebra may have a centre. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP.CompactWeightData
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} (D : CompactWeightData P)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g

private theorem pos (x : P.k) (hx : x ≠ 0) :
    0 < (P.cartanHermitianForm x.val x.val).re :=
  P.cartanHermitianForm_positive x.val (fun h ↦ hx (Subtype.ext h))

private theorem adjoint_symmetric {H : P.k} (hH : σ H.val = -H.val) (x y : P.k) :
    P.cartanHermitianForm (⁅H,x⁆ : P.k).val y.val =
    P.cartanHermitianForm x.val (⁅H,y⁆ : P.k).val := by
  rw [P.cartanHermitianForm_compact, P.cartanHermitianForm_compact]
  change -killingForm ℂ 𝔤 (σ ⁅H.val,x.val⁆) y.val =
    -killingForm ℂ 𝔤 (σ x.val) ⁅H.val,y.val⁆
  rw [LieHom.map_lie,hH,neg_lie,map_neg,LinearMap.neg_apply,neg_neg]
  exact LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 H.val (σ x.val) y.val

/-- An imaginary element of the compact Cartan acts by the root value. -/
theorem imaginary_action {a : D.h → ℂ} {v : P.k} (hv : v ∈ rootSpace D.h a)
    {H : D.h} (hH : σ H.val.val = -H.val.val) : ⁅H.val,v⁆ = a H • v := by
  have he : v ∈ (ad ℂ P.k H.val).maxGenEigenspace (a H) :=
    (genWeightSpace_le_genWeightSpaceOf P.k H a) hv
  exact eigen_of_symmetric P.cartanHermitianForm P.k.incl.toLinearMap (ad ℂ P.k H.val)
    (pos (P := P)) (adjoint_symmetric (H := H.val) hH) he

theorem imaginary_root_real (a : D.h.root) {H : D.h} (hH : σ H.val.val = -H.val.val) :
    conj (a.val H) = a.val H := by
  obtain ⟨v,hv,h0⟩ := a.val.exists_ne_zero
  exact eigenvalue_eq_conj_of_symmetric P.cartanHermitianForm P.k.incl.toLinearMap (ad ℂ P.k H.val)
    (pos (P := P)) (adjoint_symmetric (H := H.val) hH) h0 (D.imaginary_action hv hH)

variable (hD : D.HasKillingNorm)
include hD

/-- Every generalized root space of the compact Lie algebra is an eigenspace. -/
theorem compact_root_action (a : Module.Dual ℂ D.h) {v : P.k}
    (hv : v ∈ rootSpace D.h (a : D.h → ℂ)) (H : D.h) : ⁅H.val,v⁆ = a H • v := by
  obtain ⟨J,hJ⟩ := hD.1 H
  have he : σ J.val.val = H.val.val := by rw [hJ,complexificationConjugation_involutive]
  have h₁ := D.imaginary_action hv (H := H-J) (by
    change σ (H.val.val-J.val.val) = -(H.val.val-J.val.val)
    rw [map_sub, he, ← hJ, neg_sub])
  have h₂ := D.imaginary_action hv (H := Complex.I • (H+J)) (by
    change σ (Complex.I • (H.val.val+J.val.val)) = -(Complex.I • (H.val.val+J.val.val))
    rw [complexificationConjugation_smul,map_add, he, ← hJ,add_comm J.val.val,
      Complex.conj_I, neg_smul])
  change ⁅H.val-J.val,v⁆ = a (H-J) • v at h₁
  change ⁅Complex.I • (H.val+J.val),v⁆ = a (Complex.I • (H+J)) • v at h₂
  rw [smul_lie,map_smul,smul_assoc] at h₂
  have h₃ := (smul_right_injective P.k Complex.I_ne_zero) h₂
  rw [sub_lie,map_sub,sub_smul] at h₁
  rw [add_lie,map_add,add_smul] at h₃
  apply smul_right_injective P.k (show (2:ℂ) ≠ 0 by norm_num)
  change (2 : ℂ) • ⁅H.val,v⁆ = (2 : ℂ) • (a H • v)
  rw [two_smul,two_smul]
  calc
    _ = (⁅H.val,v⁆ - ⁅J.val,v⁆) + (⁅H.val,v⁆ + ⁅J.val,v⁆) := by abel
    _ = _ := by rw [h₁,h₃]; abel

theorem compact_commute (H J : D.h) : ⁅H.val,J.val⁆ = 0 := by
  have hj : J.val ∈ rootSpace D.h (0 : D.h → ℂ) :=
    toLieSubmodule_le_rootSpace_zero ℂ P.k D.h J.property
  exact (D.compact_root_action hD 0 hj H).trans (zero_smul ℂ _)

/-- A regular element has precisely the prescribed compact Cartan as centralizer. -/
theorem centralizer (v : D.h) (hv : ∀ a : D.h.root, a.val v ≠ 0) (z : P.k) :
    z ∈ D.h ↔ ⁅v.val,z⁆ = 0 := by
  constructor
  · intro hz
    exact D.compact_commute hD v ⟨z,hz⟩
  · let W : LieSubmodule ℂ D.h P.k := {
      toSubmodule := LinearMap.ker (ad ℂ P.k v.val)
      lie_mem := by
        intro y b hb
        change ⁅v.val,b⁆ = 0 at hb
        change ⁅v.val,⁅y.val,b⁆⁆ = 0
        rw [leibniz_lie,D.compact_commute hD v y,hb,zero_lie,lie_zero,add_zero] }
    suffices he : W.toSubmodule ≤ D.h.toSubmodule from fun h ↦ he (show z ∈ W from h)
    have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
    rw [hd, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α b hb ↦ ?_
    change ⁅v.val,b⁆ = 0 ∧ b ∈ rootSpace D.h α at hb
    by_cases hα : α.IsZero
    · have hb' := hb.2
      rw [(Weight.coe_eq_zero_iff α).mpr hα, rootSpace_zero_eq] at hb'
      exact hb'
    have ha := hv ⟨α,by simpa [LieSubalgebra.root] using hα⟩
    have he : ⁅v.val,b⁆ = α v • b := D.compact_root_action hD α.toLinear hb.2 v
    have h0 := (smul_eq_zero.mp (he.symm.trans hb.1)).resolve_left ha
    rw [h0]
    exact D.h.zero_mem

end ClassicalFPP.CompactWeightData
