import SharedGK.Modules.Basic
import AlgebraicFPP.CompactNormTransport
import AlgebraicFPP.CompactRealWeights

/-! Duality for the restriction of the Killing form to the compact Cartan. -/
noncomputable section
set_option Elab.async false
open Module
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option maxHeartbeats 520000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g} (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤
local notation "W" => Module.Dual ℂ D.h


variable {I : Type} [Fintype I] [DecidableEq I] (e : Basis I ℂ D.h)
    (hD : D.HasKillingNorm)
    (ho : ∀ i j : I, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (e i).val.val (e j).val.val = 0)
    (hr : ∀ i, D.RealOnImaginary (e.dualBasis i))

include ho in
theorem compact_axis_eval (j : I) (H : D.h) :
    κ H.val.val (e j).val.val =
      e.dualBasis j H * κ (e j).val.val (e j).val.val := by
  let F : Module.Dual ℂ D.h :=
    { toFun X := κ X.val.val (e j).val.val
      map_add' X Y := by
        change κ (X.val.val + Y.val.val) _ = _
        rw [map_add (κ),LinearMap.add_apply]
      map_smul' a X := by
        change κ (a • X.val.val) _ = _
        rw [map_smul,LinearMap.smul_apply]
        rfl }
  have he : F = (κ (e j).val.val (e j).val.val) • (e.dualBasis j) := by
    apply e.ext
    intro i
    change κ (e i).val.val (e j).val.val = _
    rw [LinearMap.smul_apply,smul_eq_mul,e.dualBasis_apply]
    by_cases h : i = j
    · subst i
      simp
    rw [ho i j h]
    simp [Ne.symm h]
  change F H = _
  rw [he,LinearMap.smul_apply,smul_eq_mul,mul_comm]


include ho hD hr in
theorem compact_dual_perp (i j : I) (hne : i ≠ j) :
    D.weightForm (e.dualBasis i) (e.dualBasis j) = 0 := by
  obtain ⟨c,_,ht⟩ := D.exists_killing_scale hD
  obtain ⟨H,hH,hμ⟩ := ht _ (hr i)
  obtain ⟨J,hJ,hν⟩ := ht _ (hr j)
  obtain ⟨V,hV,hq⟩ := ht _ (D.realOnImaginary_add (hr i) (hr j))
  have eq : V = H+J := by
    apply killing_ext hD
    intro T
    change _ = κ (H.val.val+J.val.val) T.val.val
    rw [←hV,map_add (κ),LinearMap.add_apply,LinearMap.add_apply,hH,hJ]
  have h₁ : e.dualBasis i J = 0 := by
    have h := hJ (e i)
    have hn := hH (e i)
    rw [compact_axis_eval D e ho,e.dualBasis_apply] at h hn
    simp [Ne.symm hne] at h hn
    have hd := h.resolve_right (right_ne_zero_of_mul (hn.symm.trans_ne one_ne_zero))
    simpa using hd
  have h₂ : e.dualBasis j H = 0 := by
    have h := hH (e j)
    have hn := hJ (e j)
    rw [compact_axis_eval D e ho,e.dualBasis_apply] at h hn
    simp [hne] at h hn
    have hd := h.resolve_right (right_ne_zero_of_mul (hn.symm.trans_ne one_ne_zero))
    simpa using hd
  rw [eq,map_add D.weightForm,LinearMap.add_apply,map_add,map_add,hμ,hν,
    D.symmetric.eq (e.dualBasis j) (e.dualBasis i),LinearMap.add_apply,
    map_add,map_add,h₁,h₂,zero_add,add_zero,Complex.add_re] at hq
  linarith

#print axioms compact_dual_perp
end ClassicalFPP.CompactWeightData
