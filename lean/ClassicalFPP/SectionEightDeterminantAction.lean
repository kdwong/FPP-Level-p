import ClassicalFPP.SectionEightResidualTrace
import ClassicalFPP.SectionEightCoroot
import ClassicalFPP.CartanFunctionalExt

/-! Extension of the determinant differential from the diagonal to
the compact Lie algebra. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule SectionSix
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)
local notation "T" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "E" j:arg => C.splitPositive hd j
local notation "F" j:arg => C.splitNegative hd j
local notation "A₀" j:arg => C.splitAxis hd j

variable (t : ℂ)

theorem determinant_diagonal (H : D.h) :
    C.determinantTrace t ((H : P.k) : 𝔤) = t * ∑ i, C.coords H i := by
  have he : tracePair L (V₀) ((H : P.k) : 𝔤) =
      2 * ∑ i, C.coords C.scalarElement i * C.coords H i := C.diagonal_trace C.scalarElement H
  simp only [C.scalarElement_coord,one_mul] at he
  rw [determinantTrace,LinearMap.smul_apply,he,smul_eq_mul,← mul_assoc,
    div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem determinant_bracket (Y Z : P.k) : C.determinantTrace t (⁅Y,Z⁆ : P.k).val = 0 := by
  have he := tracePair_bracket L Y.val Z.val (V₀)
  have hb : ⁅Y.val,V₀⁆ = 0 := by rw [← lie_skew,C.scalarElement_central,neg_zero]
  rw [tracePair_symm L _ (V₀),hb,map_zero,LinearMap.zero_apply,neg_zero] at he
  change C.determinantTrace t ⁅Y.val,Z.val⁆ = 0
  rw [determinantTrace,LinearMap.smul_apply,he,smul_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- An action which is the determinant differential on the diagonal
has the same scalar formula on the entire compact algebra. -/
theorem determinant_action (ρ : P.k →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : ∀ (H : D.h) (v : V), ρ H.val v = (t * ∑ i, C.coords H i) • v)
    (Y : P.k) (v : V) : ρ Y v = C.determinantTrace t Y.val • v := by
  let k : P.k →ₗ[ℂ] Module.End ℂ V :=
    ((C.determinantTrace t).comp P.k.incl.toLinearMap).smulRight LinearMap.id
  have he : ρ.toLinearMap = k := by
    apply eq_of_cartan D.h
    · intro H Z
      change ρ ⁅H.val,Z⁆ = 0
      rw [LieHom.map_lie,Ring.lie_def]
      ext w
      rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,h,h,map_smul,sub_self]
      <;> rfl
    · intro H Z
      change C.determinantTrace t (⁅H.val,Z⁆ : P.k).val • (LinearMap.id : Module.End ℂ V) = 0
      rw [C.determinant_bracket,zero_smul]
    intro H
    ext w
    change ρ H.val w = C.determinantTrace t ((H : P.k) : 𝔤) • w
    rw [C.determinant_diagonal,h]
  exact congrArg (fun f : P.k →ₗ[ℂ] Module.End ℂ V ↦ f Y v) he

end ClassicalFPP.SectionEight.StarCoordinates
