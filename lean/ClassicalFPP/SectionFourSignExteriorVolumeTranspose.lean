import ClassicalFPP.SectionFourSignExteriorTensorPairing
import ClassicalFPP.RationalFiniteDual

/-! The linear map to the finite contragredient defined by the two volumes. -/

noncomputable section

open Module WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b c d : ℕ}
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V)
local notation "Y" => E[a] ⊗[ℂ] E[b]
local notation "W" => E[c] ⊗[ℂ] E[d]

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) : AddCommGroup (E[i] ⊗[ℂ] E[j]) :=
  TensorProduct.addCommGroup

/-- The complementary-volume pairing, linear in the second exterior tensor. -/
def signExteriorTensorVolumeTranspose
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) :
    W →ₗ[ℂ] Module.Dual ℂ Y :=
  (signExteriorTensorVolumePair ω η).dualMap.comp (Module.Dual.eval ℂ W)

@[simp]
theorem signExteriorTensorVolumeTranspose_apply
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) (w : W) (y : Y) :
    signExteriorTensorVolumeTranspose ω η w y = signExteriorTensorVolumePair ω η y w :=
  rfl

/-- The two volume factors identify the second exterior action with
its image in the contragredient of the first exterior action. -/
theorem signExteriorTensorVolumeTranspose_colinear (hA : AlgebraicPointsSeparate A)
    (h1 : Module.finrank ℂ V = a + d) (h2 : Module.finrank ℂ V = b + c)
    (ω : Module.Dual ℂ E[a + d]) (η : Module.Dual ℂ E[b + c]) :
    (signExteriorTensorVolumeTranspose ω η).rTensor A ∘ₗ
      (centralNativeExteriorTensorDetInverse n c d).coact =
        (finiteDual (centralNativeExteriorTensorDetInverse n a b) hA).coact ∘ₗ
          signExteriorTensorVolumeTranspose ω η := by
  apply colinear_of_algebraicPoints hA
  intro p w
  apply LinearMap.ext
  intro y
  let q : WithConv (A →ₐ[ℂ] ℂ) := toConv p
  change signExteriorTensorVolumeTranspose ω η
    (atPoint p (centralNativeExteriorTensorDetInverse n c d) w) y =
    atPoint q.ofConv (finiteDual (centralNativeExteriorTensorDetInverse n a b) hA)
      (signExteriorTensorVolumeTranspose ω η w) y
  rw [finiteDual_atPoint]
  simp only [signExteriorTensorVolumeTranspose_apply]
  have h := signExteriorTensorVolumePair_atPoint h1 h2 ω η q⁻¹ y w
  have he : (q⁻¹⁻¹).ofConv = p := congrArg WithConv.ofConv (inv_inv q)
  rw [he] at h
  exact h.symm

end ClassicalFPP.SectionFour
