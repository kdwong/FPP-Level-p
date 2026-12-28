import ClassicalFPP.CompactNilradicalCoefficientTensor

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "W" => fun r ↦ Module.Dual ℂ (E r)
local notation "A" => Q.compactRadical_transverseExteriorDualAction
local notation "F" => fun r ↦ dualTensorHomEquiv ℂ (E r) X.V

private local instance exteriorFinite (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

variable (hB : AlgebraicPointsSeparate B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "S" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s ≤ z.re}
local notation "H" => Q.transverseExteriorDualHigherSubmodule hB hC

private theorem diagonal_tensor_filtration
    {D V M : Type*} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M]
    (S₀ : Submodule ℂ D) (H₀ : Submodule ℂ S₀) (a : Module.End ℂ D) (b : Module.End ℂ V)
    (e : D ⊗[ℂ] V →ₗ[ℂ] M) (c : Module.End ℂ M)
    (he : ∀ z, e (a.rTensor V z + b.lTensor D z) = c (e z))
    (ha : ∀ f : S₀, ∃ g : S₀, (g : D) = a f.val ∧ H₀.mkQ g = 0) :
    let j := e.comp (S₀.subtype.rTensor V)
    let q := H₀.mkQ.rTensor V
    ∃ d : Module.End ℂ (S₀ ⊗[ℂ] V),
      j.comp d = c.comp j ∧
      q.comp d = (b.lTensor (S₀ ⧸ H₀)).comp q := by
  let a₀ : Module.End ℂ S₀ := (a.comp S₀.subtype).codRestrict S₀ (by
    intro f
    obtain ⟨g, he, _⟩ := ha f
    exact he ▸ g.property)
  have hk (f : S₀) : (a₀ f : D) = a f.val := rfl
  have hq (f : S₀) : H₀.mkQ (a₀ f) = 0 := by
    obtain ⟨g, he, hz⟩ := ha f
    exact (congrArg H₀.mkQ (Subtype.ext he.symm)).trans hz
  let δ := a₀.rTensor V + b.lTensor S₀
  let k := S₀.subtype.rTensor V
  have hcomm : k.comp δ = (a.rTensor V + b.lTensor D).comp k := by
    apply TensorProduct.ext'
    intro f v
    simp only [k, δ, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, Submodule.subtype_apply, hk]
  refine ⟨δ, LinearMap.ext fun z ↦ ?_, ?_⟩
  · change e (k (δ z)) = c (e (k z))
    exact (congrArg e (LinearMap.congr_fun hcomm z)).trans (he (k z))
  · apply TensorProduct.ext'
    intro f v
    simp only [δ, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, hq, TensorProduct.zero_tmul, zero_add]

set_option maxHeartbeats 1000000 in
/-- On a filtered transverse exterior coefficient tensored with the ambient
module, the compact nilradical action induces the action on the ambient
factor alone after taking the graded quotient of the exterior factor. -/
theorem compactRadicalCochainCoefficient_filtration_action (r : ℕ) (s : ℝ) (x : N) :
    let _ := cD r
    let _ := (S r s).instComodule
    let j := (F r).toLinearMap.comp ((S r s).carrier.subtype.rTensor X.V)
    let q := (H r s).carrier.mkQ.rTensor X.V
    let b := X.action (Q.u.incl x)
    ∃ d : Module.End ℂ ((S r s) ⊗[ℂ] X.V),
      j.comp d = (Q.compactRadicalCochainCoefficient X r x).comp j ∧
      q.comp d = (b.lTensor ((S r s) ⧸ (H r s).carrier)).comp q :=
    let _ := cD r
    let _ := (S r s).instComodule
    diagonal_tensor_filtration (S r s).carrier (H r s).carrier (A r x)
      (X.action (Q.u.incl x)) (F r).toLinearMap (Q.compactRadicalCochainCoefficient X r x)
      (Q.compactRadicalCochainCoefficient_tensor X r x)
      (Q.compactRadical_transverseExteriorDualGrade_zero hB hC r s x)

end ClassicalFPP.ProperThetaStableParabolic
