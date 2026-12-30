import SharedGK.Modules.Basic
import AlgebraicFPP.RegularTensorImage
import AlgebraicFPP.SignatureRealTensor

/-! Both orientations of the real tensor coordinates give a split
element with trivial compact centralizer. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

open Module SectionSeven.Axes

variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K

variable {c d : ℕ} (y : Fin c → ℂ) (hd : d ≤ 1) (hy : ∀ i, y i ≠ 0)
  (hs : Function.Injective fun i ↦ y i * y i)
local notation "b₀" => pairedBasis (c+d) c
local notation "v₀" => pairedElement (firstAxes c d) y
local notation "T" e:max => signatureRealTensor P hθ e

include hd hy hs in
theorem firstTensor_regular (u : Fin (c+d) ≃ L₁) (v : Fin c ≃ L₂)
    (Y : P.k) (hY : ⁅((T (Equiv.prodCongr u v)) v₀).val,Y.val⁆ = 0) :
    Y.val = 0 := by
  refine regularRectangle_centralizer P hθ _ ?_ Y hY
  exact regular_tensor_image u v y ((signatureRectangle P).comp
    (T (Equiv.prodCongr u v)).toLinearMap)
    (fun a i ↦ signatureRealTensor_rectangle P hθ (Equiv.prodCongr u v) (a,i)) hd hy hs

include hd hy hs in
theorem secondTensor_regular (u : Fin (c+d) ≃ L₂) (v : Fin c ≃ L₁)
    (Y : P.k) (hY : ⁅((T ((Equiv.prodCongr u v).trans (Equiv.prodComm _ _))) v₀).val,Y.val⁆ = 0) :
    Y.val = 0 := by
  let e := (Equiv.prodCongr u v).trans (Equiv.prodComm _ _)
  let S := ((Matrix.transposeLinearEquiv L₁ L₂ ℂ ℂ).toLinearMap.comp
    (signatureRectangle P)).comp (T e).toLinearMap
  have h (a : Fin (c+d)) (i : Fin c) :
      S ((b₀) (a,i)) = Matrix.single (u a) (v i) 1 := by
    change (signatureRectangle P ((T e) ((b₀) (a,i)))).transpose = _
    rw [signatureRealTensor_rectangle,Matrix.transpose_single]
    rfl
  have hr : RegularRectangle (signatureRectangle P ((T e) v₀)).transpose :=
    regular_tensor_image u v y S h hd hy hs
  have h' := hr.transpose
  rw [Matrix.transpose_transpose] at h'
  exact regularRectangle_centralizer P hθ _ h' Y hY

end ClassicalFPP.SectionSix
