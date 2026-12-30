import AlgebraicFPP.OrthogonalCutTangents

/-! Fixed vectors of the Cartan involution in a block are precisely the
directions lifted from the generated compact subgroup. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

private theorem fixed_preimage {A g g' X : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] [LieRing g'] [LieAlgebra ℂ g']
    (P : CartanPair A g) (L : LieSubalgebra ℂ (ℂ ⊗[ℝ] g))
    (j : X → L) (r : X → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hi : ∀ t, (j t).val = P.inclusion (r t))
    (hr : ∀ D, P.inclusion D ∈ L → ∃ t, r t = D)
    (hL : ∀ x, x ∈ L → complexificationLieEquiv P.theta x ∈ L)
    (f : L ≃ₗ⁅ℂ⁆ g') (θ' : g' → g')
    (ht : ∀ x y : L, y.val = complexificationLieEquiv P.theta x.val → f y = θ' (f x))
    (Z : g') (hz : θ' Z = Z) :
    ∃ t, f (j t) = Z := by
  let x := f.symm Z
  let y : L := ⟨complexificationLieEquiv P.theta x.val, hL _ x.property⟩
  have hx : f x = Z := f.apply_symm_apply _
  have he : y = x := f.injective ((ht x y rfl).trans
    ((congrArg θ' hx).trans (hz.trans hx.symm)))
  have hh : x.val ∈ P.k := (cartan_compact_iff_complexTheta_fixed P _).mpr
    (congrArg Subtype.val he)
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hh
  obtain ⟨D,hD⟩ := hh
  change P.inclusion D = x.val at hD
  obtain ⟨t,ht'⟩ := hr D (hD.symm ▸ x.property)
  have hj : j t = x := Subtype.ext ((hi t).trans ((congrArg P.inclusion ht').trans hD))
  exact ⟨t,(congrArg f hj).trans hx⟩


include C K hP hk in
theorem fixed_factor_range (M : GKCoordinates (ℂ ⊗[ℝ] A₁) (L₁))
    (hi : ∀ t, (M.inclusion t).val = P.inclusion (coordinateTangentMap (restrict (U₁)) t))
    {g' : Type} [LieRing g'] [LieAlgebra ℂ g']
    (f : (L₁) ≃ₗ⁅ℂ⁆ g') (θ' : g' → g')
    (ht : ∀ x y : L₁, y.val = complexificationLieEquiv P.theta x.val → f y = θ' (f x))
    (Z : g') (hz : θ' Z = Z) : ∃ t, f (M.inclusion t) = Z :=
  fixed_preimage (X := AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁))
    P (L₁) M.inclusion (coordinateTangentMap (restrict (U₁))) hi
    (fun D hD ↦ (C.tangent_iff K hP hk D).mpr hD) C.cartan_block f θ' ht Z hz

end OrthogonalCut
end ClassicalFPP.CompactFactor
