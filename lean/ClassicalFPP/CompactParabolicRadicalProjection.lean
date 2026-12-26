import ClassicalFPP.CompactParabolicCochainKernel

noncomputable section

open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => Q.q.comap P.k.incl
local notation "N" => P.k.comap Q.u.incl

/-- The radical component is a retraction of the compact nilradical inclusion. -/
theorem compactParabolicRadicalPart_inclusion (x : N) :
    Q.compactParabolicRadicalPart (Q.compactRadicalInParabolic x) = x := by
  let y : Q.q := ⟨x.val.val, Q.radical_le_parabolic x.val.property⟩
  have hy : Q.projection y = 0 := (Q.projection_kernel y).mpr x.val.property
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val - (Q.projection y : 𝔤) = x.val.val
  rw [hy]
  simp only [ZeroMemClass.coe_zero, sub_zero]

/-- The differentiated compact Levi is contained in the compact parabolic. -/
theorem compactLeviTangent_le_compactParabolic
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    Q.compactLeviTangent hC ≤ Q.q.comap P.k.incl := by
  intro x hx
  change x ∈ (Q.compactLeviTangent hC).toSubmodule at hx
  rw [Q.compactLeviTangent_toSubmodule hC] at hx
  exact Q.levi_le_parabolic hx

/-- The radical retraction annihilates the differentiated compact Levi. -/
theorem compactParabolicRadicalPart_eq_zero_of_tangent
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (x : L)
    (hx : (x : P.k) ∈ Q.compactLeviTangent hC) : Q.compactParabolicRadicalPart x = 0 := by
  change (x : P.k) ∈ (Q.compactLeviTangent hC).toSubmodule at hx
  rw [Q.compactLeviTangent_toSubmodule hC] at hx
  let a : Q.l := ⟨x.val.val, hx⟩
  let y := compactIntersectionIncl (P := P) Q.q x
  have he : y = LieSubalgebra.inclusion Q.levi_le_parabolic a := Subtype.ext rfl
  have hy : Q.projection y = a := by rw [he, Q.projection_levis]
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val - (Q.projection y : 𝔤) = 0
  rw [hy]
  exact sub_self _

end ClassicalFPP.ProperThetaStableParabolic
