import ClassicalFPP.SectionFourNestedCompactDegree
import ClassicalFPP.CompactLeviTangentDimension

/-! The actual relative middle degree in the normalized induction-in-stages formula. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
local notation "g" => ℂ ⊗[ℝ] g₀

/-- The actual compact Levi tangent image in the ambient Lie algebra
is precisely the intersection of the Levi and ambient compact algebras. -/
theorem parabolic_compactLevi_inclusion_range (Q : ProperThetaStableParabolic P B₂) [Q.ambientPair.Presentation]
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    LinearMap.range (Q.l.incl.toLinearMap.comp Q.leviPair.inclusion.toLinearMap) =
      Q.l.toSubmodule ⊓ P.k.toSubmodule := by
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨(Q.leviPair.inclusion D).property, ?_⟩
    have he : (Q.leviPair.inclusion D : g) =
        ((Q.compactLieAtLeviGroup hC).inclusion D : g) :=
      (DFunLike.congr_fun Q.levi_inclusion D).trans
        (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D).symm
    change (Q.leviPair.inclusion D : g) ∈ P.k
    rw [he]
    exact ((Q.compactLieAtLeviGroup hC).inclusion D).property
  · intro hx
    let y : P.k := ⟨x, hx.2⟩
    have hy : y ∈ Q.compactLeviTangent hC := by
      change y ∈ (Q.compactLeviTangent hC).toSubmodule
      rw [show (Q.compactLeviTangent hC).toSubmodule = Q.compactLeviSubspace from
        Q.compactLeviTangent_toSubmodule hC]
      exact hx.1
    obtain ⟨D, hD⟩ := hy
    refine ⟨D, ?_⟩
    exact (DFunLike.congr_fun Q.levi_inclusion D).trans
      ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D).symm.trans
        (congrArg Subtype.val hD))

namespace NestedNormalizedParabolicData
variable {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation] {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)

/-- The relative degree defined from the actual radical embedding and
actual compact inclusion equals the dimension of the same compact
nilradical embedded in the original ambient algebra. -/
theorem relative_degree_eq_embedded
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    N.relative.degree = Module.finrank ℂ
      ↥((Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule) := by
  let j := Q₂.l.incl.toLinearMap
  let R := LinearMap.range N.relative.radicalEmbedding
  let K := LinearMap.range Q₂.leviPair.inclusion.toLinearMap
  have hR : R.map j = Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule := by
    change (LinearMap.range N.relative.radicalEmbedding).map Q₂.l.incl.toLinearMap = _
    rw [← LinearMap.range_comp]
    exact N.radical_eq
  have hK : K.map j = Q₂.l.toSubmodule ⊓ P.k.toSubmodule := by
    change (LinearMap.range Q₂.leviPair.inclusion.toLinearMap).map Q₂.l.incl.toLinearMap = _
    rw [← LinearMap.range_comp]
    exact parabolic_compactLevi_inclusion_range Q₂ hC
  have hm : (R ⊓ K).map j = (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule) ⊓ P.k.toSubmodule := by
    rw [Submodule.map_inf j Subtype.val_injective, hR, hK]
    ext x
    simp only [Submodule.mem_inf]
    tauto
  change Module.finrank ℂ ↥(R ⊓ K) = _
  rw [← hm]
  exact (Submodule.equivMapOfInjective j Subtype.val_injective (R ⊓ K)).finrank_eq

/-- The actual middle-degree identity for normalized induction in stages,
deduced from the genuine nilradical decomposition and tangent comparison. -/
theorem degree_add (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hu : Q₂.u ≤ Q₁.u)
    (hsplit : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔
      (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    Q₁.degree = Q₂.degree + N.relative.degree :=
  (nested_compact_degree_add Q₁ Q₂ N.parabolic_le hu hsplit).trans
    (congrArg (fun m ↦ Q₂.degree + m) (N.relative_degree_eq_embedded hC).symm)

end NestedNormalizedParabolicData
end ClassicalFPP.SectionFour
