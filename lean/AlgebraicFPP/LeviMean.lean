import AlgebraicFPP.LeviPullback
import ClassicalFPP.SectionTenMean
import ClassicalFPP.SectionTenStabilizerCover

/-! Ascent of linear reductivity to the compact Levi above the covering. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
open SectionTen RationalComodule WithConv
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {A A' B B' g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
  [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {P' : CartanPair A' g}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')]
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {ha' : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A')}
  {p : (ambient P' ha').CompactMap (ambient P ha)} (c : CentralQuotient p)
  (Q : ProperThetaStableParabolic P B) (Q' : ProperThetaStableParabolic P' B')
  (e : (Q.grading : ℂ ⊗[ℝ] g) = (Q'.grading : ℂ ⊗[ℝ] g))

local notation "r" => pointPullback Q.restriction (F := ℂ)
local notation "s" => pointPullback Q'.restriction (F := ℂ)

include c e in
theorem leviReductiveUp (hb : IsLinearlyReductive.{0} B) : IsLinearlyReductive.{0} B' := by
  obtain ⟨u,hu,hm⟩ := leviPointCover c Q Q' e
  let _ := finiteType_levi Q
  let _ := finiteType_levi Q'
  let _ := c.finite
  let _ := Fintype.ofFinite p.hom.ker
  have hv (z : p.hom.ker) : ∃ y : Points B', (s) y = z.val := by
    apply (levi_point_iff (p := p) Q Q' e z.val).mpr
    exact ⟨1, (map_one _).trans (show p.hom z.val = 1 from z.property).symm⟩
  choose v hv using hv
  refine reductive_of_regular_mean
    (fun x y h ↦ (affine B).separates (fun k ↦ h k.ofConv))
    (fun x y h ↦ (affine B').separates (fun k ↦ h k.ofConv)) u hu v ?_ hb
  intro a
  obtain ⟨f,rfl⟩ := Q'.restriction_surjective a
  obtain ⟨b,hb⟩ := c.mean_regular f
  refine ⟨Q.restriction b,fun x ↦ ?_⟩
  change (ambient P ha).group.point ((r) (u x)) b = _
  rw [← hm,hb]
  refine congrArg _ (Finset.sum_congr rfl (fun i _ ↦ ?_))
  rw [← hv i, ← map_mul]
  rfl

include c e in
theorem leviReductive_iff : IsLinearlyReductive.{0} B' ↔ IsLinearlyReductive.{0} B :=
  ⟨leviReductiveDown c Q Q' e, leviReductiveUp c Q Q' e⟩

end ClassicalFPP.ABPTV
