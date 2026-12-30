import AlgebraicFPP.RegularSplitCartan
import ClassicalFPP.OrdinaryElementCentralizer
import ClassicalFPP.DegreeZeroParabolicIdeals

/-! A split element with zero compact infinitesimal stabilizer is regular.
Its centralizer is abelian and is its own normalizer. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction.SRV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

variable (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  (hz : ∀ Y : P.k, ⁅H,Y.val⁆ = 0 → Y.val = 0)

local notation "T" => elementCentralizer H
local notation "θ" => complexificationLieEquiv P.theta

include hp hz in
theorem split_centralizer_noncompact (X : T) : X.val ∈ P.p := by
  have hk : θ X.val + X.val ∈ P.k := by
    apply (cartan_compact_iff_complexTheta_fixed P _).mpr
    rw [map_add,parabolic_complexTheta_involutive (P := P),add_comm]
  have hx : ⁅H,X.val⁆ = 0 := X.property
  have h := congrArg (θ) hx
  rw [LieEquiv.map_lie,hp,neg_lie,map_zero,neg_eq_zero] at h
  apply (cartan_noncompact_iff_complexTheta_neg (P := P) X.val).mpr
  exact eq_neg_of_add_eq_zero_left (hz ⟨_,hk⟩ (by
    change ⁅H,θ X.val + X.val⁆ = 0
    exact (lie_add H (θ X.val) X.val).trans ((congrArg₂ (· + ·) h hx).trans (zero_add _))))

include hp hz in
theorem split_centralizer_abelian : IsLieAbelian (T) := by
  constructor
  intro X Y
  have hk := ProperThetaStableParabolic.lie_mem_compact_of_noncompact
    (split_centralizer_noncompact P H hp hz X) (split_centralizer_noncompact P H hp hz Y)
  exact Subtype.ext (hz ⟨_,hk⟩ (⁅X,Y⁆ : T).property)

include hr hp hz in
theorem split_centralizer_cartan : (T).IsCartanSubalgebra := by
  letI := split_centralizer_abelian P H hp hz
  refine ⟨inferInstance,le_antisymm ?_ (T).le_normalizer⟩
  intro X hX
  have hy : ⁅H,⁅H,X⁆⁆ = 0 :=
    ((T).mem_normalizer_iff' X).mp hX H (show ⁅H,H⁆ = 0 from lie_self H)
  have he : P.compactAdjoint H = H := by rw [CartanPair.compactAdjoint,hr,hp,neg_neg]
  have h := P.compactAdjoint_ad H X ⁅H,X⁆
  rw [he,hy,map_zero] at h
  change ⁅H,X⁆ = 0
  by_contra hn
  have hpos := P.cartanHermitianForm_positive _ hn
  rw [h,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end ClassicalFPP.OrdinaryGrading
