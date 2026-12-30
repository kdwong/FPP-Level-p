import AlgebraicFPP.AffineParameter
import AlgebraicFPP.CompactRealization
import ClassicalFPP.OrdinaryCompactEquivalences
import ClassicalFPP.SectionSevenTwists

/-! Compact transport of normalized algebraic induction on a complex affine line. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5000
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L) (K : CompactRealization A₀)

local notation "q" => N.parabolicData.parabolic
local notation "κ" => K.complexPoints
local notation "I" χ:max => ((N.parameterFunctor χ P.preservesBracket).obj Z)

variable {a : Type} [AddCommGroup a] [Module ℂ a]
  (S : SplitData N a) (ν : Module.Dual ℂ a)

local notation "M" μ:max => (I (S.character μ))

include K in
/-- After identifying compact translates by evaluation, the Lie actions
vary affinely on a line through any prescribed inducing parameter. -/
theorem split_affine_motion
    (hspan : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ U : q, U.val ∈ P.k → U ∈ N.parabolicData.parabolicPair.inclusion.range)
    (z : Module.Dual ℂ a) :
    (M ν).HasAffineMotion (fun t ↦ M (ν + t • z)) := by
  let χ := fun t : ℂ ↦ S.character (ν + t • z)
  have hc := P.compact_equivalences L N R.separates hspan hinter Z χ
    (fun _ ↦ S.compact_trivial _) 0
  have hi : ∀ Y : q, Y.val ∈ P.pairCoordinates.inclusion.range →
      Y ∈ N.parabolicData.parabolicPair.inclusion.range := by
    change ∀ Y : q, Y.val ∈ P.inclusion.range → Y ∈ N.parabolicData.parabolicPair.inclusion.range
    rw [P.range_eq_fixed]
    exact hinter
  have hp : (q).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact hspan
  have hd (t : ℂ) (Y : q) :
      (χ t).differential Y - (χ 0).differential Y = t * z (S.projection Y) := by
    simp only [χ, S.differential, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      zero_mul, add_zero, add_sub_cancel_left]
  have h := N.hasAffineMotion_of_compact_along P.preservesBracket Z S z
    hp hi (κ) K.separating χ hd hc
  have h₀ : χ 0 = S.character ν := by simp only [χ, zero_smul, add_zero]
  rw [h₀] at h
  exact h

end ClassicalFPP.OrdinaryInduction.NormalizedData

namespace ClassicalFPP.Representations

open ClassicalFPP.SectionSeven

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {X : Representations.{0} P.pairCoordinates} {M : ℂ → Representations.{0} P.pairCoordinates}

/-- Precomposition by the Cartan involution preserves affine dependence
and leaves the compact action unchanged. -/
theorem HasAffineMotion.cartan (h : X.HasAffineMotion M) (e : CartanEquivariant P) :
    (twisted e X).HasAffineMotion (fun t ↦ twisted e (M t)) := by
  obtain ⟨E, a, hE, he⟩ := h
  refine ⟨E, fun A ↦ a (complexificationLieEquiv P.theta A), ?_,
    fun t A x ↦ he t (complexificationLieEquiv P.theta A) x⟩
  intro t
  rw [twisted_coact, twisted_coact]
  exact hE t

end ClassicalFPP.Representations
