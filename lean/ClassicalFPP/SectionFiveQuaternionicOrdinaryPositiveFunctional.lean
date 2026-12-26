import ClassicalFPP.SectionFiveQuaternionicOrdinaryRootFunctional

/-! The distinguished coefficient annihilates the prescribed positive nilpotent algebra. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
universe u

private theorem positive_functional_of_root_spaces
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (a : LieSubalgebra ℂ g) [LieRing.IsNilpotent a] (H : a)
    (p : LieSubalgebra ℂ g) (hn : positiveRootSubalgebra a H ≤ p)
    (f : p →ₗ[ℂ] ℂ)
    (hf : ∀ (μ : Module.Dual ℂ a), 0 < (μ H).re →
      ∀ Y : p, Y.val ∈ rootSpace a (μ : a → ℂ) → f Y = 0)
    (X : positiveRootSubalgebra a H) : f (LieSubalgebra.inclusion hn X) = 0 := by
  let K := f.ker.map p.incl.toLinearMap
  have hK : (positiveRootSubalgebra a H).toSubmodule ≤ K := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun μ hμ Y hY ↦ ?_
    have hy : Y ∈ positiveRootSubalgebra a H := by
      apply (show (rootSpace a μ).toSubmodule ≤
        (positiveRootSubalgebra a H).toSubmodule from ?_) hY
      simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
      exact le_iSup_of_le μ (le_iSup_of_le hμ le_rfl)
    exact Submodule.mem_map.mpr ⟨⟨Y, hn hy⟩,
      LinearMap.mem_ker.mpr (hf μ hμ ⟨Y, hn hy⟩ hY), rfl⟩
  obtain ⟨Y, hY, hYX⟩ := Submodule.mem_map.mp (hK X.property)
  have he : Y = LieSubalgebra.inclusion hn X := Subtype.ext hYX
  exact (congrArg f he).symm.trans (LinearMap.mem_ker.mp hY)

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "T" => quaternionicOrdinaryFullCartanParameter s m (quaternionicOrdinaryChamberCoordinates s m)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "R" => quaternionicResidualOrdinaryRelativeData s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "C" => quaternionicResidualOrdinaryPositiveCartan s m

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryPositiveCartan quaternionicOrdinaryPositiveCartan
attribute [local irreducible] quaternionicOrdinaryFullCartan
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
attribute [local irreducible] quaternionicResidualOrdinaryFullCoefficientCoordinates

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

set_option diagnostics true in
set_option maxHeartbeats 50000 in
/-- The prescribed inclusion of the positive algebra into the actual parabolic. -/
def quaternionicOrdinaryPositiveParabolicLift :
    positiveRootSubalgebra (C).h (C).positiveElement →ₗ⁅ℂ⁆ (N).parabolicData.parabolic :=
  LieSubalgebra.inclusion (quaternionicOrdinaryPositiveBorel_le_normalizedParabolic s m)

set_option diagnostics true in
set_option maxHeartbeats 50000 in
/-- The distinguished Lie coefficient on the actual normalized parabolic. -/
def quaternionicOrdinaryInflatedLieCoefficient (lam : Weight s) (x : Fin s → ℝ)
    (v : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V) :
    (N).parabolicData.parabolic →ₗ[ℂ] ℂ :=
  ordinaryInflationCoefficientFunctional N
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam x)
    (quaternionicResidualOrdinaryFirstCoefficient s m lam) v

set_option diagnostics true in
set_option maxHeartbeats 50000 in
/-- The distinguished functional annihilates the action of every element
of the full positive nilpotent algebra, including all normalizing characters. -/
theorem quaternionicOrdinaryNormalizedFirstCoefficient_positive
    (lam : Weight s) (x : Fin s → ℝ)
    (X : positiveRootSubalgebra (C).h (C).positiveElement)
    (v : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V) :
    (quaternionicOrdinaryInflatedLieCoefficient s m lam x v).toFun
      ((quaternionicOrdinaryPositiveParabolicLift s m).toLinearMap.toFun X) = 0 := by
  exact positive_functional_of_root_spaces h T (N).parabolicData.parabolic
    (quaternionicOrdinaryPositiveBorel_le_normalizedParabolic s m)
    (quaternionicOrdinaryInflatedLieCoefficient s m lam x v)
    (fun μ hμ Y hY ↦
      quaternionicOrdinaryNormalizedFirstCoefficient_root s m lam x μ hμ Y hY v) X

end ClassicalFPP.SectionFive
