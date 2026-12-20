import ClassicalFPP.SectionFourZeroGradePair
import ClassicalFPP.SectionFourZeroFactorAxes
import ClassicalFPP.SectionFourOriginalProductCartanLie
import ClassicalFPP.SectionFourOriginalInvariantForm

/-! The actual full Cartan maps of the original zero-content symplectic factor. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

theorem zeroGradeLieEquiv_val {r : ℕ} (s : Fin r → ℝ) (hs : s = 0)
    (x : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) : (zeroGradeLieEquiv s hs x).val = x := by
  subst s
  change originalZeroLeviLieEquiv r ((originalZeroLeviLieEquiv r).symm x) = x
  exact (originalZeroLeviLieEquiv r).apply_symm_apply x

def firstProductLieEquiv {L M T : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    [LieRing T] [LieAlgebra ℂ T] (e : L ≃ₗ⁅ℂ⁆ M) : (L × T) ≃ₗ⁅ℂ⁆ (M × T) where
  __ := e.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ T)
  map_lie' {x y} := Prod.ext (e.map_lie x.1 y.1) rfl

variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "p" => (nonzeroContentIndexSet c).card
local notation "g₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ

/-- The original ordered axes, with the complete zero fibre placed first. -/
def zeroFirstProductAxes : Fin n ≃ Fin r ⊕ Fin p :=
  (zeroContentProductAxes c).trans (Equiv.sumComm _ _)

theorem zeroFirstProductAxes_zero (i : Fin r) :
    (zeroFirstProductAxes c).symm (.inl i) = contentLevelIndex c 0 i :=
  zeroContentProductAxes_zero c i

theorem zeroFirstProductAxes_zero_grading : c ∘ (zeroFirstProductAxes c).symm ∘ Sum.inl = 0 :=
  zeroContentProductAxes_zero_grading c

theorem zeroFirstProductAxes_abs_disjoint (i : Fin r) (j : Fin p) :
    |c ((zeroFirstProductAxes c).symm (.inl i))| ≠
      |c ((zeroFirstProductAxes c).symm (.inr j))| :=
  (zeroContentProductAxes_abs_disjoint c j i).symm

local notation "e" => zeroFirstProductAxes c
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "S" => originalGradedLevi p (c₁)
local notation "E" => contentLeviProductLieEquiv c (e) (zeroFirstProductAxes_abs_disjoint c)

/-- The genuine direct-product equivalence with the original residual
symplectic Lie algebra as its first factor. -/
def zeroFactorProductLieEquiv : (g₀ × S) ≃ₗ⁅ℂ⁆ originalGradedLevi n c :=
  (firstProductLieEquiv (T := S)
    (zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c))).trans (E)

/-- Inclusion and restriction of the original residual full Cartan. -/
def zeroFactorCartanInclusion : originalNativeFullCartan r →ₗ⁅ℂ⁆ originalNativeFullCartan n :=
  originalProductFirstCartanInclusion (e)

def zeroFactorCartanRestriction : originalNativeFullCartan n →ₗ⁅ℂ⁆ originalNativeFullCartan r :=
  originalFullCartanRestrictionLie (contentLevelIndex c 0)

theorem zeroFactorCartanInclusion_square :
    (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)).comp
        (zeroFactorCartanInclusion c) =
      (zeroFactorProductLieEquiv c).toLieHom.comp
        ((LieHom.inl ℂ g₀ S).comp (originalNativeFullCartan r).incl) := by
  apply LieHom.ext
  intro H
  have he := DFunLike.congr_fun (originalProductFirstCartanInclusion_square c (e)
    (zeroFirstProductAxes_abs_disjoint c)) H
  change (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))
    (originalProductFirstCartanInclusion (e) H) =
      (E) ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (c₀))) H, 0) at he
  change (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))
    (originalProductFirstCartanInclusion (e) H) =
      (E) (zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c) H.val, 0)
  refine he.trans ?_
  apply congrArg (E)
  apply Prod.ext
  · apply Subtype.ext
    exact (zeroGradeLieEquiv_val (c₀) (zeroFirstProductAxes_zero_grading c) H.val).symm
  · rfl

theorem zeroFactorCartanRestriction_square :
    (originalNativeFullCartan r).incl.comp (zeroFactorCartanRestriction c) =
      (LieHom.fst ℂ g₀ S).comp ((zeroFactorProductLieEquiv c).symm.toLieHom.comp
        (LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))) := by
  apply LieHom.ext
  intro H
  apply (zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)).injective
  have he := DFunLike.congr_fun (originalProductFirstCartanProjection_square c (e)
    (zeroFirstProductAxes_abs_disjoint c)) H
  change zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)
      ((zeroFactorCartanRestriction c H).val) =
    zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)
      ((zeroGradeLieEquiv (c₀) (zeroFirstProductAxes_zero_grading c)).symm
        ((E).symm ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)) H)).1)
  rw [LieEquiv.apply_symm_apply]
  refine (show _ = ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi r (c₀)))
    (originalFullCartanRestrictionLie (fun i ↦ (e).symm (.inl i)) H)) from ?_).trans he
  apply Subtype.ext
  rw [zeroGradeLieEquiv_val]
  congr 1

/-- Restriction of the actual selected full parameter to the original
zero-content full Cartan. No infinitesimal-character assertion is part of this definition. -/
def zeroFactorFullParameter (ψ : Module.Dual ℂ (originalNativeFullCartan n)) :
    Module.Dual ℂ (originalNativeFullCartan r) := ψ.comp (zeroFactorCartanInclusion c).toLinearMap

end ClassicalFPP.SectionFour
