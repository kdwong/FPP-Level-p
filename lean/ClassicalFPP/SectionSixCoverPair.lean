import ClassicalFPP.SectionSixCoverHopf
import ClassicalFPP.SectionSixRationalHalfDeterminant
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The determinant double cover as an algebraic pair. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.DeterminantRoot

open SectionFour WithConv Bialgebra
universe u
variable {D g : Type u} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates D g} (χ : PairCharacter P)

attribute [local instance] hopf
local notation "T" => Ring χ.value.val

/-- The covering compact group is defined by the original rational
character. The Lie algebra of the ambient group is unchanged. -/
def pair : PairCoordinates (T) g :=
  coordinateRestrictedPair P (coordinate χ.value)

def projection : PairCoordinates.CompactRestriction P (pair χ) :=
  coordinatePairRestriction P (coordinate χ.value)

def root : GroupLike ℂ (T) := ⟨z χ.value.val, group_like χ.value⟩

theorem root_sq : (root χ : T) ^ 2 = (projection χ).coordinate (χ.value : D) :=
  z_sq χ.value.val

/-- A complex point of the cover is exactly a point of the base together
with a choice of the indicated square root. -/
def points : ((T) →ₐ[ℂ] ℂ) ≃ {p : (D →ₐ[ℂ] ℂ) × ℂ // p.2 ^ 2 = p.1 χ.value.val} where
  toFun p := ⟨(p.comp (projection χ).coordinate.toAlgHom, p (root χ : T)), by
    exact (map_pow p (root χ : T) 2).symm.trans (congrArg p (root_sq χ))⟩
  invFun p := lift χ.value.val p.val.1 p.val.2 p.property
  left_inv p := by
    apply hom_ext
    · intro d
      rw [lift_incl]
      rfl
    rw [lift_z]
    rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply AlgHom.ext
      intro x
      exact lift_incl χ.value.val p.val.1 p.val.2 p.property x
    exact lift_z χ.value.val p.val.1 p.val.2 p.property

theorem point_surjective (k : D →ₐ[ℂ] ℂ) :
    ∃ p : (T) →ₐ[ℂ] ℂ, p.comp (projection χ).coordinate.toAlgHom = k := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (k χ.value.val) (n := 2) (by decide)
  exact ⟨lift χ.value.val k w hw, AlgHom.ext fun x ↦ lift_incl _ _ _ hw x⟩

def minusPoint : (T) →ₐ[ℂ] ℂ :=
  lift χ.value.val (counitAlgHom ℂ D) (-1) (by
    rw [neg_sq, one_pow]
    exact χ.value.isGroupLikeElem_val.counit_eq_one.symm)

theorem minusPoint_projection :
    (minusPoint χ).comp (projection χ).coordinate.toAlgHom = counitAlgHom ℂ D := by
  apply AlgHom.ext
  intro x
  change minusPoint χ (incl χ.value.val x) = _
  rw [minusPoint, lift_incl]

theorem minusPoint_root : minusPoint χ (root χ : T) = -1 := by
  change minusPoint χ (z χ.value.val) = _
  rw [minusPoint, lift_z]

def half : PairCharacter (pair χ) :=
  squareRootPairCharacter (projection χ) χ (root χ) (root_sq χ)

def genuine (W : GKModule.{u} P) : GKModule.{u} (pair χ) :=
  pairCharacterTwist (half χ) (GKModule.restrictCompact (projection χ) W)

/-- The nontrivial point of the kernel acts by minus the identity on
the twisted pullback of every rational joint module. -/
theorem genuine_kernel (W : GKModule.{u} P) (v : W.V) :
    atPoint (minusPoint χ) (genuine χ W).coaction v = -v := by
  refine (pairCharacterTwist_atPoint (half χ) (GKModule.restrictCompact (projection χ) W)
    (minusPoint χ) v).trans ?_
  change minusPoint χ (root χ : T) •
    atPoint (minusPoint χ) (GKModule.restrictCompact (projection χ) W).coaction v = _
  rw [minusPoint_root, neg_one_smul]
  apply congrArg Neg.neg
  refine (GKModule.restrictCompact_atPoint (projection χ) W (minusPoint χ) v).trans ?_
  rw [minusPoint_projection]
  change pointRepresentation W.coaction (1 : WithConv (D →ₐ[ℂ] ℂ)) v = v
  rw [map_one]
  rfl

end ClassicalFPP.SectionSix.DeterminantRoot
