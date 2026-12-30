import ClassicalFPP.SectionFourNestedRelativePBW
import ClassicalFPP.SectionFourPBWCenterProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "Z" => Subalgebra.center ℂ

private theorem centerTransport_coe {g h : Type*} [LieRing g] [LieAlgebra ℂ g]
    [LieRing h] [LieAlgebra ℂ h] (e : g ≃ₗ⁅ℂ⁆ h) (z : Z (U g)) :
    (envelopingCenterMapOfLieEquiv e z : U h) = inc e.toLieHom z.val := by
  change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom z.val = _
  rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]

universe u
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

private abbrev relativeCenterData (N : NestedNormalizedParabolicData Q₁ Q₂) :=
  pbwCenterProjection (Q₁.q.comap Q₂.l.incl) (Q₁.l.comap Q₂.l.incl)
    (Q₁.oppositeRadical.comap Q₂.l.incl) (Q₁.u.comap Q₂.l.incl)
    (nestedRelative_isCompl_parabolic_oppositeRadical N) (nestedRelativeLeviProjection N)
    (nestedRelative_levi_le_parabolic N) (nestedRelative_radical_le_parabolic N)
    (nestedRelativeLeviProjection_levis N) (nestedRelativeLeviProjection_radical N)
    (nestedRelative_levi_normalizes_oppositeRadical N)
    (nestedRelative_center_mem_levi_sup_radical N)

def nestedRelativeCentralProjectionInternal (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Z (U Q₂.l) →ₐ[ℂ] Z (U (Q₁.l.comap Q₂.l.incl)) :=
  (relativeCenterData N).val

theorem nestedRelativeCentralProjectionInternal_coe
    (N : NestedNormalizedParabolicData Q₁ Q₂) (z : Z (U Q₂.l)) :
    (nestedRelativeCentralProjectionInternal N z : U (Q₁.l.comap Q₂.l.incl)) =
      nestedRelativePBWProjection N z.val := (relativeCenterData N).property.1 z

theorem nestedRelativeCentralProjectionInternal_congruence
    (N : NestedNormalizedParabolicData Q₁ Q₂) (z : Z (U Q₂.l)) :
    z.val - inc (Q₁.l.comap Q₂.l.incl).incl (nestedRelativeCentralProjectionInternal N z).val ∈
      Submodule.span ℂ {v : U Q₂.l | ∃ (x : Q₁.u.comap Q₂.l.incl) (w : U Q₂.l),
        v = UniversalEnvelopingAlgebra.ι ℂ (x : Q₂.l) * w} :=
  (relativeCenterData N).property.2 z

/-- The genuine relative projection of full enveloping centres, with
codomain the original fine Levi rather than an auxiliary copy. -/
def nestedRelativeCentralProjection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Z (U Q₂.l) →ₐ[ℂ] Z (U Q₁.l) :=
  (envelopingCenterMapOfLieEquiv (nestedRelativeLeviEquiv N).symm).comp
    (nestedRelativeCentralProjectionInternal N)

def nestedRelativeFinePBWProjection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    U Q₂.l →ₗ[ℂ] U Q₁.l :=
  (inc (nestedRelativeLeviEquiv N).symm.toLieHom).toLinearMap.comp (nestedRelativePBWProjection N)

theorem nestedRelativeCentralProjection_coe
    (N : NestedNormalizedParabolicData Q₁ Q₂) (z : Z (U Q₂.l)) :
    (nestedRelativeCentralProjection N z : U Q₁.l) = nestedRelativeFinePBWProjection N z.val := by
  change (envelopingCenterMapOfLieEquiv (nestedRelativeLeviEquiv N).symm
    (nestedRelativeCentralProjectionInternal N z) : U Q₁.l) = _
  rw [centerTransport_coe, nestedRelativeCentralProjectionInternal_coe]
  rfl

/-- The defining congruence uses the original fine-Levi inclusion and
the actual relative nilradical inside the outer Levi. -/
theorem nestedRelativeCentralProjection_congruence
    (N : NestedNormalizedParabolicData Q₁ Q₂) (z : Z (U Q₂.l)) :
    z.val - inc (LieSubalgebra.inclusion N.levi_le) (nestedRelativeCentralProjection N z).val ∈
      Submodule.span ℂ {v : U Q₂.l | ∃ (x : Q₁.u.comap Q₂.l.incl) (w : U Q₂.l),
        v = UniversalEnvelopingAlgebra.ι ℂ (x : Q₂.l) * w} := by
  have he : (LieSubalgebra.inclusion N.levi_le).comp
      (nestedRelativeLeviEquiv N).symm.toLieHom = (Q₁.l.comap Q₂.l.incl).incl := by
    apply LieHom.ext
    intro x
    rfl
  have hinc : (inc (LieSubalgebra.inclusion N.levi_le)).comp
      (inc (nestedRelativeLeviEquiv N).symm.toLieHom) = inc (Q₁.l.comap Q₂.l.incl).incl := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, he]
  have hi : inc (LieSubalgebra.inclusion N.levi_le) (nestedRelativeCentralProjection N z).val =
      inc (Q₁.l.comap Q₂.l.incl).incl (nestedRelativeCentralProjectionInternal N z).val := by
    change inc (LieSubalgebra.inclusion N.levi_le)
      (envelopingCenterMapOfLieEquiv (nestedRelativeLeviEquiv N).symm
        (nestedRelativeCentralProjectionInternal N z)).val = _
    rw [centerTransport_coe]
    exact DFunLike.congr_fun hinc (nestedRelativeCentralProjectionInternal N z).val
  rw [hi]
  exact nestedRelativeCentralProjectionInternal_congruence N z

end ClassicalFPP.SectionFour
