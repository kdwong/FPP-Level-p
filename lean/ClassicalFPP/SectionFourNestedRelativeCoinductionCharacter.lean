import ClassicalFPP.SectionFourNestedRelativeCenterProjection
import ClassicalFPP.ParabolicCoinductionInfinitesimalCharacter

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ModuleCat
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

universe u v
variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation]

def nestedRelativeFineProjection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (Q₁.q.comap Q₂.l.incl) →ₗ⁅ℂ⁆ Q₁.l :=
  Q₁.projection.comp (nestedRelativeParabolicToFine N)

def nestedRelativeFineSection (N : NestedNormalizedParabolicData Q₁ Q₂) :
    Q₁.l →ₗ⁅ℂ⁆ (Q₁.q.comap Q₂.l.incl) :=
  (LieSubalgebra.inclusion (nestedRelative_levi_le_parabolic N)).comp
    (nestedRelativeLeviEquiv N).toLieHom

theorem nestedRelativeFineProjection_section (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.l) : nestedRelativeFineProjection N (nestedRelativeFineSection N x) = x := by
  apply (nestedRelativeLeviEquiv N).injective
  exact nestedRelativeLeviProjection_levis N (nestedRelativeLeviEquiv N x)

theorem nestedRelativeFineSection_inclusion (N : NestedNormalizedParabolicData Q₁ Q₂) :
    (Q₁.q.comap Q₂.l.incl).incl.comp (nestedRelativeFineSection N) =
      LieSubalgebra.inclusion N.levi_le := rfl

theorem nestedRelativeFineProjection_radical (N : NestedNormalizedParabolicData Q₁ Q₂)
    (x : Q₁.u.comap Q₂.l.incl) :
    nestedRelativeFineProjection N
      (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x) = 0 := by
  apply (nestedRelativeLeviEquiv N).injective
  change nestedRelativeLeviProjection N
    (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x) = nestedRelativeLeviEquiv N 0
  rw [nestedRelativeLeviProjection_radical, map_zero]

/-- Actual enveloping coinduction inside the reductive outer Levi acts
on its full centre by the genuine relative central projection. -/
theorem nestedRelative_envelopingCoinduced_hasInfinitesimalCharacter
    (N : NestedNormalizedParabolicData Q₁ Q₂)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q₁.l →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Subalgebra.center ℂ (U Q₁.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter σ χ) :
    HasInfinitesimalCharacter
      (EnvelopingCoinduction.action (Q₁.q.comap Q₂.l.incl)
        (σ.comp (nestedRelativeFineProjection N)))
      (χ.comp (nestedRelativeCentralProjection N)) := by
  let p := Q₁.q.comap Q₂.l.incl
  let d := σ.comp (nestedRelativeFineProjection N)
  let j := inc p.incl
  let e := inc (nestedRelativeFineSection N)
  letI : Module (U p) V := Module.compHom V (lift d).toRingHom
  let W := ModuleCat.of (U p) V
  let H := envelopingCoinduced p d
  let S : Set (U p) := Set.range fun x : Q₁.u.comap Q₂.l.incl ↦
    ι (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x)
  have hn (s : U p) (hs : s ∈ S) (w : W) : s • w = 0 := by
    obtain ⟨x, rfl⟩ := hs
    change lift d (ι (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x)) w = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
      nestedRelativeFineProjection_radical, map_zero, LinearMap.zero_apply]
  have he : (lift d).comp e = lift σ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift d (e (ι x)) = lift σ (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, nestedRelativeFineProjection_section]
  have hj : j.comp e = inc (LieSubalgebra.inclusion N.levi_le) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp, nestedRelativeFineSection_inclusion]
  have hact : lift (EnvelopingCoinduction.action p d) = Algebra.lsmul ℂ ℂ H := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change lift (EnvelopingCoinduction.action p d) (ι x) = (Algebra.lsmul ℂ ℂ H) (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro z F
  let a := nestedRelativeCentralProjection N z
  have ha (w : W) : e a.val • w = algebraMap ℂ (U p) (χ a) • w := by
    change lift d (e a.val) w = lift d (algebraMap ℂ (U p) (χ a)) w
    rw [show lift d (e a.val) = lift σ a.val from DFunLike.congr_fun he a.val, (lift d).commutes]
    exact hχ a w
  have hz : z.val - j (e a.val) ∈ Submodule.span ℂ {s : U Q₂.l |
      ∃ n ∈ S, ∃ t : U Q₂.l, s = j n * t} := by
    rw [show j (e a.val) = inc (LieSubalgebra.inclusion N.levi_le) a.val from
      DFunLike.congr_fun hj a.val]
    refine (Submodule.span_mono ?_) (nestedRelativeCentralProjection_congruence N z)
    rintro _ ⟨x, t, rfl⟩
    refine ⟨ι (LieSubalgebra.inclusion (nestedRelative_radical_le_parabolic N) x),
      ⟨x, rfl⟩, t, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    rfl
  rw [hact]
  exact coextendScalars_central_scalar j W S hn z (e a.val) (χ a) ha hz F

end ClassicalFPP.SectionFour
