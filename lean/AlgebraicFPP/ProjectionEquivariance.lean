import ClassicalFPP.ParabolicCentralProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacterLieEquiv

/-! Naturality of the parabolic Harish–Chandra projection. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP.ParabolicPBW
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "j" => TauCeti.UniversalEnvelopingAlgebra.map ℂ Q.l.incl
local notation "uMap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ


open private projection_kills_radicalRightIdeal from ClassicalFPP.ParabolicCentralProjection

variable (f : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
variable (e : Q.l ≃ₗ⁅ℂ⁆ Q.l)
    (he : ∀ X : Q.l, f X.val = (e X).val)
    (hu : ∀ X : Q.u, f X.val ∈ Q.u)

include he in
theorem map_levi_inclusion (v : U Q.l) :
    uMap f (j v) = j (uMap e v) := by
  have h : ((uMap f).toAlgHom.comp j) = (j).comp (uMap e).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change uMap f (j (ι₀ X)) = j (uMap e (ι₀ X))
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact congrArg (ι₀) (he X)
  exact DFunLike.congr_fun h v

include hu in
theorem maps_radicalRightIdeal {v : U 𝔤} (hv : v ∈ radicalRightIdeal Q) :
    uMap f v ∈ radicalRightIdeal Q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨X,w,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨f X.val,hu X⟩,uMap f w,by
      rw [map_mul,TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  intro c v _ hv
  rw [map_smul]
  exact Submodule.smul_mem _ c hv

include he hu in
/-- An automorphism preserving the Levi and the nilradical commutes
with the projection of the ambient centre onto the Levi centre. -/
theorem centralProjection_equivariant (z : Subalgebra.center ℂ (U 𝔤)) :
    centralProjection Q (envelopingCenterMapOfLieEquiv f z) =
      envelopingCenterMapOfLieEquiv e (centralProjection Q z) := by
  apply Subtype.ext
  change Q.envelopingProjection (uMap f z.val) = uMap e (Q.envelopingProjection z.val)
  have hp := projection_kills_radicalRightIdeal Q
    (maps_radicalRightIdeal Q f hu (central_projection_congruence Q z))
  rw [map_sub,map_levi_inclusion Q f e he,map_sub,envelopingProjection_levi_inclusion,
    sub_eq_zero] at hp
  exact hp

end ClassicalFPP.ParabolicPBW
