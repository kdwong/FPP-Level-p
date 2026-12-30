import SharedGK.Modules.Basic
import AlgebraicFPP.TransportRootSums
import AlgebraicFPP.ChamberParameter

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [LieRing h] [LieAlgebra ℂ h] [FiniteDimensional ℂ h] [IsKilling ℂ h]

namespace PositiveCartan
variable {C : PositiveCartan g} {J : PositiveCartan h} (t : CartanTransport C.h J.h)
  (hp : t.Positive C.positiveElement J.positiveElement)

namespace ParameterTransport

open private ClassicalFPP.PositiveCartan.ChamberConjugacy.pair
  from AlgebraicFPP.ChamberParameter

/-- The map on real spans of roots is the restriction of the map
on the complex duals of the Cartans. -/
def realWeight (x : C.rootSystem.rootSpan ℝ) : J.rootSystem.rootSpan ℝ := by
  let L := t.dualEquiv.toLinearMap.restrictScalars ℝ
  have h : C.rootSystem.rootSpan ℝ ≤ (J.rootSystem.rootSpan ℝ).comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨α,rfl⟩
    change t.dualEquiv (C.rootSystem.root α) ∈ J.rootSystem.rootSpan ℝ
    rw [← t.roots_dual]
    exact Submodule.subset_span ⟨_,rfl⟩
  exact ⟨t.dualEquiv x.val, h x.property⟩


theorem pairing (x : C.rootSystem.rootSpan ℝ) (α : C.h.root) :
    J.realRootSystem.coroot' (t.roots α) (realWeight t x) = C.realRootSystem.coroot' α x := by
  apply Complex.ofReal_injective
  rw [ClassicalFPP.PositiveCartan.ChamberConjugacy.pair,
    ClassicalFPP.PositiveCartan.ChamberConjugacy.pair]
  rw [show J.rootSystem.coroot (t.roots α) = t.e (C.rootSystem.coroot α) from t.roots_coroot α]
  exact t.dualEquiv_apply x.val _

/-- Transport preserves every simple-coroot value of the dominant real
parameter, hence also all the walls of the fundamental parallelepiped. -/
def parameter (Λ : C.DominantRealParameter) : J.DominantRealParameter :=
  ⟨realWeight t Λ.val, by
    intro β hb
    obtain ⟨α, rfl⟩ := t.roots.surjective β
    rw [pairing t]
    exact Λ.property α ((transport_simple t hp α).mp hb)⟩

variable (Λ : C.DominantRealParameter)

theorem character :
    (parameter t hp Λ).centralCharacter.comp (envelopingCenterMapOfLieEquiv t.F) =
      Λ.centralCharacter := transport_centralCharacter t hp Λ.val.val

theorem pairCoroot (α : C.h.root) :
    (parameter t hp Λ).pairCoroot (t.roots α) = Λ.pairCoroot α :=
  pairing t Λ.val α

theorem outside (hΛ : Λ.OutsideFPP) : (parameter t hp Λ).OutsideFPP := by
  obtain ⟨α,hα,h⟩ := hΛ
  exact ⟨t.roots α,(transport_simple t hp α).mpr hα,by rwa [pairCoroot]⟩

end ParameterTransport

end PositiveCartan
end ClassicalFPP
