import AlgebraicFPP.UnitaryCompactDifferential
import ClassicalFPP.RationalFirstLevelTransport
import ClassicalFPP.RationalTangent

/-! Transport of a unitary compact highest vector to every occurring realization. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "B₀" => ℂ ⊗[ℝ] A

namespace UnitaryMatrixCoordinates

/-- Every occurring type has a dominant label and a highest vector for
the differential in its own coordinates. The designated type with this
label occurs in the same representation. -/
theorem occurring_highest (hc : C.HasStandardCompactTypes)
    (X : Representations.{0} P) (τ : CompactType A) (ho : τ.Occurs X.coaction) :
    ∃ (w : UnitaryWeight p q) (hw : w.IsDominantIntegral),
      (F.compactType w hw).Occurs X.coaction ∧
      UnitaryCompactHighest (p := p) (q := q) (fun t ↦ C.lie (P.inclusion t)) 0 τ w := by
  obtain ⟨w,hw,e,he⟩ := hc.2 τ
  let δ := F.compactType w hw
  letI := τ.action
  letI := δ.action
  letI := X.coaction
  let I := TauCeti.ComoduleCat.isoOfLinearEquiv (R := ℂ) (C := B₀)
    (M := TauCeti.ComoduleCat.of ℂ (B₀) (Fin τ.dim → ℂ))
    (N := TauCeti.ComoduleCat.of ℂ (B₀) (Fin δ.dim → ℂ)) e he.symm
  let f : TauCeti.Comodule.Hom ℂ (B₀) (Fin δ.dim → ℂ) (Fin τ.dim → ℂ) := I.inv
  have hf : Function.Bijective f := e.symm.bijective
  refine ⟨w,hw,?_,?_⟩
  · obtain ⟨a,ha⟩ := ho
    refine ⟨a.comp f,fun h ↦ ha ?_⟩
    apply LinearMap.ext
    intro v
    obtain ⟨t,rfl⟩ := hf.2 v
    exact LinearMap.congr_fun h t
  obtain ⟨v,hv,hd,hu⟩ := C.compact_highest hc w hw
  refine ⟨f v,fun h ↦ hv (hf.1 (h.trans (map_zero f).symm)),?_,?_⟩
  · intro t h₁ h₂
    exact (differential_natural t f v).trans
      ((congrArg f (hd t h₁ h₂)).trans (map_smul f _ _))
  intro t h₁ h₂
  exact (differential_natural t f v).trans
    ((congrArg f (hu t h₁ h₂)).trans (map_zero f))

end UnitaryMatrixCoordinates

end ClassicalFPP
