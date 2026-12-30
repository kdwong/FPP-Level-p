import AlgebraicFPP.SpinTemperedStage
import AlgebraicFPP.SpinCompactFinite

/-! Compact multiplicities are separated by the original inducing evaluation. -/

noncomputable section
open LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

open SectionSix Representation

namespace OrdinaryVariation
variable (D : OrdinaryVariation P E) (K : ABPTV.CompactRealization A)
  (τ : CompactType A)
set_option quotPrecheck false
local notation "κ" => K.complexPoints
local notation "δ" => typeAt κ τ
local notation "Mult" t:arg => (δ).IntertwiningMap (compactAt κ (D.member t))

/-- Restriction of an intertwining map to its values at the identity. -/
def on_type (t : Ray) : Mult t →ₗ[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] E where
  toFun f := (D.evaluate t).comp f.toLinearMap
  map_add' f g := LinearMap.ext fun v ↦ map_add (D.evaluate t) (f v) (g v)
  map_smul' z f := LinearMap.ext fun v ↦ map_smul (D.evaluate t) z (f v)

theorem on_type_injective (hf : Function.Injective D.fibre) (t : Ray) :
    Function.Injective (D.on_type K τ t) := by
  let _ := τ.action
  let _ := (D.member t).coaction
  let i := restrictionHomEquiv K.complexPoints K.separating τ.action (D.member t).coaction
  intro f g
  obtain ⟨f,rfl⟩ := i.surjective f
  obtain ⟨g,rfl⟩ := i.surjective g
  intro h
  apply congrArg i
  exact D.evaluation_determines hf t _ τ.action f g fun v ↦ LinearMap.congr_fun h v

end OrdinaryVariation
end ClassicalFPP.SectionSeven
