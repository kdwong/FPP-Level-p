import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRootAdjoints
import ClassicalFPP.SectionSixCompactCentralizerSupport
import AlgebraicFPP.CompactChamber

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open SectionSix CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

/-- Centralizer of the compact Cartan subalgebra in the complexified Lie algebra. -/
def fundamentalCentralizer : LieSubalgebra ℂ (𝔤) :=
  lieFamilyCentralizer fun T : D.h ↦ T.val.val

theorem fundamental_contains [IsLieAbelian D.h] (T : D.h) :
    T.val.val ∈ D.fundamentalCentralizer := fun S ↦
  congrArg Subtype.val (lie_eq_zero_of_mem_abelian_subalgebra D.h S.property T.property)

/-- A vector normalizing the centralizer already centralizes the compact
Cartan. Indeed, its bracket with a compact Cartan element has zero Hermitian norm. -/
theorem fundamental_cartan [IsLieAbelian D.h] [IsLieAbelian D.fundamentalCentralizer]
    (hD : D.HasKillingNorm) : D.fundamentalCentralizer.IsCartanSubalgebra := by
  refine ⟨inferInstance,le_antisymm ?_ D.fundamentalCentralizer.le_normalizer⟩
  intro X hX T
  have hY := (D.fundamentalCentralizer.mem_normalizer_iff' X).mp hX _ (D.fundamental_contains T)
  obtain ⟨S,hS⟩ := hD.1 T
  have hz : ⁅S.val.val,⁅T.val.val,X⁆⁆ = 0 := hY S
  have he := P.compactAdjoint_ad T.val.val X ⁅T.val.val,X⁆
  rw [compact_star_eq,← hS,neg_lie,hz,neg_zero,map_zero] at he
  exact Classical.byContradiction fun hn ↦ diagonal_ne_zero (P := P) hn he

theorem fundamental_theta :
    D.fundamentalCentralizer.map (θ).toLieHom = D.fundamentalCentralizer := by
  have ht (X : 𝔤) (hX : X ∈ D.fundamentalCentralizer) :
      θ X ∈ D.fundamentalCentralizer := by
    intro T
    have e := congrArg (θ) (show ⁅T.val.val,X⁆ = 0 from hX T)
    rwa [LieEquiv.map_lie,P.complexificationTheta_fixed T.val.property,map_zero] at e
  apply le_antisymm
  · rintro _ ⟨X,hX,rfl⟩
    exact ht X hX
  · intro X hX
    exact ⟨_,ht X hX,parabolic_complexTheta_involutive (P := P) X⟩

theorem fundamental_adjoint (hD : D.HasKillingNorm) (X : D.fundamentalCentralizer) :
    P.compactAdjoint X.val ∈ D.fundamentalCentralizer := by
  intro T
  obtain ⟨S,hS⟩ := hD.1 T
  have he : P.compactAdjoint S.val.val = -T.val.val := by
    rw [compact_star_eq,hS,complexificationConjugation_involutive]
  have e := congrArg P.compactAdjoint (show ⁅S.val.val,X.val⁆ = 0 from X.property S)
  rw [P.compactAdjoint_bracket,he,neg_lie,neg_neg] at e
  simpa only [CartanPair.compactAdjoint,map_zero,neg_zero] using e

end ClassicalFPP.CompactWeightData
