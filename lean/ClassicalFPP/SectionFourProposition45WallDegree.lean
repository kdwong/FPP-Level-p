import ClassicalFPP.SectionFourProposition45RayForms
import ClassicalFPP.SectionFourZeroSignWallCircle

/-! Degrees of the detecting type on each wall circle in Proposition 4.5. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The restriction of the detecting type to an actual end or exchange
circle has degrees between minus two and two. This bound applies with
or without discrete-plane spectators. -/
theorem exteriorTensorType_wallCircleDegree {m : ℕ}
    (τ : CompactType (compactSymplecticCoordinateAlgebra (m + 1)))
    (hτ : ExteriorTensorDetInverseEmbedding τ)
    (c : Fin (m + 1) → ℝ) {p q : Fin (m + 1) ⊕ Fin (m + 1)}
    (hpq : p ≠ q)
    (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) c p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c q) :
    let dτ := corestrictRationalComodule (lemma47SplitCompactComplexRestriction c).toCoalgHom τ.action
    ∀ (k : ℤ) (u : Fin τ.dim → ℂ), u ≠ 0 →
      atPoint (zeroSignWallCirclePoint c hc hpq (Units.mk0 2 (by norm_num))) dτ u =
        ((2 : ℂ) ^ k) • u → -2 ≤ k ∧ k ≤ 2 := by
  intro dτ k u hu he
  let a := Units.mk0 (2 : ℂ) (by norm_num)
  let G := fun z ↦ (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c))
    (zeroSignWallCircleHom c hc hpq z)
  have hG : atPoint (G a).ofConv τ.action u = ((2 : ℂ) ^ k) • u := by
    change atPoint ((zeroSignWallCirclePoint c hc hpq a).comp
      (lemma47SplitCompactComplexRestriction c).toAlgHom) τ.action u = _
    rw [← pairCoordinate_corestrict_atPoint (lemma47SplitCompactComplexRestriction c)]
    exact he
  rcases zeroSignWallCircleHom_nativeConjugacy c hc hpq with ⟨g, hg⟩ | hg | hg
  · have hGa := hg a
    change G a = _ at hGa
    rw [hGa] at hG
    obtain ⟨u₁, hu₁, he₁⟩ := nativeRootWeight_of_conjugate τ.action g _ u hu k hG
    exact ExteriorTensorDetInverseEmbedding.exchangeWeight τ hτ _ _ u₁ hu₁ k he₁
  · have hGa := hg a
    change G a = _ at hGa
    rw [hGa] at hG
    obtain ⟨hlo, hhi⟩ := ExteriorTensorDetInverseEmbedding.endWeight τ hτ _ u hu k hG
    omega
  · let ρ := pointRepresentation τ.action
    have hGG : G a⁻¹ * G a = 1 := by
      change ((BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c)).comp
        (zeroSignWallCircleHom c hc hpq)) a⁻¹ *
        ((BialgHom.mapDomain (lemma47SplitCompactComplexRestriction c)).comp
        (zeroSignWallCircleHom c hc hpq)) a = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    have hh : ((2 : ℂ) ^ k) • ρ (G a⁻¹) u = u := by
      change _ = (1 : Module.End ℂ (Fin τ.dim → ℂ)) u
      rw [← map_one ρ, ← hGG, map_mul, Module.End.mul_apply]
      change _ = ρ (G a⁻¹) (atPoint (G a).ofConv τ.action u)
      rw [hG, map_smul]
    have he' : atPoint (nativeAxisPoint (Sum.elim id id p) a).ofConv τ.action u =
        ((2 : ℂ) ^ (-k)) • u := by
      have hGa : G a⁻¹ = nativeAxisPoint (Sum.elim id id p) a := by simpa only [inv_inv] using hg a⁻¹
      rw [← hGa, zpow_neg]
      change ρ (G a⁻¹) u = _
      calc
        ρ (G a⁻¹) u = (((2 : ℂ) ^ k)⁻¹) • (((2 : ℂ) ^ k) • ρ (G a⁻¹) u) := by
          rw [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num)), one_smul]
        _ = _ := congrArg (fun vec : Fin τ.dim → ℂ ↦ (((2 : ℂ) ^ k)⁻¹) • vec) hh
    obtain ⟨hlo, hhi⟩ := ExteriorTensorDetInverseEmbedding.endWeight τ hτ _ u hu (-k) he'
    omega

end ClassicalFPP.SectionFour
