import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionSixCartanForms
import ClassicalFPP.SectionSixCompactCorrection
import ClassicalFPP.ParabolicInflation

/-! The Cartan twist of an algebraic joint module. The two directions
of Theorem 2.4 are used separately at the origin and on the ray. -/

noncomputable section
open Langlands.HarishChandra
open Representation Module CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra Representations
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

local notation "B" => ℂ ⊗[ℝ] A
local notation "θ" => complexificationLieEquiv P.theta
local notation "pt" => WithConv ((B) →ₐ[ℂ] ℂ)

/-- A central element implementing the Cartan involution. -/
def Inner (P : CartanPair A g) [ρP : P.pairCoordinates.Presentation] : Prop :=
  ∃ k : pt, (∀ q, k * q = q * k) ∧ ∀ x, atPoint k.ofConv P.adjoint x = complexificationLieEquiv P.theta x

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem Inner.twist (h : Inner P) (hs : AlgebraicPointsSeparate (B))
    (X : Representations.{0} P.pairCoordinates) : TwistInvariant X (θ) := by
  obtain ⟨k, hk, he⟩ := h
  exact TwistInvariant.of_inner X hs k hk he

/-- Compatibility of the Cartan involution with the adjoint coaction. -/
def CartanEquivariant (P : CartanPair A g) [ρP : P.pairCoordinates.Presentation] : Prop :=
  ((complexificationLieEquiv P.theta).toLieHom.toLinearMap.rTensor (B)).comp P.pairCoordinates.adjoint.coact =
    P.pairCoordinates.adjoint.coact.comp (complexificationLieEquiv P.theta).toLieHom.toLinearMap

/-- The module with its infinitesimal action precomposed by θ. -/
def twisted (h : CartanEquivariant P) (X : Representations.{0} P.pairCoordinates) :
    Representations.{0} P.pairCoordinates :=
  inflate (P := P.pairCoordinates) (Q := P.pairCoordinates) (θ).toLieHom
    (by ext D; exact cartan_fixes_inclusion P D) h X

theorem twisted_coact (h : CartanEquivariant P) (X : Representations.{0} P.pairCoordinates) :
    (twisted h X).coact = X.coact := by
  unfold twisted
  rw [inflate_coact]

theorem twist_iso (h : CartanEquivariant P) (X : Representations.{0} P.pairCoordinates) :
    TwistInvariant X (θ) ↔ Nonempty (twisted h X ≅ X) := by
  constructor
  · rintro ⟨T, hk, ht⟩
    refine ⟨isoOfLinearEquiv T ⟨ht, ?_⟩⟩
    rw [twisted_coact]
    exact hk
  rintro ⟨e⟩
  let T : (twisted h X).V ≃ₗ[ℂ] X.V := LinearEquiv.ofLinearMap (linearMap e.hom) (linearMap e.inv)
    (by rw [← linearMap_comp, e.inv_hom_id, linearMap_id])
    (by rw [← linearMap_comp, e.hom_inv_id, linearMap_id])
  have hk := (morphism_intertwines e.hom).2
  rw [twisted_coact] at hk
  exact ⟨T, hk, (morphism_intertwines e.hom).1⟩

def twistedIso (h : CartanEquivariant P) {X Y : Representations.{0} P.pairCoordinates}
    (e : X ≅ Y) : twisted h X ≅ twisted h Y where
  hom := ofMap (X := twisted h X) (Y := twisted h Y) (linearMap (X := X) (Y := Y) e.hom)
    ⟨fun x ↦ (morphism_intertwines e.hom).1 ((θ) x), by
      rw [twisted_coact,twisted_coact]
      exact (morphism_intertwines e.hom).2⟩
  inv := ofMap (X := twisted h Y) (Y := twisted h X) (linearMap (X := Y) (Y := X) e.inv)
    ⟨fun x ↦ (morphism_intertwines e.inv).1 ((θ) x), by
      rw [twisted_coact,twisted_coact]
      exact (morphism_intertwines e.inv).2⟩
  hom_inv_id := hom_ext (congrArg (linearMap (X := X) (Y := X)) e.hom_inv_id)
  inv_hom_id := hom_ext (congrArg (linearMap (X := Y) (Y := Y)) e.inv_hom_id)

/-- Hermiticity at the initial real infinitesimal character implies
invariance of the selected module under the algebraic twist. -/
theorem twist_of_form (hP : P.AdjointDefinedOverReal)
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (J : Representations.{0} P.pairCoordinates) (hirr : J.IsIrreducible)
    (hadm : J.IsHarishChandra)
    (hχ : ∃ C : PositiveCartan (ℂ ⊗[ℝ] g), C.HasRealInfinitesimalCharacter J.action)
    (H : J.InvariantHermitianForm (P.pairCoordinatesConjugation hP))
    (hH : H.toForm.Nondegenerate) : TwistInvariant J (θ) := by
  let X : HC.{0} ρP.pair := ⟨J, J.isHC_iff.mpr hadm⟩
  obtain ⟨C, hχ⟩ := hχ
  obtain ⟨T, hk, ht⟩ := (h24 X C ((ABPTV.simple_iff_irreducible (P := P) ρP X).mpr hirr) hχ).mpr
    ⟨ABPTV.InvariantHermitianForm.ofPairForm X hP H, hH⟩
  refine ⟨T, hk, fun z v ↦ ?_⟩
  change T (X.obj.lieAction ((θ) z) v) = X.obj.lieAction z (T v)
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy,
      map_add, LinearMap.add_apply]
  | tmul c Y =>
    have hc : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, complexificationLieEquiv_tmul, map_smul, LinearMap.smul_apply, map_smul,
      ht, P.isCartan.1, map_smul, LinearMap.smul_apply]

end ClassicalFPP.SectionSeven
