import ClassicalFPP.SectionFourPlaneDefiningDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerAdjointFixed

/-! The original compact differential on symmetric powers. -/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Iₖ" => 𝓘(ℝ, planeCompactRealModel)
local notation "V₁" => Fin 3 → ℂ

theorem planeSymmetricPower_complexified_differential (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k V₁))
    (hR : ∀ g (x : Fin k → V₁), R g (SymmetricPower.tprod ℂ x) =
      SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x))
    (hS : Module.Finite ℂ (Sym[ℂ]^k V₁))
    (hs : IsSmoothFiniteRepresentation (I := Iₖ) hS R)
    (Z : ℂ ⊗[ℝ] GroupLieAlgebra Iₖ planeCompactGroup)
    (x : Fin k → V₁) :
    complexifiedFiniteRepresentationDifferential hS R hs Z
      (SymmetricPower.tprod ℂ x) =
        ∑ i : Fin k, SymmetricPower.tprod ℂ (Function.update x i
          (complexifiedFiniteRepresentationDifferential inferInstance
            planeDefiningRepresentation planeDefiningRepresentation_smooth Z (x i))) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | add Z W hZ hW =>
      rw [map_add, LinearMap.add_apply, hZ, hW, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_add, LinearMap.add_apply,
        MultilinearMap.map_update_add]
  | tmul z X =>
      rw [complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply,
        finiteRepresentationDifferential_symmetricPower planeDefiningRepresentation
          inferInstance planeDefiningRepresentation_smooth k R hR hS hs,
        Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [complexifiedFiniteRepresentationDifferential_tmul,
        LinearMap.smul_apply, MultilinearMap.map_update_smul]

theorem planeSymmetricHighest_primitive (k : ℕ)
    (R : Representation ℂ planeCompactGroup (Sym[ℂ]^k V₁))
    (hR : ∀ g (x : Fin k → V₁), R g (SymmetricPower.tprod ℂ x) =
      SymmetricPower.tprod ℂ (planeDefiningRepresentation g ∘ x))
    (hS : Module.Finite ℂ (Sym[ℂ]^k V₁))
    (hs : IsSmoothFiniteRepresentation (I := Iₖ) hS R) :
    let d := (complexifiedFiniteRepresentationLieHom hS R hs).comp
      planeCompactLieEquiv.symm.toLieHom
    letI : LieRingModule compactLie (Sym[ℂ]^k V₁) :=
      LieRingModule.compLieHom _ d
    letI : LieModule ℂ compactLie (Sym[ℂ]^k V₁) :=
      LieModule.compLieHom _ d
    compact_sl2.HasPrimitiveVectorWith (planeSymmetricHighest k) (2 * (k : ℂ)) := by
  let d := (complexifiedFiniteRepresentationLieHom hS R hs).comp
    planeCompactLieEquiv.symm.toLieHom
  letI : LieRingModule compactLie (Sym[ℂ]^k V₁) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ compactLie (Sym[ℂ]^k V₁) := LieModule.compLieHom _ d
  constructor
  · exact planeSymmetricHighest_ne_zero k
  · change complexifiedFiniteRepresentationDifferential hS R hs
      (planeCompactLieEquiv.symm cartanH) (planeSymmetricHighest k) =
        (2 * (k : ℂ)) • planeSymmetricHighest k
    rw [planeSymmetricHighest,
      planeSymmetricPower_complexified_differential k R hR hS hs]
    have hq : complexifiedFiniteRepresentationDifferential inferInstance
        planeDefiningRepresentation planeDefiningRepresentation_smooth
        (planeCompactLieEquiv.symm cartanH) planeDefiningHighest =
          (2 : ℂ) • planeDefiningHighest := by
      change planeDefiningLieHom cartanH planeDefiningHighest = _
      exact planeDefiningHighest_primitive.lie_h
    simp_rw [hq]
    have ht (i : Fin k) : SymmetricPower.tprod ℂ
        (Function.update (fun _ : Fin k ↦ planeDefiningHighest) i
          ((2 : ℂ) • planeDefiningHighest)) =
        (2 : ℂ) • planeSymmetricHighest k := by
      simpa [planeSymmetricHighest, Function.update_eq_self] using
        (SymmetricPower.tprod ℂ (ι := Fin k) (M := V₁)).map_update_smul
          (fun _ ↦ planeDefiningHighest) i (2 : ℂ) planeDefiningHighest
    change (∑ i : Fin k, SymmetricPower.tprod ℂ
      (Function.update (fun _ : Fin k ↦ planeDefiningHighest) i
        ((2 : ℂ) • planeDefiningHighest))) =
          (2 * (k : ℂ)) • planeSymmetricHighest k
    calc
      _ = ∑ _i : Fin k, (2 : ℂ) • planeSymmetricHighest k :=
        Finset.sum_congr rfl (fun i _ ↦ ht i)
      _ = (2 * (k : ℂ)) • planeSymmetricHighest k := by
        simp only [Finset.sum_const, Finset.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        ring
  · change complexifiedFiniteRepresentationDifferential hS R hs
      (planeCompactLieEquiv.symm raisingE) (planeSymmetricHighest k) = 0
    rw [planeSymmetricHighest,
      planeSymmetricPower_complexified_differential k R hR hS hs]
    have hq : complexifiedFiniteRepresentationDifferential inferInstance
        planeDefiningRepresentation planeDefiningRepresentation_smooth
        (planeCompactLieEquiv.symm raisingE) planeDefiningHighest = 0 := by
      change planeDefiningLieHom raisingE planeDefiningHighest = 0
      exact planeDefiningHighest_primitive.lie_e
    simp_rw [hq]
    simp

end ClassicalFPP.SectionFour.RealPlane
