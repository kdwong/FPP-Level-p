import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalCentralSpin
import AlgebraicFPP.Symplectic.HCLines
import AlgebraicFPP.PlaneInducedLowest
import AlgebraicFPP.SpinOrdinaryVariation

/-! The same central sign on all compact types of the induced representation. -/
noncomputable section
open Module Representation ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix
open LieAlgebra
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable (F : PlaneFlags P M U r) {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}



variable {D : CompactWeightData P}
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] {Q : ProperThetaStableParabolic P B₀}
    (C : BottomLayerCartan D Q)
    {s b : ℕ} (E : Basis (Fin s ⊕ Fin b) ℂ D.h)
    (T : SpinTorus D E)

include C in
theorem PlaneFlags.spin_sign (a : Grade r) (t : Ray)
    (ho : μ.Occurs (F.member Z ν ξ t a).coaction)
    (hZ : finrank ℂ Z.V = 1) (c : B →ₐ[ℂ] ℂ)
    (hc : ∀ q, toConv c * q = q * toConv c)
    (ha : ∀ X, atPoint c M.adjoint X = X)
    (hz : ∀ Y, atPoint T.z P.adjoint Y = Y)
    (hte : c.comp (F.flag a).parabolicData.compact.coordinate.toAlgHom = T.z)
    (hu : ∀ w, atPoint T.z μ.action w = -w)
    (hτ : τ.Occurs (F.member Z ν ξ t a).coaction) :
    ∀ w, atPoint T.z τ.action w = -w := by
  have hn := F.negative Z ν ξ a t ho (Z.irreducible_of_line hZ) c hc ha
    (fun w ↦ by rw [hte]; exact hu w)
  let _ := compactRestriction (F.flag a).parabolicData.compact.coordinate τ
  let _ := Z.coaction
  obtain ⟨f,hf⟩ := compact_occurring_plane_type (F.flag a) Z (F.character ν ξ a t)
    ((F.split a).compact_trivial _) (F.determines Z ν ξ
      (OrdinaryVariation.finite_of_line Z hZ) a t) hτ
  obtain ⟨s,hs⟩ := central_spin_scalar C E T (σ := τ) hz
  obtain ⟨v,hv⟩ : ∃ v, f.toLinearMap v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have he : atPoint c (compactRestriction (F.flag a).parabolicData.compact.coordinate τ) v =
      s • v := by
    change LinearMap.tensorComponent c.toLinearMap
      (TensorProduct.map LinearMap.id (F.flag a).parabolicData.compact.coordinate.toCoalgHom.toLinearMap
        (τ.action.coact v)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
    change atPoint (c.comp (F.flag a).parabolicData.compact.coordinate.toAlgHom) τ.action v = _
    rw [hte,hs]
  have hu' := atPoint_natural c f.toLinearMap f.map_coact v
  rw [he,map_smul,hn] at hu'
  have hs' := smul_left_injective ℂ hv (hu'.symm.trans (neg_one_smul ℂ (f v)).symm)
  intro w
  rw [hs,hs',neg_one_smul]

#print axioms PlaneFlags.spin_sign
end ClassicalFPP.SectionSeven
