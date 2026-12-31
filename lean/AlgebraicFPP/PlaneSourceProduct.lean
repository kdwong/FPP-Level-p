import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCircleStrings
import AlgebraicFPP.PlanePointFactors
import AlgebraicFPP.PlanePairedTrial
import AlgebraicFPP.PlaneRotationDifferential
import AlgebraicFPP.PlaneCompactFrobenius

/-! Constructing the compact rows by restriction of the actual angular action. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven
open SectionSix TwoRows CompactPlane OrdinaryInduction PlaneEnd
open Representation
attribute [local instance 100] LieRing.ofAssociativeRing


variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (C : Cut α β) (E : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (N : NormalizedData P.pairCoordinates M)
  {μ : CompactType A}

variable {I J : Type} [Fintype J] {L : I → I → P.k} {K : J → J → P.k}
    {G R : Type} [Group G] [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    {r : ℕ} {l : Fin r → ℕ} {τ : Fin r → P.k}
    {δ : Representation ℂ G R} [IsIrreducible δ] {Z : Representations.{0} M}
    (U : CompactFactors (P.compactRationalAction μ.action) L K τ l)
    (e : PairedAxes r J) (rot : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (T : CircleStrings l rot Z.coaction δ)

include T in
theorem string_rows_at_source (hl : ∀ i, 2 ≤ l i)
    (hdim : finrank ℂ R * 2 ^ r = finrank ℂ U.second)
    (hu : ∀ i, N.parabolicData.ambientPair.inclusion (rot i) =
      (2 : ℂ) • (paired e τ K Complex.I i).val)
    (ha : ∀ p, ∃ (a : U.first ≃ₗ[ℂ] U.first) (q : U.second ≃ₗ[ℂ] U.second),
      ∀ v x, atPoint p μ.action (U.basis v x) = U.basis (a v) (q x))
    (g₀ : letI := planeSource N μ; letI := Z.coaction; Hom ℂ B (Fin μ.dim → ℂ) Z.V)
    (hg : letI := planeSource N μ; letI := Z.coaction; g₀ ≠ 0) :
    StringRows l (fun i ↦ tangentFunctional B (rot i)) (planeSource N μ) Z.coaction := by
  refine T.rows (e := e) (F := U.Φ) (b := U.basis) hdim (fun p ↦ ?_) (fun i v x ↦ ?_) hl U.row U.torus U.product g₀ hg
  · let j := N.parabolicData.compact.coordinate.toCoalgHom
    obtain ⟨a,q,he⟩ := ha (p.comp N.parabolicData.compact.coordinate.toAlgHom)
    exact ⟨a,q,fun v x ↦
      (corestrict_coactComponent j μ.action p.toLinearMap (U.basis v x)).trans (he v x)⟩
  have eq (y) : rowAction (planeSource N μ) (tangentFunctional B (rot i)) y =
      (2 : ℂ) • (P.compactRationalAction μ.action (paired e τ K Complex.I i) y) := by
    let _ := μ.action
    refine (corestrict_coactComponent N.parabolicData.compact.coordinate.toCoalgHom μ.action
      (tangentFunctional B (rot i)) y).trans ?_
    rw [plane_tangent N _ _ (hu i)]
    simp only [coactComponent_apply,map_smul,LinearMap.smul_apply]
    rfl
  rw [eq]
  exact tensor_rotation e U.basis (P.compactRationalAction μ.action) Complex.I_mul_I
    U.rotate U.spinor i v x

#print axioms string_rows_at_source
end ClassicalFPP.SectionSeven
