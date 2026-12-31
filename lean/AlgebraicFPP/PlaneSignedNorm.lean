import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignedAxes
import AlgebraicFPP.PlaneCutLowest

/-! The compact norm estimate for the two terminal orientations. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)

open RationalComodule
variable {r b : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) (hr : r ≤ b) (E : Basis (Fin r ⊕ Fin b) ℂ D.h)
  {μ σ : CompactType A} {χ ψ : Dual ℂ D.h} {a p : Fin r → ℕ} {q : Fin b → ℕ}


variable (s : PlaneSigns r b 0 1) (L : PlaneCoordinates D E)
include C L in
theorem plane_prefix_signed (hψ : D.IsHighestWeight σ ψ)
    (hy : PlaneRows E.dualBasis p q ψ)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (T : (Fin σ.dim → ℂ) →ₗ[ℂ] W) (hT : T ≠ 0)
    (d : Fin r → ℤ) (hd : ∀ i, (a i : ℤ) + 1 ≤ d i)
    (h : ∀ i z, T (P.compactRationalAction σ.action (D.h.incl (pairedPlane hr (signedAxes E s) i)) z) =
      (d i : ℂ) • T z)
    (k : ℕ) (hk : k ≤ r) : prefixSum (fun i ↦ (a i : ℤ)) k ≤
      prefixSum (fun i ↦ (p i : ℤ) + q (Fin.castLE hr i)) k := by
  have hg (γ : D.h.root) (hn : (γ.1 D.positiveElement).re < 0) :
      (γ.1 (pairedPrefix hr (signedAxes E s) k)).re ≤ 0 :=
    L.chamber.signed_dominant E s hr hk (γ := γ.1.toLinear)
      (L.roots ▸ Set.mem_range_self γ) hn
  have hh := (upper_from_coefficient C hψ _ hg T hT _ (prefix_intertwines hr (signedAxes E s) T d h k)).trans
    (prefix_estimate hr (signedAxes E s) ((planeRows_signed s E).mpr hy) k)
  rw [Complex.intCast_re,Int.cast_le] at hh
  apply le_of_add_le_add_right (a := prefixSum (fun _ : Fin r ↦ (1 : ℤ)) k)
  simp only [prefixSum,← Finset.sum_add_distrib] at hh ⊢
  refine le_trans (b := ∑ i : Fin r, if i.val < k then d i else 0) ?_ (hh.trans ?_)
  · apply Finset.sum_le_sum
    intro i _
    split <;> simp [hd i]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp


#print axioms plane_prefix_signed
end ClassicalFPP.SectionSeven
