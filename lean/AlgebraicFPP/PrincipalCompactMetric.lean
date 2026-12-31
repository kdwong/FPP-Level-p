import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalDualMetric
import AlgebraicFPP.PlaneCartan
import ClassicalFPP.SectionSevenScalarLowest

/-! Orthogonality for the Killing norm, including both simple ideals in split dimension four. -/
noncomputable section
set_option Elab.async false
open ClassicalFPP.OrthogonalReflection
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)


local notation "E₀" => Basis.ofEquivFun (coords)
local notation "pl" => plane (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "s₀" => planeFlip (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (𝔤)

theorem compact_rotation_value (i : Fin a ⊕ Fin b) :
    ((E₀) i).val.val = Complex.I ⊗ₜ[ℝ] (pl) i := by
  let t := (Pi.single i 1 : Fin a ⊕ Fin b → ℂ)
  have ht : t = (fun q ↦ ((Pi.single i 1 : Fin a ⊕ Fin b → ℝ) q : ℂ)) := by
    funext q
    by_cases h : q = i <;> simp [t,h]
  simp only [Basis.coe_ofEquivFun]
  change ((coords).symm t).val.val = _
  rw [ht]
  exact signature_compact_real_coordinates_ambient _ _ _ _ P hθ D hD (Pi.single i 1)

theorem plane_killing_perp (i j : Fin a ⊕ Fin b) (hne : i ≠ j) :
    κ ((E₀) i).val.val ((E₀) j).val.val = 0 := by
  rw [compact_rotation_value,compact_rotation_value]
  have h := killingForm_of_equiv_apply ((s₀) i)
    (Complex.I ⊗ₜ[ℝ] (pl) i) (Complex.I ⊗ₜ[ℝ] (pl) j)
  rw [planeFlip,complexificationLieEquiv_tmul,complexificationLieEquiv_tmul,
    flipReal_plane,flipReal_plane,if_pos rfl,if_neg (Ne.symm hne),
    TensorProduct.tmul_neg,map_neg,LinearMap.neg_apply] at h
  exact neg_eq_self.mp h

include C in
theorem compact_gram_of_killing (hε : ε ≤ 1) (hδ : δ ≤ 1) (hN : D.HasKillingNorm) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, D.weightForm (e₀ i) (e₀ j) = if i = j then c else 0 := by
  apply scalar_gram_of_equal_diagonal (e₀) (fun x y ↦ D.weightForm x y) D.positive
    (signature_compact_weightForm_diagonal_eq P hθ D Q C hD hε hδ)
  exact D.compact_dual_perp (E₀) hN (plane_killing_perp P hθ D hD)
    (fun i T Y he ↦ by
      rw [Basis.dualBasis_apply,Basis.ofEquivFun_repr_apply]
      exact signature_compact_coordinates_real_of_pure_imaginary _ _ _ _ P hθ D hD T Y.val he i)

#print axioms compact_gram_of_killing
end ClassicalFPP.SectionSeven
