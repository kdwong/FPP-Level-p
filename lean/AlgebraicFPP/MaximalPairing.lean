import AlgebraicFPP.CompactPointAdjoint
import AlgebraicFPP.CompactChamber

/-! The commuting and sign conditions at a maximum of the Killing pairing. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
namespace ClassicalFPP.CartanPair
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair K g}

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "σ" => complexificationConjugation g
local notation "κ" => killingForm ℂ 𝔤

/-- The real part of the Killing pairing is maximal on the compact orbit
of the first argument when evaluated at the identity. -/
def MaximalPairing (P : CartanPair K g) (Y J : 𝔤) : Prop :=
  ∀ k : K₀, (κ (P.pointAd k Y) J).re ≤ (κ Y J).re

variable (hP : P.CompactOrbits)
include hP

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem CompactOrbits.exists_maximal (H J : 𝔤) :
    ∃ k : K₀, P.MaximalPairing (P.pointAd k H) J := by
  obtain ⟨k,hk⟩ := hP.maximum H ((κ).flip J)
  refine ⟨k,fun q ↦ ?_⟩
  rw [← P.pointAd_mul]
  exact hk (q*k)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem MaximalPairing.first {Y J : 𝔤} (hm : P.MaximalPairing Y J)
    (X : P.k) (hX : σ X.val = X.val) :
    (κ X.val ⁅Y,J⁆).re = 0 := by
  obtain ⟨c,hc,hd⟩ := hP.curves X hX
  have he : κ ⁅X.val,Y⁆ J = κ X.val ⁅Y,J⁆ :=
    traceForm_apply_lie_apply ℂ 𝔤 𝔤 X.val Y J
  rw [← he]
  refine Variation.first (hd Y) ((κ).flip J) (fun t ↦ ?_)
  rw [hc,P.pointAd_one]
  exact hm (c t)

theorem MaximalPairing.commute {Y J : 𝔤} (hm : P.MaximalPairing Y J)
    (hY : Y ∈ P.k) (hJ : J ∈ P.k)
    (hi : σ Y = -Y) (hj : σ J = -J) : ⁅Y,J⁆ = 0 := by
  have hk := P.k.lie_mem hY hJ
  have hr : σ ⁅Y,J⁆ = ⁅Y,J⁆ := by rw [LieHom.map_lie,hi,hj,neg_lie,lie_neg,neg_neg]
  have he : (κ ⁅Y,J⁆ ⁅Y,J⁆).re = 0 := hm.first hP ⟨_,hk⟩ hr
  by_contra hn
  exact (P.real_negative hk hr hn).ne he

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem MaximalPairing.second {Y J : 𝔤} (hm : P.MaximalPairing Y J)
    (X : P.k) (hX : σ X.val = X.val) :
    0 ≤ (κ ⁅X.val,Y⁆ ⁅X.val,J⁆).re := by
  obtain ⟨c,hc,hd⟩ := hP.curves X hX
  refine Variation.second_of_maximal (hd Y) (hd J) (κ) (fun t ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [hc,P.pointAd_one,P.pointAd_one,P.pointAd_killing]
  · rw [hc,P.pointAd_one,P.pointAd_one]
    exact hm (c t)
  · rw [hc,P.pointAd_one,P.pointAd_one,P.pointAd_killing_inv]
    exact hm (c t)⁻¹

end ClassicalFPP.CartanPair
