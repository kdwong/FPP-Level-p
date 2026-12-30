import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRootPairing
import AlgebraicFPP.CompactGramData

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (h : LieSubalgebra ℂ P.k) [h.IsCartanSubalgebra]
  (hr : ∀ x : h, ∃ y : h, y.val.val = complexificationConjugation g x.val.val)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "B" => P.cartanHermitianForm
local notation "adj" => P.compactAdjoint


theorem imaginary_bracket (X Y : P.k) (he : Y.val = adj X.val) :
    σ ⁅X.val,Y.val⁆ = -⁅X.val,Y.val⁆ := by
  have h₁ : σ X.val = -Y.val := by rw [he,compact_star_eq,neg_neg]
  have h₂ : σ Y.val = -X.val := by rw [← neg_eq_iff_eq_neg,← compact_star_eq,he,
    P.compactAdjoint_involutive]
  rw [LieHom.map_lie,h₁,h₂,neg_lie,lie_neg,neg_neg,lie_skew]

include hr in
/-- On every conjugation-stable compact Cartan the normalized coroot
can be realized by a compact root triple with imaginary coroot. -/
theorem imaginary_triples : ImaginaryTriples h := by
  intro a
  obtain ⟨X,hn,hx⟩ := LieModule.exists_forall_lie_eq_smul ℂ h P.k a.val
  obtain ⟨Y,hs,hy,hw⟩ := compact_opposite h hr (a := a) hn hx
  let T : h := ⟨⁅X,Y⁆,bracket_in_cartan h (a := a) hx hw⟩
  obtain ⟨ht,he⟩ := bracket_regular h hs hy hw T rfl
  let z : ℂ := 2 / a.val T
  have hz : conj z = z := by rw [show z = 2 / a.val T from rfl,map_div₀,he,map_ofNat]
  refine ⟨z • T,z • X,Y,?_,?_,?_,?_,hw⟩
  · change (a.val : Module.Dual ℂ h) (z • T) = 2
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ ht
  · change σ (z • ⁅X.val,Y.val⁆) = -(z • ⁅X.val,Y.val⁆)
    rw [complexificationConjugation_smul,hz,imaginary_bracket X Y hs,smul_neg]
  · rw [smul_lie]
    rfl
  · intro U
    have hi : ⁅U.val,X⁆ = a.val U • X := hx U
    rw [lie_smul,hi,smul_comm]

end ClassicalFPP.CompactFactor
