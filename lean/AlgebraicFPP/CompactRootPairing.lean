import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRootAdjoints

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


variable {a : h.root} {X Y : P.k}

theorem bracket_in_cartan (hx : ∀ T : h, ⁅T.val,X⁆ = a.val T • X)
    (hy : ∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y) : ⁅X,Y⁆ ∈ h := by
  suffices ⁅X,Y⁆ ∈ h.normalizer by rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := h)] at this
  rw [LieSubalgebra.mem_normalizer_iff']
  intro T ht
  have he : ⁅T,⁅X,Y⁆⁆ = 0 := by
    change ⁅(⟨T,ht⟩ : h).val,⁅X,Y⁆⁆ = 0
    rw [leibniz_lie,hx ⟨T,ht⟩,hy ⟨T,ht⟩,smul_lie,lie_smul,neg_smul,add_neg_cancel]
  rw [he]
  exact h.zero_mem

theorem bracket_pairing (hstar : Y.val = adj X.val)
    (hy : ∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y) (T : h) :
    (B) ⁅X.val,Y.val⁆ T.val.val = a.val T * (B) Y.val Y.val := by
  have hv : ⁅T.val.val,Y.val⁆ = -a.val T • Y.val := congrArg Subtype.val (hy T)
  rw [P.compactAdjoint_ad,← hstar,← lie_skew Y.val T.val.val,hv,neg_smul,
    neg_neg,map_smul,smul_eq_mul]

/-- The bracket of a nonzero compact root vector and its adjoint
represents the root under the positive Cartan form, up to a real
positive scalar. -/
theorem bracket_regular (hstar : Y.val = adj X.val) (hn : Y ≠ 0)
    (hy : ∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y)
    (U : h) (hu : U.val = ⁅X,Y⁆) : a.val U ≠ 0 ∧ conj (a.val U) = a.val U := by
  have hnY := diagonal_ne_zero (P := P) (show Y.val ≠ 0 from fun e ↦ hn (Subtype.ext e))
  have hb (T : h) : (B) U.val.val T.val.val = a.val T * (B) Y.val Y.val := by
    rw [hu]
    exact bracket_pairing h hstar hy T
  have hnU : U.val.val ≠ 0 := by
    intro he
    have hne : a.val.IsNonZero := (Finset.mem_filter.mp a.property).2
    apply hne
    funext T
    have ht := hb T
    rw [he,map_zero,LinearMap.zero_apply] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_right hnY
  constructor
  · intro ha
    apply diagonal_ne_zero (P := P) hnU
    rw [hb,ha,zero_mul]
  · apply mul_right_cancel₀ hnY
    have he := P.cartanHermitianForm_symm.eq U.val.val U.val.val
    rw [hb,map_mul,P.cartanHermitianForm_symm.eq] at he
    exact he

end ClassicalFPP.CompactFactor
