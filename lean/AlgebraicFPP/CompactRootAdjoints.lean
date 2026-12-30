import SharedGK.Modules.Basic
import AlgebraicFPP.CartanAdjointRoots
import ClassicalFPP.CompactLieHermitianConjugation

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


theorem compact_star_eq (X : P.k) : adj X.val = -σ X.val := by
  have hθ : complexificationLieEquiv P.theta (σ X.val) = σ X.val :=
    (SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp (P.compactLieConjugation X).property
  rw [CartanPair.compactAdjoint,hθ]

theorem diagonal_ne_zero {X : 𝔤} (hx : X ≠ 0) : (B) X X ≠ 0 := by
  intro h
  have hp := P.cartanHermitianForm_positive X hx
  rw [h,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem compact_eigenvalue {a : h.root} {X : P.k} (hn : X ≠ 0)
    (hx : ∀ T : h, ⁅T.val,X⁆ = a.val T • X)
    (T U : h) (hu : U.val.val = adj T.val.val) :
    a.val U = conj (a.val T) := by
  have hv : X.val ≠ 0 := fun e ↦ hn (Subtype.ext e)
  have he (S : h) : ⁅S.val.val,X.val⁆ = a.val S • X.val := congrArg Subtype.val (hx S)
  have hh := P.compactAdjoint_ad T.val.val X.val X.val
  rw [← hu,he,he,map_smulₛₗ,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact mul_right_cancel₀ (diagonal_ne_zero (P := P) hv) hh.symm

include hr in
/-- The compact adjoint carries a vector of weight α to a vector of
weight −α. Only stability of the compact Cartan is needed. -/
theorem compact_opposite {a : h.root} {X : P.k} (hn : X ≠ 0)
    (hx : ∀ T : h, ⁅T.val,X⁆ = a.val T • X) :
    ∃ Y : P.k, Y.val = adj X.val ∧ Y ≠ 0 ∧ ∀ T : h, ⁅T.val,Y⁆ = -a.val T • Y := by
  let Y := -(P.compactLieConjugation X)
  have hy : Y.val = adj X.val := (compact_star_eq X).symm
  refine ⟨Y,hy,neg_ne_zero.mpr ((map_ne_zero_iff _ P.compactLieConjugation.injective).mpr hn),?_⟩
  intro T
  obtain ⟨Z,hz⟩ := hr T
  let U := -Z
  have hu : U.val.val = adj T.val.val := (congrArg Neg.neg hz).trans (compact_star_eq T.val).symm
  have hw : ⁅U.val.val,X.val⁆ = a.val U • X.val := congrArg Subtype.val (hx U)
  have he := congrArg P.compactAdjoint hw
  rw [P.compactAdjoint_bracket,hu,P.compactAdjoint_involutive,P.compactAdjoint_smul,
    compact_eigenvalue h hn hx T U hu,starRingEnd_self_apply,← hy] at he
  apply Subtype.ext
  change ⁅T.val.val,Y.val⁆ = -a.val T • Y.val
  rw [neg_smul,← he,neg_neg]

end ClassicalFPP.CompactFactor
