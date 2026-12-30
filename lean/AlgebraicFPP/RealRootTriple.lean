import AlgebraicFPP.CartanAdjointRoots
import Mathlib.Algebra.Lie.Sl2

/-! Positivity of the proportionality factor between adjoint root vectors. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ComplexConjugate
namespace ClassicalFPP.CartanPair

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g
local notation "B" => P.cartanHermitianForm
local notation "adj" => P.compactAdjoint

theorem cartan_diagonal_real (X : 𝔤) : (((B) X X).re:ℂ) = (B) X X :=
  Complex.ext rfl (Complex.conj_eq_iff_im.mp (P.cartanHermitianForm_symm.eq X X)).symm

/-- If the adjoint takes $E$ to a multiple of $F$ in a root triple,
the multiplier is $2\lVert E\rVert^2/\lVert H\rVert^2$. -/
theorem triple_adjoint_positive {H E F : 𝔤} (h : IsSl2Triple H E F)
    {c : ℂ} (hc : adj E = c • F) :
    ∃ b : ℝ, 0 < b ∧ c = (b:ℂ) := by
  have hh : ⁅E,H⁆ = -(E+E) := by rw [← lie_skew E H,h.lie_h_e_nsmul,two_smul]
  have he : ⁅adj E,E⁆ = c • (-H) := by
    rw [hc,show ⁅c • F,E⁆ = c • ⁅F,E⁆ from smul_lie c F E,← lie_skew F E,h.lie_e_f]
  have hs := P.compactAdjoint_ad E H E
  rw [hh,he,map_neg,LinearMap.neg_apply,map_add,LinearMap.add_apply,map_smul,
    map_neg,smul_eq_mul,mul_neg,neg_inj,← two_mul] at hs
  have hp := P.cartanHermitianForm_positive H h.h_ne_zero
  have hq := P.cartanHermitianForm_positive E h.e_ne_zero
  refine ⟨2 * ((B) E E).re / ((B) H H).re,by positivity,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,P.cartan_diagonal_real,
    P.cartan_diagonal_real]
  have hn : (B) H H ≠ 0 := by
    intro hz
    rw [hz,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact (eq_div_iff hn).mpr hs.symm

theorem adjoint_noncompact (E : 𝔤) (he : E ∈ P.p) : adj E = σ E := by
  have hc : σ (θ E) = θ (σ E) := by
    clear he
    induction E using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul c x => simp only [complexificationLieEquiv_tmul,complexificationConjugation_tmul]
  rw [compactAdjoint,← hc,P.complexificationTheta_neg he,map_neg,neg_neg]

end ClassicalFPP.CartanPair
