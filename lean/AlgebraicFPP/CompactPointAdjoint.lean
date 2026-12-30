import AlgebraicFPP.CoordinateDerivative
import ClassicalFPP.CompactCartanPair
import ClassicalFPP.ComplexPointHom

/-! The adjoint action of the real points of the compact subgroup. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
namespace ClassicalFPP.CartanPair
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 2300
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] (P : CartanPair K g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "κ" => killingForm ℂ 𝔤

/-- Adjoint conjugation by a real point of the compact subgroup. -/
def pointAd (k : K₀) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  atPointLieEquiv (complexPointHom K k).ofConv P.adjoint P.preservesBracket

theorem pointAd_apply (k : K₀) (x : 𝔤) :
    P.pointAd k x = atPoint (complexPointHom K k).ofConv P.adjoint x :=
  atPointLieEquiv_apply _ _ _ _

@[simp] theorem pointAd_one (x : 𝔤) : P.pointAd 1 x = x := by
  rw [P.pointAd_apply,map_one,atPoint_convOne]

theorem pointAd_mul (k l : K₀) (x : 𝔤) :
    P.pointAd (k*l) x = P.pointAd k (P.pointAd l x) := by
  simp only [P.pointAd_apply,map_mul,atPoint_convMul]

theorem pointAd_inv (k : K₀) (x : 𝔤) : P.pointAd k⁻¹ x = (P.pointAd k).symm x := by
  apply (P.pointAd k).injective
  change P.pointAd k (P.pointAd k⁻¹ x) = P.pointAd k ((P.pointAd k).symm x)
  rw [← P.pointAd_mul,mul_inv_cancel,P.pointAd_one,LieEquiv.apply_symm_apply]

theorem pointAd_killing (k : K₀) (x y : 𝔤) :
    κ (P.pointAd k x) (P.pointAd k y) = κ x y :=
  killingForm_of_equiv_apply _ _ _

theorem pointAd_killing_inv (k : K₀) (x y : 𝔤) :
    κ x (P.pointAd k y) = κ (P.pointAd k⁻¹ x) y := by
  rw [← P.pointAd_killing k (P.pointAd k⁻¹ x) y,← P.pointAd_mul,mul_inv_cancel,P.pointAd_one]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem pointAd_compact (k : K₀) (x : P.k) : P.pointAd k x.val ∈ P.k := by
  rw [P.pointAd_apply]
  exact P.compactLie_atPoint_mem _ x.property

theorem pointAd_map (k : K₀) : P.k.map (P.pointAd k).toLieHom = P.k := by
  ext x
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact P.pointAd_compact k ⟨y,hy⟩
  · intro hx
    refine ⟨_,P.pointAd_compact k⁻¹ ⟨x,hx⟩,?_⟩
    change P.pointAd k (P.pointAd k⁻¹ x) = x
    rw [← P.pointAd_mul,mul_inv_cancel,P.pointAd_one]

/-- Restriction of adjoint conjugation to the compact Lie algebra. -/
def compactAd (k : K₀) : P.k ≃ₗ⁅ℂ⁆ P.k :=
  (P.pointAd k).ofSubalgebras _ _ (P.pointAd_map k)

theorem compactAd_apply (k : K₀) (x : P.k) :
    (P.compactAd k x).val = P.pointAd k x.val := by
  exact LieEquiv.ofSubalgebras_apply _ _ _ _ _

theorem compactAd_inv (k : K₀) (x : P.k) :
    ((P.compactAd k).symm x).val = P.pointAd k⁻¹ x.val := by
  rw [P.pointAd_inv]
  exact LieEquiv.ofSubalgebras_symm_apply _ _ _ _ _

end ClassicalFPP.CartanPair

namespace ClassicalFPP
variable {K g : Type} [CommRing K] [HopfAlgebra ℝ K] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] (P : CartanPair K g)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "K₀" => WithConv (K →ₐ[ℝ] ℝ)
local notation "σ" => complexificationConjugation g

/-- Three properties of the orbit maps used in the compact conjugacy argument. -/
structure CartanPair.CompactOrbits : Prop where
  real : ∀ (k : K₀) (x : 𝔤), σ (P.pointAd k x) = P.pointAd k (σ x)
  maximum : ∀ (x : 𝔤) (l : Module.Dual ℂ 𝔤), ∃ k : K₀,
    ∀ q : K₀, (l (P.pointAd q x)).re ≤ (l (P.pointAd k x)).re
  curves : ∀ (X : P.k), σ X.val = X.val → ∃ c : ℝ → K₀, c 0 = 1 ∧
    ∀ x : 𝔤, Variation.Derivative (fun t ↦ P.pointAd (c t) x) ⁅X.val,x⁆


end ClassicalFPP
