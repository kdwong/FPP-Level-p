import SharedGK.Modules.Basic
import AlgebraicFPP.ImaginaryBasisNorm
import ClassicalFPP.CartanHermitianCore
import AlgebraicFPP.CompactPair

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

open LieAlgebra
open scoped ComplexConjugate

namespace CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g]
  [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g}
  (D : CompactWeightData P)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (ℂ ⊗[ℝ] g)

/-- For an imaginary basis of compact Cartan vectors, mutual
orthogonality and equal lengths suffice to identify the Killing norm.
Positivity follows from the Cartan involution. -/
theorem hasKillingNorm_of_basis {I : Type} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ D.h) (o : I)
    (hconj : ∀ i, complexificationConjugation g (b i).val.val = -(b i).val.val)
    (hdiag : ∀ i k, κ (b i).val.val (b k).val.val =
      if i = k then κ (b o).val.val (b o).val.val else 0)
    (hform : ∀ μ : Module.Dual ℂ D.h, D.weightForm μ μ =
      (∑ i, conj (μ (b i)) * μ (b i)).re) : D.HasKillingNorm := by
  letI := P.complex_isKilling
  let j : D.h →ₗ[ℂ] 𝔤 := P.k.incl.toLinearMap.comp D.h.incl.toLinearMap
  let γ := (complexificationConjugation g).toLinearMap.toAddMonoidHom
  have hc : ∀ z : ℂ, ∀ x : 𝔤, γ (z • x) = conj z • γ x :=
    complexificationConjugation_smul g
  have hb : ∀ i, γ (j (b i)) = -j (b i) := hconj
  have hinj : Function.Injective j := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let x := j (b o)
  have hx : x ≠ 0 := (map_ne_zero_iff j hinj).mpr (b.ne_zero o)
  have he : P.cartanHermitianForm x x = κ x x := by
    refine (P.cartanHermitianForm_compact x (b o).val).trans ?_
    change -κ (γ (j (b o))) x = κ x x
    rw [hb,map_neg,LinearMap.neg_apply,neg_neg]
  have hr : 0 < (κ x x).re := he ▸ P.cartanHermitianForm_positive x hx
  have hr' : ((κ x x).re : ℂ) = κ x x := by
    apply Complex.conj_eq_iff_re.mp
    rw [← he]
    exact P.cartanHermitianForm_symm.eq x x
  have hd (i k : I) : κ (j (b i)) (j (b k)) =
      if i = k then ((κ x x).re : ℂ) else 0 := by
    rw [hr']
    exact hdiag i k
  refine ⟨conjugate_of_imaginary_basis j γ hc b hb,_,hr,fun μ ↦ ?_⟩
  obtain ⟨Y,hY,hb'⟩ := norm_of_imaginary_basis j γ hc b hb (κ) _ hr hd μ
  exact ⟨Y,hY,(hform μ).trans hb'⟩

end CompactWeightData
end ClassicalFPP
