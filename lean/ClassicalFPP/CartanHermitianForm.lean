import ClassicalFPP.CartanHermitianCore
import ClassicalFPP.CartanNoncompactCoaction
import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.GoodRangeUnitaryReflection

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "κ" => killingForm ℂ 𝔤
local notation "θ" => complexificationLieEquiv P.theta
local notation "c₀" => complexificationConjugation g₀

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

include hC in
/-- Algebraic compact point actions commute with the actual Cartan involution. -/
theorem complexificationTheta_atPoint (p : Coord →ₐ[ℂ] ℂ) (x : 𝔤) :
    (θ) (atPoint p P.adjoint x) = atPoint p P.adjoint ((θ) x) := by
  have hsum : x ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsum
  have hka : atPoint p P.adjoint a ∈ P.k := by
    have he := atPoint_natural p P.k.incl.toLinearMap (P.compactLiePair_adjoint hC) (⟨a, ha⟩ : P.k)
    change atPoint p P.adjoint a = (atPoint p ((P.compactLiePair hC).adjoint) ⟨a, ha⟩ : 𝔤) at he
    rw [he]
    exact Subtype.property _
  have hpb := P.noncompact_atPoint_mem hC p hb
  simp only [map_add, P.complexificationTheta_fixed ha, P.complexificationTheta_neg hb,
    P.complexificationTheta_fixed hka, P.complexificationTheta_neg hpb, map_neg]

variable (hP : P.AdjointDefinedOverReal)
local notation "γ" => P.pairCoordinatesConjugation hP

include hC hP in
/-- The positive Cartan form is invariant under the algebraic compact real form,
expressed at all conjugate pairs of complex algebraic points. -/
theorem cartanHermitianForm_atPoint (p : WithConv (Coord →ₐ[ℂ] ℂ)) (x y : 𝔤) :
    P.cartanHermitianForm (atPoint ((γ).coordinate.point p).ofConv P.adjoint x)
      (atPoint p.ofConv P.adjoint y) = P.cartanHermitianForm x y := by
  have hc : c₀ (atPoint ((γ).coordinate.point p).ofConv P.adjoint x) =
      atPoint p.ofConv P.adjoint (c₀ x) := by
    have he := (γ).adjoint ((γ).coordinate.point p) x
    change c₀ (atPoint ((γ).coordinate.point p).ofConv P.adjoint x) =
      atPoint ((γ).coordinate.point ((γ).coordinate.point p)).ofConv P.adjoint (c₀ x) at he
    rw [(γ).coordinate.point_involutive p] at he
    exact he
  rw [P.cartanHermitianForm_eq, hc, P.complexificationTheta_atPoint hC]
  have he := killingForm_of_equiv_apply (atPointLieEquiv p.ofConv P.adjoint P.preservesBracket)
    (c₀ x) ((θ) y)
  simp only [atPointLieEquiv_apply] at he
  rw [he, P.cartanHermitianForm_eq]

end ClassicalFPP.CartanPair
