import SharedGK.Modules.Basic
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.SectionSixAxisParameters
import ClassicalFPP.SectionSixCartanSigns

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [ρ : M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)} (E : R.SplitCoordinates a)
  (c : R.CartanSigns I)

namespace CartanSigns

/-- The sign at a real line fixes its exponent throughout the ray. -/
theorem fixes_line (i : Fin R.f) (t : ℝ) :
    c.reflection (.inl (R.realAxis i)) * R.lineAt I t i = R.lineAt I t i := by
  have h := congrArg (fun X : Matrix R.LargeAxis R.Axis ℝ ↦ X (.inl (R.realAxis i)) (R.realAxis i))
    (c.fixes t)
  simp only [Matrix.diagonal_mul, splitMatrix, Matrix.of_apply, if_true] at h
  exact h

theorem moving_sign (i : Fin R.f) (hi : i ∈ I) :
    c.reflection (.inl (R.realAxis i)) = 1 := by
  have h := c.fixes_line i 1
  rw [lineAt_moving hi, mul_add, mul_one] at h
  have h' := c.fixes_line i 0
  rw [lineAt_zero] at h'
  rw [h'] at h
  exact add_left_cancel h

/-- The correction fixes the initial inducing character as well as
the whole direction. No distinctness of the fixed exponents is needed. -/
theorem fixed_parameters (x y : a)
    (hl : ∀ i, E y (.inl i) = (c.reflection (.inl (R.realAxis i)) : ℂ) * E x (.inl i))
    (hp : ∀ j, E y (.inr j) = E x (.inr j)) :
    R.parameterAt E R.x y = R.parameterAt E R.x x ∧
    R.lineDirection E I y = R.lineDirection E I x := by
  constructor
  · rw [parameterAt_apply,parameterAt_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := c.fixes_line i 0
      rw [lineAt_zero] at h
      rw [hl,← mul_assoc,mul_comm (R.x i : ℂ),← Complex.ofReal_mul,h]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hp]
  rw [lineDirection_apply,lineDirection_apply]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hl,c.moving_sign i hi,Complex.ofReal_one,one_mul]

end CartanSigns

/-- The reflection in the real frame gives the Cartan symmetry of
the normalized family from the untwisted inducing action. -/
theorem frame_of_orthogonal_correction
    (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ x, atPoint k.ofConv P.adjoint ((θ) x.val) = (j x).val)
    (β : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hβ : ∀ q, k * WithConv.toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) =
      WithConv.toConv ((β q).comp N.parabolicData.compact.coordinate.toAlgHom) * k)
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (j x)) z) = Z.action (N.parabolicData.projection x) (U z))
    (hK : ∀ q z, U (atPoint (β q) Z.coaction z) = atPoint q Z.coaction (U z))
    (hker : ∀ x, N.parabolicData.projection (j x) = 0 ↔ N.parabolicData.projection x = 0)
    (hl : ∀ x i, E (S.projection (j x)) (.inl i) =
      (c.reflection (.inl (R.realAxis i)) : ℂ) * E (S.projection x) (.inl i))
    (hp : ∀ x i, E (S.projection (j x)) (.inr i) = E (S.projection x) (.inr i)) :
    FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I) :=
  .reflection ρ.separates k j hj β hβ U hZ hK hker
    (fun x ↦ (CartanSigns.fixed_parameters E c _ _ (hl x) (hp x)).1)
    (fun x ↦ (CartanSigns.fixed_parameters E c _ _ (hl x) (hp x)).2)

end IntegralDatum
end ClassicalFPP.SectionSix
