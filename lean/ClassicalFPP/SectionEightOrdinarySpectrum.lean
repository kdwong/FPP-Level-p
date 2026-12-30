import ClassicalFPP.SectionEightOrdinaryCoordinates
import ClassicalFPP.SectionEightOrdinaryInfinitesimal
import ClassicalFPP.SectionEightResidualOrdering
import ClassicalFPP.SectionEightMoving

/-! The spectrum of the minimal series, with all multiplicities retained. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)
local notation "𝔤" => ℂ ⊗[ℝ] g
open StarCoordinates
variable (hd : n = 2*(r+1) + δ)
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i
local notation "E₀" i:arg => C.splitPositive hd i
local notation "F₀" i:arg => C.splitNegative hd i
local notation "H₀" i:arg => T.embed (C.splitCoroot hd i)
local notation "A₀" i:arg => C.splitAxis hd i
variable (hδ : δ ≤ 1) (t : ℂ) (ξ : Fin (r+1) → ℝ)
local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "H" => T.element (splitHeight (r+1))
local notation "W" => T.inducingWeight hd t ξ
local notation "Λ₀" => T.ordinaryParameter hd t ξ

theorem parameter_first (j : I) :
    T.basis.repr (Λ₀) (a j) = (ξ j:ℂ) - 1/2 := by
  have he : (a j).val / 2 = j.val := by change 2*j.val / 2 = j.val; omega
  rw [ordinaryParameter,map_sub,Finsupp.sub_apply,T.rho_repr,T.inducing_repr_plane hd t ξ _ j he,
    shiftedExponent]
  change _ - ((n:ℂ) - 1 - ((2*j.val:ℕ):ℂ)) = _
  rw [hd]
  push_cast
  ring

theorem parameter_second (j : I) :
    T.basis.repr (Λ₀) (b j) = (ξ j:ℂ) + 1/2 := by
  have he : (b j).val / 2 = j.val := by change (2*j.val+1) / 2 = j.val; omega
  rw [ordinaryParameter,map_sub,Finsupp.sub_apply,T.rho_repr,T.inducing_repr_plane hd t ξ _ j he,
    shiftedExponent]
  change _ - ((n:ℂ) - 1 - ((2*j.val+1:ℕ):ℂ)) = _
  rw [hd]
  push_cast
  ring

include hδ in
theorem parameter_unpaired (k : Fin δ) :
    T.basis.repr (Λ₀) (unpairedSlot hd k) = t := by
  have h₁ : n = (unpairedSlot hd k).val + 1 := by
    change n = 2*(r+1) + k.val + 1
    omega
  have h₂ (j : I) : (unpairedSlot hd k).val / 2 ≠ j.val := by
    change (2*(r+1) + k.val) / 2 ≠ j.val
    omega
  rw [ordinaryParameter,map_sub,Finsupp.sub_apply,T.rho_repr,T.inducing_repr,
    Finset.sum_eq_zero (fun j _ ↦ if_neg (h₂ j)),add_zero]
  have h : (n:ℂ) = (unpairedSlot hd k).val + (1:ℂ) := by exact_mod_cast h₁
  rw [h]
  ring

include hδ in
/-- The ordinary parameter in the full type D Cartan has the two entries
of each reduced-norm exponent and the determinant exponent on the unpaired line. -/
theorem ordinary_absolute_spectrum (u : ℝ) (hn : ∀ j, 0 ≤ ξ j)
    (k : I ⊕ (I ⊕ Fin δ)) :
    |(T.basis.repr (T.ordinaryParameter hd (u:ℂ) ξ) (residualOrdering hd k)).re| =
      SectionEight.entry ξ δ u k := by
  rcases k with j|j|k
  · rw [residualOrdering_second,T.parameter_second,SectionEight.entry]
    have h : (0:ℝ) ≤ ξ j + 1/2 := by linarith [hn j]
    have he : (ξ j:ℂ) + 1/2 = ((ξ j + 1/2 : ℝ) : ℂ) := by push_cast <;> rfl
    rw [he,Complex.ofReal_re,abs_of_nonneg h]
  · rw [residualOrdering_first,T.parameter_first,SectionEight.entry]
    have he : (ξ j:ℂ) - 1/2 = ((ξ j - 1/2 : ℝ) : ℂ) := by push_cast <;> rfl
    rw [he,Complex.ofReal_re]
  rw [residualOrdering_unpaired,T.parameter_unpaired hd hδ,Complex.ofReal_re,SectionEight.entry]

end ClassicalFPP.SectionEight.DiagonalChamber
