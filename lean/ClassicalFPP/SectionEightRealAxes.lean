import ClassicalFPP.SectionEightRescaling
import ClassicalFPP.SectionEightPlaneNormalization
import ClassicalFPP.SectionEightResidualOrdering

/-! Simultaneous real normalization of the split axes without changing the compact coordinates. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i

open IsotropicRescaling
local notation "σ" => complexificationConjugation g
local notation "a" i:arg => planeFirst hd i
local notation "b" i:arg => planeSecond hd i

theorem axis_real_of_scale (s : Fin n → ℂˣ) (i : Fin r)
    (c : ℝ) (hc : 0 < c) (ha : (s (a i):ℂ) = (c:ℂ)) (hb : s (b i) = 1)
    (he : σ (C.positivePlane (a i) (b i)) = (c:ℂ)^2 • C.negativePlane (a i) (b i)) :
    σ ((C.rescaled s).splitAxis hd i) = (C.rescaled s).splitAxis hd i := by
  let u : J → ℂˣ := Sum.elim s (fun j ↦ (s j)⁻¹)
  have hp : ratio u (.inr (b i)) (.inl (a i)) = (c:ℂ)⁻¹ := by
    simp [ratio,u,hb,ha,div_eq_mul_inv]
  have hm : ratio u (.inl (a i)) (.inr (b i)) = (c:ℂ) := by
    simp [ratio,u,hb,ha]
  have hn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h : σ ((C.rescaled s).splitPositive hd i) = (C.rescaled s).splitNegative hd i := by
    rw [splitPositive,splitNegative,C.rescaled_positive,C.rescaled_negative,
      hp,hm,complexificationConjugation_smul,map_inv₀,Complex.conj_ofReal,he,smul_smul,
      sq,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rw [splitAxis,map_add,← h,complexificationConjugation_involutive,add_comm]

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] {z : Fin n → ℝ} (T : DiagonalChamber C z)

include T in
theorem exists_real_axes (hD : D.HasKillingNorm) :
    ∃ s : Fin n → ℂˣ, ∀ i, σ ((C.rescaled s).splitAxis hd i) = (C.rescaled s).splitAxis hd i := by
  choose c hc he using fun i ↦ T.plane_normalization hD _ _ (planeFirst_ne_planeSecond hd i)
  let x (i : Fin r) := Units.mk0 (c i:ℂ) (Complex.ofReal_ne_zero.mpr (hc i).ne')
  let u : Fin r ⊕ (Fin r ⊕ Fin δ) → ℂˣ := Sum.elim (fun _ ↦ 1) (Sum.elim x (fun _ ↦ 1))
  let s := u ∘ (residualOrdering hd).symm
  refine ⟨s,fun i ↦ C.axis_real_of_scale hd s i (c i) (hc i) ?_ ?_ (he i)⟩
  · change (u ((residualOrdering hd).symm (residualOrdering hd (.inr (.inl i)))):ℂ) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change u ((residualOrdering hd).symm (residualOrdering hd (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end ClassicalFPP.SectionEight.StarCoordinates
