import AlgebraicFPP.CompactLeviParameter
import ClassicalFPP.SectionEightRadicalShift
import ClassicalFPP.SectionEightGrading

/-! Restriction of the selected infinitesimal character to the compact centre. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {n : ℕ} (C : StarCoordinates D n) (T : BottomLayerCartan D Q)
  {Z : Representations.{0} Q.leviPair} {lam : Module.Dual ℂ Q.C.h}
  (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
  {τ : LeviCompactType B} {ξ : Module.Dual ℂ D.h}
  (hξ : T.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
  {x : Fin n → ℝ} (hg : ∀ i, (C.coords T.compactGrading i).re = x i)

include hχ hξ hocc hg in
/-- A direction constant on equal grades and opposite on distinct
indices of opposite grades annihilates every root of the Levi. -/
theorem parameter_central_direction (y : Fin n → ℂ)
    (hd : ∀ i j, i ≠ j → x i = x j → y i = y j)
    (hs : ∀ i j, i ≠ j → x i + x j = 0 → y i + y j = 0) :
    lam (T.includeCompact (C.coords.symm y)) = ξ (C.coords.symm y) := by
  refine T.parameter_eq_of_levi_roots_zero hχ hξ hocc _ ?_
  intro α ha
  rw [grading_eval T] at ha
  change T.root α (C.coords.symm y) = 0
  have h : T.root α ∈ Set.range T.root := ⟨α,rfl⟩
  rw [C.restricted_range T] at h
  rcases h.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he|he⟩
  · exact Fin.elim0 i
  · simp only [he,LinearMap.sub_apply,Complex.sub_re,C.basis_apply,hg,
      C.coords.apply_symm_apply] at ha ⊢
    exact sub_eq_zero.mpr (hd i j hij (sub_eq_zero.mp ha))
  · simp only [he,LinearMap.add_apply,Complex.add_re,C.basis_apply,hg,
      C.coords.apply_symm_apply] at ha ⊢
    exact hs i j hij ha
  simp only [he,LinearMap.neg_apply,LinearMap.add_apply,Complex.neg_re,
    Complex.add_re,C.basis_apply,hg,C.coords.apply_symm_apply,neg_eq_zero] at ha ⊢
  exact hs i j hij ha

theorem compact_repr_coordinate (ψ : Module.Dual ℂ D.h) (k : Fin n) :
    C.basis.repr ψ k = ψ (C.coords.symm (Pi.single k 1)) := by
  have h := DFunLike.congr_fun (C.basis.sum_repr ψ) (C.coords.symm (Pi.single k 1))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,C.basis_apply,
    C.coords.apply_symm_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  exact h

include hχ hξ hocc hg in
/-- If the zero grade occurs once, the corresponding entry of the
parameter is exactly the compact highest weight entry. -/
theorem parameter_isolated_zero (k : Fin n)
    (hk : ∀ i, x i = 0 ↔ i = k) :
    (C.fullBasis T).repr lam k = C.basis.repr ξ k := by
  rw [← C.repr_restrict, C.compact_repr_coordinate, C.compact_repr_coordinate,
    LinearMap.comp_apply]
  apply C.parameter_central_direction T hχ hξ hocc hg
  · intro i j _ he
    have h : i = k ↔ j = k := by rw [← hk,← hk,he]
    simp only [Pi.single_apply,h]
  intro i j hij he
  have hi : i ≠ k := by
    intro h
    rw [(hk i).mpr h,zero_add] at he
    exact hij (h.trans ((hk j).mp he).symm)
  have hj : j ≠ k := by
    intro h
    rw [(hk j).mpr h,add_zero] at he
    exact hi ((hk i).mp he)
  simp [Pi.single_apply,hi,hj]

end ClassicalFPP.SectionEight.StarCoordinates
