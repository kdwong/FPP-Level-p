import ClassicalFPP.SectionEightLambda
import ClassicalFPP.SectionEightContract
import ClassicalFPP.SectionEightCut

/-! The parabolic of the longest interval contains the parabolic of $λ_a$. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

theorem grading_eval (α : Q.C.h.root) : α.1 Q.grading = T.root α T.compactGrading := by
  change _ = Q.C.rootSystem.root α (T.includeCompact T.compactGrading)
  rw [T.grading_eq]
  rfl

include T in
theorem grading_real (x : Fin n → ℝ) :
    let H := C.coords.symm fun i ↦ (x i : ℂ)
    ∃ Y : P.kReal, ((H : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) := by
  intro H
  rw [← T.include_eq H]
  apply imaginary_of_real_roots T (C.include_project T)
  intro α
  have h : T.root α ∈ Set.range T.root := ⟨α,rfl⟩
  rw [C.restricted_range T] at h
  have he : C.coords H = fun i ↦ (x i : ℂ) := C.coords.apply_symm_apply _
  change (T.root α H).im = 0
  rcases h.2 with ⟨⟨i⟩,_⟩|⟨i,j,_,he'|he'|he'⟩
  · exact Fin.elim0 i
  all_goals simp [he',C.basis_apply,he]

variable [Nontrivial (Fin n)]

theorem contract_contains (x : Fin n → ℝ) (d : ℕ)
    (hg : ∀ i, (C.coords T.compactGrading i).re = contract d (x i)) :
    T.ContainsLambdaAParabolic (realCoordinateWeightMap C.basis x) := by
  intro α hα
  rw [grading_eval T]
  have h : T.root α ∈ Set.range T.root := ⟨α,rfl⟩
  rw [C.restricted_range T] at h
  rcases h.2 with ⟨⟨i⟩,_⟩|⟨i,j,hij,he|he|he⟩
  · exact Fin.elim0 i
  · obtain ⟨a,ha,ha'⟩ := C.difference_formula T hij
    rw [he,ha'] at hα
    rw [he,LinearMap.sub_apply,Complex.sub_re,C.basis_apply,C.basis_apply,hg,hg]
    exact sub_nonneg.mpr (contract_mono d (sub_nonneg.mp (nonneg_of_mul_nonneg_right hα ha)))
  · obtain ⟨a,ha,ha'⟩ := C.sum_formula T hij
    rw [he,ha'] at hα
    rw [he,LinearMap.add_apply,Complex.add_re,C.basis_apply,C.basis_apply,hg,hg]
    exact contract_sum d (nonneg_of_mul_nonneg_right hα ha)
  obtain ⟨a,ha,ha'⟩ := C.sum_formula T hij
  rw [he,map_neg,ha',neg_nonneg] at hα
  rw [he,LinearMap.neg_apply,Complex.neg_re,neg_nonneg,LinearMap.add_apply,Complex.add_re,
    C.basis_apply,C.basis_apply,hg,hg]
  exact contract_sum_neg d (nonpos_of_mul_nonpos_right hα ha)

theorem longest_contains {m : Fin n → ℤ} (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2)
    {q : Module.Dual ℂ D.h} (hq : T.IsLambdaA (C.weight m) q) {d : ℕ} {t : ℤ}
    (L : Longest (Sites.ofWeight m hm hp) d t)
    (hg : ∀ i, (C.coords T.compactGrading i).re =
      if i ∈ Set.range L.index then 0 else (Sites.ofWeight m hm hp).signedContent i) :
    T.ContainsLambdaAParabolic q := by
  rw [C.lambda_eq T hm hp hq]
  apply C.contract_contains T _ d
  intro i
  rw [hg]
  split
  · exact ((L.contracted_iff i).mpr ‹_›).symm
  exact (L.contracted_outside ‹_›).symm

end StarCoordinates
end ClassicalFPP.SectionEight
