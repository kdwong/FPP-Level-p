import ClassicalFPP.SectionFiveQuaternionicProductDifferential
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveQuaternionicStandardPositive
import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.ProductRationalHighestWeights

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Factor highest weights determine the highest weight of any specified
rational product compact type for the original quaternionic Cartan data. -/
theorem originalQuaternionic_productType_highestWeight
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hδ : SectionFour.IsRationalProductCompactType τ η δ)
    (μ : Module.Dual ℂ (minusculeCartan (I := Fin (p + 1))))
    (ν : Module.Dual ℂ (minusculeCartan (I := Fin (q + 1))))
    (hτ : OriginalCompactTypeHighest p τ μ)
    (hη : OriginalCompactTypeHighest q η ν) :
    (D).IsHighestWeight δ (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1) (μ, ν)) := by
  letI := τ.action
  letI := η.action
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let a₁ := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
  let a₂ := (lieAction (Fin η.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (q + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ a₁
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ a₁
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
      (Fin η.dim → ℂ) := LieRingModule.compLieHom _ a₂
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
      (Fin η.dim → ℂ) := LieModule.compLieHom _ a₂
  obtain ⟨u, hu⟩ := hτ
  obtain ⟨v, hv⟩ := hη
  obtain ⟨F, hF⟩ := hδ
  have hnat (Y : (P).k) (z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      compactRationalLieAction P δ.action Y (F z) =
        F (compactRationalLieAction P (productRationalTensor τ.action η.action) Y z) := by
    have hd := differential_natural ((compactTangentEquiv P).symm Y) F z
    change compactRationalLieAction P δ.action Y (F z) =
      F (compactRationalLieAction P (productRationalTensor τ.action η.action) Y z) at hd
    exact hd
  have hw₁ (T : minusculeCartan (I := Fin (p + 1))) :
      lieAction (Fin τ.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv (p + 1)).symm T.val) u = μ T • u := by
    change ⁅(T : LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ), u⁆ = μ T • u
    exact (LieModule.mem_weightSpace _ _).mp hu.2.1 T
  have hw₂ (T : minusculeCartan (I := Fin (q + 1))) :
      lieAction (Fin η.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv (q + 1)).symm T.val) v = ν T • v := by
    change ⁅(T : LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ), v⁆ = ν T • v
    exact (LieModule.mem_weightSpace _ _).mp hv.2.1 T
  have hn₁ (X : LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (hX : X ∈ minusculePositiveAlgebra p) :
      lieAction (Fin τ.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv (p + 1)).symm X) u = 0 := by
    change ⁅X, u⁆ = 0
    exact hu.2.2 X hX
  have hn₂ (X : LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
      (hX : X ∈ minusculePositiveAlgebra q) :
      lieAction (Fin η.dim → ℂ)
        ((quaternionicCompactDefiningLieEquiv (q + 1)).symm X) v = 0 := by
    change ⁅X, v⁆ = 0
    exact hv.2.2 X hX
  have hnonzero : u ⊗ₜ[ℂ] v ≠ 0 := by
    have hi : ∃ i : Fin τ.dim, u i ≠ 0 := by
      by_contra h
      push Not at h
      apply hu.1
      funext i
      exact h i
    have hj : ∃ j : Fin η.dim, v j ≠ 0 := by
      by_contra h
      push Not at h
      apply hv.1
      funext j
      exact h j
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    intro hz
    have he := congrArg (fun z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ) ↦
      (TensorProduct.lid ℂ ℂ)
        (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) z)) hz
    simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul,
      smul_eq_mul, map_zero] at he
    exact (mul_ne_zero hi hj) he
  have hgoal : (D).IsHighestWeight δ
      (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1) (μ, ν)) := by
    rw [isHighestWeight_iff_compactRationalLieAction]
    refine ⟨F (u ⊗ₜ[ℂ] v), ?_, ?_, ?_⟩
    · exact fun h ↦ hnonzero (hF.1 (h.trans (map_zero F).symm))
    · intro T
      let A := originalQuaternionicCompactCartanEquiv (p + 1) (q + 1) T
      have he₁ : (originalQuaternionicCompactLieEquiv (p + 1) (q + 1) T.val).1 =
          A.1.val := rfl
      have he₂ : (originalQuaternionicCompactLieEquiv (p + 1) (q + 1) T.val).2 =
          A.2.val := rfl
      calc
        compactRationalLieAction P δ.action T.val (F (u ⊗ₜ[ℂ] v)) =
            F (compactRationalLieAction P (productRationalTensor τ.action η.action)
              T.val (u ⊗ₜ[ℂ] v)) := hnat T.val _
        _ = F ((μ A.1 • u) ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] (ν A.2 • v)) := by
          rw [originalQuaternionic_productTensor_differential
            (p + 1) (q + 1) τ η T.val u v, he₁, he₂, hw₁, hw₂]
        _ = (originalQuaternionicCompactWeightEquiv (p + 1) (q + 1) (μ, ν)) T •
            F (u ⊗ₜ[ℂ] v) := by
          rw [originalQuaternionicCompactWeightEquiv_apply]
          change F _ = (μ A.1 + ν A.2) • F (u ⊗ₜ[ℂ] v)
          rw [← map_smul, add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · intro Y
      have hpos :
          (originalQuaternionicCompactLieEquiv (p + 1) (q + 1) Y.val).1 ∈
              minusculePositiveAlgebra p ∧
            (originalQuaternionicCompactLieEquiv (p + 1) (q + 1) Y.val).2 ∈
              minusculePositiveAlgebra q := by
        have hy := Y.property
        change Y.val ∈ (positiveRootSubalgebra (originalQuaternionicCompactCartan
          (p + 1) (q + 1))
          (originalQuaternionicStandardPositiveElement (p + 1) (q + 1))).toSubmodule at hy
        rw [originalQuaternionicStandardPositiveSubalgebra_succ p q] at hy
        exact hy
      calc
        compactRationalLieAction P δ.action Y.val (F (u ⊗ₜ[ℂ] v)) =
            F (compactRationalLieAction P (productRationalTensor τ.action η.action)
              Y.val (u ⊗ₜ[ℂ] v)) := hnat Y.val _
        _ = F (0 ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] 0) := by
          rw [originalQuaternionic_productTensor_differential
            (p + 1) (q + 1) τ η Y.val u v, hn₁ _ hpos.1, hn₂ _ hpos.2]
        _ = 0 := by simp
  exact hgoal

end ClassicalFPP.SectionFive
