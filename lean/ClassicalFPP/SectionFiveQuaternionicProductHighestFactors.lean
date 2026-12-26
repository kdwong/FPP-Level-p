import ClassicalFPP.SectionFiveQuaternionicProductHighest
import ClassicalFPP.SectionFourTensorHighestFactors
import ClassicalFPP.SectionFiveQuaternionicSignedHighestNeighbor

/-! The prescribed highest weights in the two factors of an original quaternionic compact type. -/

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "H₁" => minusculeCartan (I := Fin (p + 1))
local notation "H₂" => minusculeCartan (I := Fin (q + 1))
local notation "N₁" => minusculePositiveAlgebra p
local notation "N₂" => minusculePositiveAlgebra q
local notation "T₀" => originalQuaternionicCompactCartan (p + 1) (q + 1)
local notation "f" => originalQuaternionicCompactLieEquiv (p + 1) (q + 1)
local notation "e" => originalQuaternionicCompactCartanEquiv (p + 1) (q + 1)
local notation "W" => originalQuaternionicCompactWeightEquiv (p + 1) (q + 1)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

private theorem positive_pair_lift
    (X : LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) (hX : X ∈ N₁) (hY : Y ∈ N₂) :
    (f).symm (X, Y) ∈ positiveRootSubalgebra (D).h (D).positiveElement := by
  have h : (f).symm (X, Y) ∈
      ((N₁).toSubmodule.prod (N₂).toSubmodule).comap (f).toLinearEquiv.toLinearMap := by
    change (f) ((f).symm (X, Y)) ∈ (N₁).toSubmodule.prod (N₂).toSubmodule
    rw [(f).apply_symm_apply]
    exact ⟨hX, hY⟩
  have he := congrArg (fun N : Submodule ℂ (P).k ↦ (f).symm (X, Y) ∈ N)
    (originalQuaternionicStandardPositiveSubalgebra_succ p q)
  exact he.mpr h

/-- A product compact type of prescribed highest weight has the same prescribed highest weights in its two factors. -/
theorem originalQuaternionic_productType_highest_factors
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hprod : IsRationalProductCompactType τ η δ)
    (μ : Module.Dual ℂ H₁) (ν : Module.Dual ℂ H₂)
    (hδ : (D).IsHighestWeight δ (W (μ, ν))) :
    OriginalCompactTypeHighest p τ μ ∧ OriginalCompactTypeHighest q η ν := by
  letI := τ.action
  letI := η.action
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let a₁ := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
  let a₂ := (lieAction (Fin η.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (q + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) :=
    LieRingModule.compLieHom _ a₁
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin τ.dim → ℂ) :=
    LieModule.compLieHom _ a₁
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) (Fin η.dim → ℂ) :=
    LieRingModule.compLieHom _ a₂
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) (Fin η.dim → ℂ) :=
    LieModule.compLieHom _ a₂
  obtain ⟨F, hF⟩ := hprod
  obtain ⟨w, hw, hwT, hwN⟩ :=
    (isHighestWeight_iff_compactRationalLieAction (D) δ (W (μ, ν))).mp hδ
  obtain ⟨t, rfl⟩ := hF.2 w
  have ht : t ≠ 0 := fun hz ↦ hw ((congrArg F hz).trans (map_zero F))
  have hnat (Y : (P).k) (z : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) :
      compactRationalLieAction P δ.action Y (F z) =
        F (compactRationalLieAction P (productRationalTensor τ.action η.action) Y z) := by
    have hd := differential_natural ((compactTangentEquiv P).symm Y) F z
    exact hd
  have hop (Y : (P).k) :
      compactRationalLieAction P (productRationalTensor τ.action η.action) Y =
        TensorProduct.map (a₁ ((f) Y).1) (LinearMap.id : (Fin η.dim → ℂ) →ₗ[ℂ] _) +
          TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (a₂ ((f) Y).2) := by
    apply TensorProduct.ext'
    intro u v
    simpa only [a₁, a₂, LieHom.comp_apply, LieEquiv.coe_coe, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.id_apply] using
      originalQuaternionic_productTensor_differential (p + 1) (q + 1) τ η Y u v
  have hcart (A : H₁) (B : H₂) : (f) ((e).symm (A, B)).val = (A.val, B.val) :=
    congrArg (fun Z : H₁ × H₂ ↦ (Z.1.val, Z.2.val)) ((e).apply_symm_apply (A, B))
  have hweight (A : H₁) (B : H₂) : W (μ, ν) ((e).symm (A, B)) = μ A + ν B :=
    congrArg (fun Z : H₁ × H₂ ↦ μ Z.1 + ν Z.2) ((e).apply_symm_apply (A, B))
  have hCartan (A : H₁) (B : H₂) :
      (TensorProduct.map (a₁ A.val) (LinearMap.id : (Fin η.dim → ℂ) →ₗ[ℂ] _) +
        TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (a₂ B.val)) t =
      (μ A + ν B) • t := by
    apply hF.1
    calc
      _ = F (compactRationalLieAction P (productRationalTensor τ.action η.action)
          ((e).symm (A, B)).val t) := by
        exact congrArg F (by simpa only [hcart] using
          (LinearMap.congr_fun (hop ((e).symm (A, B)).val) t).symm)
      _ = compactRationalLieAction P δ.action ((e).symm (A, B)).val (F t) := (hnat _ t).symm
      _ = W (μ, ν) ((e).symm (A, B)) • F t := hwT _
      _ = (μ A + ν B) • F t := congrArg (fun z : ℂ ↦ z • F t) (hweight A B)
      _ = _ := (map_smul F _ t).symm
  have hPositive (Y : (P).k)
      (hY : Y ∈ positiveRootSubalgebra (D).h (D).positiveElement) :
      (TensorProduct.map (a₁ ((f) Y).1) (LinearMap.id : (Fin η.dim → ℂ) →ₗ[ℂ] _) +
        TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (a₂ ((f) Y).2)) t = 0 := by
    apply hF.1
    calc
      _ = F (compactRationalLieAction P (productRationalTensor τ.action η.action) Y t) :=
        congrArg F (LinearMap.congr_fun (hop Y) t).symm
      _ = compactRationalLieAction P δ.action Y (F t) := (hnat Y t).symm
      _ = 0 := hwN ⟨Y, hY⟩
      _ = _ := (map_zero F).symm
  apply exists_tensor_factor_highestWeightVectors H₁ N₁ H₂ N₂ μ ν t ht
  · intro A
    change TensorProduct.map (a₁ A.val) (LinearMap.id : (Fin η.dim → ℂ) →ₗ[ℂ] _) t = μ A • t
    simpa using hCartan A 0
  · intro X
    change TensorProduct.map (a₁ X.val) (LinearMap.id : (Fin η.dim → ℂ) →ₗ[ℂ] _) t = 0
    have hY := positive_pair_lift p q X.val 0 X.property (N₂).zero_mem
    simpa only [(f).apply_symm_apply, Prod.fst, Prod.snd, map_zero,
      TensorProduct.map_zero_right, add_zero, LinearMap.add_apply, LinearMap.zero_apply] using
        hPositive ((f).symm (X.val, 0)) hY
  · intro B
    change TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (a₂ B.val) t = ν B • t
    simpa using hCartan 0 B
  · intro X
    change TensorProduct.map (LinearMap.id : (Fin τ.dim → ℂ) →ₗ[ℂ] _) (a₂ X.val) t = 0
    have hY := positive_pair_lift p q 0 X.val (N₁).zero_mem X.property
    simpa only [(f).apply_symm_apply, Prod.fst, Prod.snd, map_zero,
      TensorProduct.map_zero_left, zero_add, LinearMap.add_apply, LinearMap.zero_apply] using
        hPositive ((f).symm (0, X.val)) hY

/-- Every compact type of the prescribed highest weight has a neighbour of
each dominant nonnegative pair of signed shifted weights. -/
theorem originalQuaternionic_signed_highest_neighbor
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
    (hδ : (D).IsHighestWeight δ (W
      (minusculeRowWeight (fun k ↦ (α k : ℂ)), minusculeRowWeight (fun k ↦ (β k : ℂ)))))
    (s : Fin (p + 1) ⊕ Fin (p + 1)) (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift α s) ∧ ∀ k, 0 ≤ minusculeShift α s k)
    (ht : Antitone (minusculeShift β t) ∧ ∀ k, 0 ≤ minusculeShift β t k) :
    ∃ θ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)),
      (D).IsHighestWeight θ (W
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) + minusculeSignedWeight s,
          minusculeRowWeight (fun k ↦ (β k : ℂ)) + minusculeSignedWeight t)) ∧
      (D).IsNeighbor δ θ := by
  let hd := originalQuaternionic_compactType_product_decomposition p q δ
  let τ := hd.choose
  let η := hd.choose_spec.choose
  have hprod := hd.choose_spec.choose_spec
  have hf := originalQuaternionic_productType_highest_factors p q τ η δ hprod _ _ hδ
  exact originalQuaternionic_signed_highest_neighbor_of_base p q τ η δ hprod
    α β hα hβ hf.1 hf.2 s t hs ht

end ClassicalFPP.SectionFive

