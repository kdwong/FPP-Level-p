import ClassicalFPP.SectionFiveQuaternionicProductHighest
import ClassicalFPP.SectionFourTensorHighestFactors
import ClassicalFPP.SectionFiveQuaternionicStandardPositive
import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights

/-! Highest equations in the two original compact factors, including zero rank. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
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

/-- A highest weight for the original compact factor, in any rank:
a nonzero vector has the prescribed Cartan weight and is annihilated by
the positive algebra of the selected standard positive Cartan element. -/
def OriginalCompactFactorHighest (r : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra r))
    (μ : Module.Dual ℂ (minusculeCartan (I := Fin r))) : Prop :=
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
    (∀ H : minusculeCartan (I := Fin r),
      quaternionicCompactMatrixAction r τ.action H.val v = μ H • v) ∧
    ∀ X : positiveRootSubalgebra (minusculeCartan (I := Fin r))
        (minusculeStandardPositiveElement r),
      quaternionicCompactMatrixAction r τ.action X.val v = 0

variable (p q : ℕ)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "H₁" => minusculeCartan (I := Fin p)
local notation "H₂" => minusculeCartan (I := Fin q)
local notation "N₁" => positiveRootSubalgebra H₁ (minusculeStandardPositiveElement p)
local notation "N₂" => positiveRootSubalgebra H₂ (minusculeStandardPositiveElement q)
local notation "T₀" => originalQuaternionicCompactCartan p q
local notation "f" => originalQuaternionicCompactLieEquiv p q
local notation "e" => originalQuaternionicCompactCartanEquiv p q
local notation "W" => originalQuaternionicCompactWeightEquiv p q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

private theorem positive_pair_lift
    (X : LieAlgebra.Symplectic.sp (Fin p) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin q) ℂ) (hX : X ∈ N₁) (hY : Y ∈ N₂) :
    (f).symm (X, Y) ∈ positiveRootSubalgebra (D).h (D).positiveElement := by
  have h : (f).symm (X, Y) ∈
      ((N₁).toSubmodule.prod (N₂).toSubmodule).comap (f).toLinearEquiv.toLinearMap := by
    change (f) ((f).symm (X, Y)) ∈ (N₁).toSubmodule.prod (N₂).toSubmodule
    rw [(f).apply_symm_apply]
    exact ⟨hX, hY⟩
  have he := congrArg (fun N : Submodule ℂ (P).k ↦ (f).symm (X, Y) ∈ N)
    (originalQuaternionicStandardPositiveSubalgebra p q)
  exact he.mpr h

/-- A product compact type of prescribed highest weight has the same prescribed highest weights in its two factors. -/
theorem originalQuaternionic_productType_highest_equations_all_ranks
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (η : CompactType (quaternionicCompactCoordinateAlgebra q))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (hprod : IsRationalProductCompactType τ η δ)
    (μ : Module.Dual ℂ H₁) (ν : Module.Dual ℂ H₂)
    (hδ : (D).IsHighestWeight δ (W (μ, ν))) :
    OriginalCompactFactorHighest p τ μ ∧ OriginalCompactFactorHighest q η ν := by
  letI := τ.action
  letI := η.action
  letI := δ.action
  letI := productRationalTensor τ.action η.action
  let a₁ := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv p).symm.toLieHom
  let a₂ := (lieAction (Fin η.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv q).symm.toLieHom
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
      originalQuaternionic_productTensor_differential p q τ η Y u v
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
  change (∃ u : Fin τ.dim → ℂ, u ≠ 0 ∧
      (∀ H : H₁, a₁ H.val u = μ H • u) ∧ ∀ X : N₁, a₁ X.val u = 0) ∧
    (∃ v : Fin η.dim → ℂ, v ≠ 0 ∧
      (∀ H : H₂, a₂ H.val v = ν H • v) ∧ ∀ X : N₂, a₂ X.val v = 0)
  apply exists_tensor_factor_highest_equations H₁ N₁ H₂ N₂
    a₁.toLinearMap a₂.toLinearMap μ ν t ht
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


end ClassicalFPP.SectionFive
