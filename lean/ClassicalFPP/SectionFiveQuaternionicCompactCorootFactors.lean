import ClassicalFPP.SectionFiveQuaternionicCompactCoroot

/-! Factor coordinates of the canonical compact coroots. -/

noncomputable section

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "D" => originalQuaternionicCompactLieEquiv p q
local notation "C" => originalQuaternionicCompactCartanEquiv p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

theorem originalQuaternionicCompactCartanEquiv_val (z : T) :
    D z.val = ((C z).1.val, (C z).2.val) := rfl

private def leftFactor (x : LieAlgebra.Symplectic.sp (Fin p) ℂ) : (P).k :=
  (D).symm (x, 0)

theorem leftFactor_rootSpace (α : (H).root)
    (x : rootSpace H (α.1 : H → ℂ)) :
    leftFactor p q x.val ∈
      rootSpace T ((originalQuaternionicCompactRootEquiv p q (.inl α)).1 : T → ℂ) := by
  have hx := (originalQuaternionicCompactRootSpace_iff p q α.1.toLinear 0
    (leftFactor p q x.val)).mpr ?_
  · change (leftFactor p q x.val) ∈
      rootSpace T ((originalQuaternionicCompactRootEquiv p q (.inl α)).1.toLinear : T → ℂ)
    rw [originalQuaternionicCompactRootEquiv_inl_toLinear]
    exact hx
  · simp only [leftFactor, LieEquiv.apply_symm_apply]
    exact ⟨⟨x.property, fun h ↦ False.elim (h rfl)⟩,
      ⟨zero_mem _, fun _ ↦ trivial⟩⟩

theorem leftFactor_negativeRootSpace (α : (H).root)
    (y : rootSpace H (fun z ↦ -α.1 z)) :
    leftFactor p q y.val ∈
      rootSpace T (fun z ↦
        -(originalQuaternionicCompactRootEquiv p q (.inl α)).1 z) := by
  let W := originalQuaternionicCompactWeightEquiv p q
  let γ := originalQuaternionicCompactRootEquiv p q (.inl α)
  have hγ : γ.1.toLinear = W (α.1.toLinear, 0) :=
    originalQuaternionicCompactRootEquiv_inl_toLinear p q α
  have hneg : -γ.1.toLinear = W (-α.1.toLinear, 0) := by
    rw [hγ]
    calc
      -W (α.1.toLinear, 0) = W (-(α.1.toLinear, 0)) :=
        (map_neg W (α.1.toLinear, 0)).symm
      _ = W (-α.1.toLinear, 0) := by simp
  have hy := (originalQuaternionicCompactRootSpace_iff p q (-α.1.toLinear) 0
    (leftFactor p q y.val)).mpr ?_
  · have hfun : (fun z : T ↦ -γ.1 z) =
        (W (-α.1.toLinear, 0) : T → ℂ) := by
      funext z
      simpa only [LinearMap.neg_apply, Weight.toLinear_apply] using
        LinearMap.congr_fun hneg z
    rw [hfun]
    exact hy
  · simp only [leftFactor, LieEquiv.apply_symm_apply]
    exact ⟨⟨y.property, fun h ↦ False.elim (h rfl)⟩,
      ⟨zero_mem _, fun _ ↦ trivial⟩⟩

theorem originalQuaternionicCompactCoroot_inl (α : (H).root) :
    C (originalQuaternionicCompactCoroot p q
      (originalQuaternionicCompactRootEquiv p q (.inl α))) =
        (IsKilling.coroot α.1, 0) := by
  let γ := originalQuaternionicCompactRootEquiv p q (.inl α)
  let z : T := (C).symm (IsKilling.coroot α.1, 0)
  obtain ⟨x, y, hxy⟩ := canonicalCoroot_bracket H α
  have hx := leftFactor_rootSpace p q α x
  have hy := leftFactor_negativeRootSpace p q α y
  have hbr : ⁅leftFactor p q x.val, leftFactor p q y.val⁆ = z.val := by
    apply (D).injective
    calc
      D ⁅leftFactor p q x.val, leftFactor p q y.val⁆ =
          ⁅((x.val, 0) : LieAlgebra.Symplectic.sp (Fin p) ℂ ×
              LieAlgebra.Symplectic.sp (Fin q) ℂ), (y.val, 0)⁆ := by
            rw [LieEquiv.map_lie]
            simp [leftFactor]
      _ = ((IsKilling.coroot α.1 : H).val, 0) := by
            change (⁅x.val, y.val⁆, ⁅(0 : LieAlgebra.Symplectic.sp (Fin q) ℂ), 0⁆) = _
            simp [hxy]
      _ = D z.val := by
        simp [z, originalQuaternionicCompactCartanEquiv_val]
  have hz : γ.1 z = 2 := by
    have he := LinearMap.congr_fun
      (originalQuaternionicCompactRootEquiv_inl_toLinear p q α) z
    change γ.1 z = α.1 (C z).1 + 0 at he
    rw [he]
    simp only [z, LieEquiv.apply_symm_apply, add_zero]
    exact IsKilling.root_apply_coroot ((H).isNonZero_coe_root α)
  have hcoroot : z = IsKilling.coroot γ.1 :=
    IsKilling.eq_coroot_of_mem_corootSpace_of_two γ.1
      ((mem_corootSpace γ.1).mpr
        (Submodule.subset_span ⟨leftFactor p q x.val, hx,
          leftFactor p q y.val, hy, hbr⟩)) hz
  change C (IsKilling.coroot γ.1) = _
  rw [← hcoroot]
  exact (C).apply_symm_apply _

private def rightFactor (x : LieAlgebra.Symplectic.sp (Fin q) ℂ) : (P).k :=
  (D).symm (0, x)

theorem rightFactor_rootSpace (β : (J).root)
    (x : rootSpace J (β.1 : J → ℂ)) :
    rightFactor p q x.val ∈
      rootSpace T ((originalQuaternionicCompactRootEquiv p q (.inr β)).1 : T → ℂ) := by
  have hx := (originalQuaternionicCompactRootSpace_iff p q 0 β.1.toLinear
    (rightFactor p q x.val)).mpr ?_
  · change (rightFactor p q x.val) ∈
      rootSpace T ((originalQuaternionicCompactRootEquiv p q (.inr β)).1.toLinear : T → ℂ)
    rw [originalQuaternionicCompactRootEquiv_inr_toLinear]
    exact hx
  · simp only [rightFactor, LieEquiv.apply_symm_apply]
    exact ⟨⟨zero_mem _, fun _ ↦ trivial⟩,
      ⟨x.property, fun h ↦ False.elim (h rfl)⟩⟩

theorem rightFactor_negativeRootSpace (β : (J).root)
    (y : rootSpace J (fun z ↦ -β.1 z)) :
    rightFactor p q y.val ∈
      rootSpace T (fun z ↦
        -(originalQuaternionicCompactRootEquiv p q (.inr β)).1 z) := by
  let W := originalQuaternionicCompactWeightEquiv p q
  let γ := originalQuaternionicCompactRootEquiv p q (.inr β)
  have hγ : γ.1.toLinear = W (0, β.1.toLinear) :=
    originalQuaternionicCompactRootEquiv_inr_toLinear p q β
  have hneg : -γ.1.toLinear = W (0, -β.1.toLinear) := by
    rw [hγ]
    calc
      -W (0, β.1.toLinear) = W (-(0, β.1.toLinear)) :=
        (map_neg W (0, β.1.toLinear)).symm
      _ = W (0, -β.1.toLinear) := by simp
  have hy := (originalQuaternionicCompactRootSpace_iff p q 0 (-β.1.toLinear)
    (rightFactor p q y.val)).mpr ?_
  · have hfun : (fun z : T ↦ -γ.1 z) =
        (W (0, -β.1.toLinear) : T → ℂ) := by
      funext z
      simpa only [LinearMap.neg_apply, Weight.toLinear_apply] using
        LinearMap.congr_fun hneg z
    rw [hfun]
    exact hy
  · simp only [rightFactor, LieEquiv.apply_symm_apply]
    exact ⟨⟨zero_mem _, fun _ ↦ trivial⟩,
      ⟨y.property, fun h ↦ False.elim (h rfl)⟩⟩

theorem originalQuaternionicCompactCoroot_inr (β : (J).root) :
    C (originalQuaternionicCompactCoroot p q
      (originalQuaternionicCompactRootEquiv p q (.inr β))) =
        (0, IsKilling.coroot β.1) := by
  let γ := originalQuaternionicCompactRootEquiv p q (.inr β)
  let z : T := (C).symm (0, IsKilling.coroot β.1)
  obtain ⟨x, y, hxy⟩ := canonicalCoroot_bracket J β
  have hx := rightFactor_rootSpace p q β x
  have hy := rightFactor_negativeRootSpace p q β y
  have hbr : ⁅rightFactor p q x.val, rightFactor p q y.val⁆ = z.val := by
    apply (D).injective
    calc
      D ⁅rightFactor p q x.val, rightFactor p q y.val⁆ =
          ⁅((0, x.val) : LieAlgebra.Symplectic.sp (Fin p) ℂ ×
              LieAlgebra.Symplectic.sp (Fin q) ℂ), (0, y.val)⁆ := by
            rw [LieEquiv.map_lie]
            simp [rightFactor]
      _ = (0, (IsKilling.coroot β.1 : J).val) := by
            change (⁅(0 : LieAlgebra.Symplectic.sp (Fin p) ℂ), 0⁆,
              ⁅x.val, y.val⁆) = _
            simp [hxy]
      _ = D z.val := by
        simp [z, originalQuaternionicCompactCartanEquiv_val]
  have hz : γ.1 z = 2 := by
    have he := LinearMap.congr_fun
      (originalQuaternionicCompactRootEquiv_inr_toLinear p q β) z
    change γ.1 z = 0 + β.1 (C z).2 at he
    rw [he]
    simp only [z, LieEquiv.apply_symm_apply, zero_add]
    exact IsKilling.root_apply_coroot ((J).isNonZero_coe_root β)
  have hcoroot : z = IsKilling.coroot γ.1 :=
    IsKilling.eq_coroot_of_mem_corootSpace_of_two γ.1
      ((mem_corootSpace γ.1).mpr
        (Submodule.subset_span ⟨rightFactor p q x.val, hx,
          rightFactor p q y.val, hy, hbr⟩)) hz
  change C (IsKilling.coroot γ.1) = _
  rw [← hcoroot]
  exact (C).apply_symm_apply _

end ClassicalFPP.SectionFive
