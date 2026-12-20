import ClassicalFPP.LieEigenvalueCoset
import ClassicalFPP.SectionFiveMinusculeRootCoordinates
import ClassicalFPP.SectionFiveCompactPrefix

/-! Total-weight parity for the original symplectic Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

/-- The total diagonal Cartan element has only even integral adjoint weights.
This quotes the existing signed-coordinate description of symplectic roots. -/
theorem minuscule_ad_total_even_spectrum (r : ℕ) :
    (⨆ m : ℤ, (LieAlgebra.ad ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ)
      (minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val).eigenspace (2 * (m : ℂ))) = ⊤ := by
  let h := minusculeCartan (I := Fin r)
  let g := LieAlgebra.Symplectic.sp (Fin r) ℂ
  let H : h := minusculeDiagonal (fun _ ↦ 1)
  let S := ⨆ m : ℤ, (LieAlgebra.ad ℂ g H.val).eigenspace (2 * (m : ℂ))
  have he := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
  simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
  apply top_unique
  rw [← he]
  refine iSup_le fun α X hX ↦ ?_
  change X ∈ S
  by_cases hx : X = 0
  · exact hx ▸ S.zero_mem
  let a : Module.Dual ℂ h := α.toLinear
  have ha : rootSpace h (a : h → ℂ) ≠ ⊥ := by
    intro hbot
    have hXa : X ∈ rootSpace h (a : h → ℂ) := hX
    exact hx (by simpa only [hbot, LieSubmodule.mem_bot] using hXa)
  have hm : ∃ m : ℤ, a H = 2 * (m : ℂ) := by
    by_cases hz : a = 0
    · exact ⟨0, by simp [hz]⟩
    let aw : LieModule.Weight ℂ h g := ⟨a, ha⟩
    let γ : (h).root := ⟨aw, by
      simpa [LieSubalgebra.root] using
        (show aw.IsNonZero from fun heq ↦ hz (DFunLike.coe_injective heq))⟩
    obtain ⟨s, t, hst, hc⟩ := minuscule_root_signed_coordinates γ
    have hh (i : Fin r) : H.val.val (.inl i) (.inl i) = 1 :=
      minusculeCartanCoordinate_diagonal i (fun _ : Fin r ↦ (1 : ℂ))
    have hc' := hc H
    change a H = _ at hc'
    rcases s with s | s <;> rcases t with t | t
    · exact ⟨0, by simpa [SectionFour.nativeSignedDiagonal, hh] using hc'⟩
    · exact ⟨1, by norm_num [SectionFour.nativeSignedDiagonal, hh] at hc' ⊢; exact hc'⟩
    · exact ⟨-1, by norm_num [SectionFour.nativeSignedDiagonal, hh] at hc' ⊢; exact hc'⟩
    · exact ⟨0, by simpa [SectionFour.nativeSignedDiagonal, hh] using hc'⟩
  obtain ⟨m, hm⟩ := hm
  apply Submodule.mem_iSup_of_mem m
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H.val, X⁆ = (2 * (m : ℂ)) • X
  exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX H).trans
    (congrArg (fun c : ℂ ↦ c • X) hm)

/-- Every natural total Cartan weight of an irreducible symplectic module
has the same parity as the sum of the prescribed highest row. -/
theorem minuscule_total_weight_parity {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) V]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) V]
    [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ) V]
    (μ : Weight (n + 1)) (v : V)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (n + 1)))
      (minusculePositiveAlgebra n) (minusculeRowWeight (fun i ↦ (μ i : ℂ))) v)
    (a : ℕ) (w : V) (hw : w ≠ 0)
    (hweight : ⁅(minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val, w⁆ = (a : ℂ) • w) :
    a % 2 = (∑ i, μ i) % 2 := by
  have hz : ⁅(minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val, v⁆ =
      ((∑ i, μ i : ℕ) : ℂ) • v := by
    have he := (LieModule.mem_weightSpace _ _).mp hv.2.1
      (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ)))
    change ⁅(minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val, v⁆ =
      minusculeRowWeight (fun i ↦ (μ i : ℂ))
        (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))) • v at he
    simpa only [minusculeRowWeight_diagonal, mul_one, Nat.cast_sum] using he
  obtain ⟨m, hm⟩ := eigenvalue_mem_coset_of_irreducible
    (minusculeDiagonal (fun _ : Fin (n + 1) ↦ (1 : ℂ))).val 2
    ((∑ i, μ i : ℕ) : ℂ) (a : ℂ) (minuscule_ad_total_even_spectrum (n + 1))
    v w hv.1 hw hz hweight
  have hint : (a : ℤ) = ((∑ i, μ i : ℕ) : ℤ) + 2 * m := by exact_mod_cast hm
  omega

/-- The same even adjoint spectrum holds for the actual product of the
two compact symplectic matrix Lie algebras. -/
theorem minuscule_product_ad_total_even_spectrum (r s : ℕ) :
    (⨆ m : ℤ, (LieAlgebra.ad ℂ
      (LieAlgebra.Symplectic.sp (Fin r) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ)
      ((minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val,
        (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val)).eigenspace (2 * (m : ℂ))) = ⊤ := by
  let g₁ := LieAlgebra.Symplectic.sp (Fin r) ℂ
  let g₂ := LieAlgebra.Symplectic.sp (Fin s) ℂ
  let H₁ := (minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val
  let H₂ := (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val
  let T := LieAlgebra.ad ℂ (g₁ × g₂) (H₁, H₂)
  let S := ⨆ m : ℤ, T.eigenspace (2 * (m : ℂ))
  have hleft (X : g₁) : (X, (0 : g₂)) ∈ S := by
    have hx : X ∈ ⨆ m : ℤ, (LieAlgebra.ad ℂ g₁ H₁).eigenspace (2 * (m : ℂ)) :=
      (minuscule_ad_total_even_spectrum r).symm ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | zero => exact S.zero_mem
    | add X Y _ _ hX hY => simpa only [Prod.mk_add_mk, add_zero] using S.add_mem hX hY
    | mem m X hx =>
      apply Submodule.mem_iSup_of_mem m
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅(H₁, H₂), (X, (0 : g₂))⁆ = (2 * (m : ℂ)) • (X, (0 : g₂))
      apply Prod.ext
      · exact Module.End.mem_eigenspace_iff.mp hx
      · change ⁅H₂, (0 : g₂)⁆ = (2 * (m : ℂ)) • (0 : g₂)
        simp
  have hright (Y : g₂) : ((0 : g₁), Y) ∈ S := by
    have hy : Y ∈ ⨆ m : ℤ, (LieAlgebra.ad ℂ g₂ H₂).eigenspace (2 * (m : ℂ)) :=
      (minuscule_ad_total_even_spectrum s).symm ▸ Submodule.mem_top
    induction hy using Submodule.iSup_induction' with
    | zero => exact S.zero_mem
    | add X Y _ _ hX hY => simpa only [Prod.mk_add_mk, add_zero] using S.add_mem hX hY
    | mem m Y hy =>
      apply Submodule.mem_iSup_of_mem m
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅(H₁, H₂), ((0 : g₁), Y)⁆ = (2 * (m : ℂ)) • ((0 : g₁), Y)
      apply Prod.ext
      · change ⁅H₁, (0 : g₁)⁆ = (2 * (m : ℂ)) • (0 : g₁)
        simp
      · exact Module.End.mem_eigenspace_iff.mp hy
  apply top_unique
  rintro ⟨X, Y⟩ _
  change (X, Y) ∈ S
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using S.add_mem (hleft X) (hright Y)

/-- Integral weights of the total Cartan in an irreducible representation
of the compact symplectic product have a common parity. -/
theorem minuscule_product_integral_weight_parity (r s : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (LieAlgebra.Symplectic.sp (Fin r) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) V]
    [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin r) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) V]
    [LieModule.IsIrreducible ℂ
      (LieAlgebra.Symplectic.sp (Fin r) ℂ × LieAlgebra.Symplectic.sp (Fin s) ℂ) V]
    (a b : ℕ) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (h₁ : ⁅((minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val,
      (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val), v⁆ = (a : ℂ) • v)
    (h₂ : ⁅((minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val,
      (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val), w⁆ = (b : ℂ) • w) :
    b % 2 = a % 2 := by
  obtain ⟨m, hm⟩ := eigenvalue_mem_coset_of_irreducible
    ((minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val,
      (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val)
    2 (a : ℂ) (b : ℂ) (minuscule_product_ad_total_even_spectrum r s) v w hv hw h₁ h₂
  have hint : (b : ℤ) = (a : ℤ) + 2 * m := by exact_mod_cast hm
  omega

end ClassicalFPP.SectionFive
