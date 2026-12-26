import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.TensorEigenvalueBound

/-! The local total-degree bound from the actual complementary Cartan weights. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

def exchangePlaneLocalTotal {s : ℕ} (e : Fin 2 ↪ Fin s) : LieAlgebra.Symplectic.sp (Fin s) ℂ :=
  exchangePlaneLeviLieHom e (exchangeH 1 1, 0)

def exchangePlaneComplementTotal {s : ℕ} (e : Fin 2 ↪ Fin s) : LieAlgebra.Symplectic.sp (Fin s) ℂ :=
  exchangePlaneLeviLieHom e
    (0, (minusculeDiagonal (fun _ : ExchangePlaneComplement e ↦ (1 : ℂ))).val)

/-- The prescribed local and complementary Cartan elements sum to the
original total Cartan element, for every pair of line indices. -/
theorem exchangePlaneLocalTotal_add_complement {s : ℕ} (e : Fin 2 ↪ Fin s) :
    exchangePlaneLocalTotal e + exchangePlaneComplementTotal e =
      (minusculeDiagonal (fun _ : Fin s ↦ (1 : ℂ))).val := by
  have ht : (minusculeDiagonal (fun _ : Fin 2 ↦ (1 : ℂ))).val = exchangeH 1 1 := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
        exchangeH, exchangeCartan, Matrix.diagonal, Matrix.fromBlocks,
        Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [exchangePlaneLocalTotal, exchangePlaneComplementTotal, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [← ht, exchangePlaneLeviLieHom_diagonal]
  have hconst : (fun j : Fin s ↦ Sum.elim (fun _ : Fin 2 ↦ (1 : ℂ))
      (fun _ : ExchangePlaneComplement e ↦ (1 : ℂ)) ((exchangePlaneIndexEquiv e).symm j)) =
      (fun _ : Fin s ↦ (1 : ℂ)) := by
    funext j
    cases (exchangePlaneIndexEquiv e).symm j <;> rfl
  rw [hconst]

variable {p q : ℕ}
local notation "g₁" => LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
local notation "g₂" => LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]
  [LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]

/-- The sum of the two original compact actions on the actual tensor product.
Only the existing linear tensor maps and product universal property are used. -/
def exchangeTensorCompactAction : (g₁ × g₂) →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  ((LinearMap.rTensorHom W).comp (LieModule.toEnd ℂ g₁ V).toLinearMap).coprod
    ((LinearMap.lTensorHom V).comp (LieModule.toEnd ℂ g₂ W).toLinearMap)

private theorem fullPrefix_eq_total (r : ℕ) :
    (minusculePrefixElement r r).val = (minusculeDiagonal (fun _ : Fin r ↦ (1 : ℂ))).val := by
  simp only [minusculePrefixElement, Fin.isLt, if_true]

variable [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) V]
  [LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ) W]

/-- The local total degree plus the actual complementary weight is at most
the sum of the two global highest rows. The inequality follows from the
existing compact prefix and tensor spectral bounds; it is not a premise. -/
theorem exchangePlane_tensor_joint_weight_bound
    (ξ : Weight (p + 1)) (η : Weight (q + 1)) (v : V) (z : W)
    (hv : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p) (minusculeRowWeight (fun i ↦ (ξ i : ℂ))) v)
    (hz : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
      (minusculePositiveAlgebra q) (minusculeRowWeight (fun i ↦ (η i : ℂ))) z)
    (e : Fin 2 ↪ Fin (p + 1)) (f : Fin 2 ↪ Fin (q + 1))
    (d b : ℕ) (w : V ⊗[ℂ] W) (hw : w ≠ 0)
    (hlocal : exchangeTensorCompactAction (V := V) (W := W)
      (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) w = (d : ℂ) • w)
    (hrest : exchangeTensorCompactAction (V := V) (W := W)
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w = (b : ℂ) • w) :
    d + b ≤ (∑ i, ξ i) + (∑ j, η j) := by
  let H₁ := (minusculeDiagonal (fun _ : Fin (p + 1) ↦ (1 : ℂ))).val
  let H₂ := (minusculeDiagonal (fun _ : Fin (q + 1) ↦ (1 : ℂ))).val
  let F := exchangeTensorCompactAction (p := p) (q := q) (V := V) (W := W)
  have hsum : (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) +
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) = (H₁, H₂) :=
    Prod.ext (exchangePlaneLocalTotal_add_complement e) (exchangePlaneLocalTotal_add_complement f)
  have hmap : F ((exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) +
      (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f)) w =
      F (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) w +
        F (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w :=
    congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) ↦ T w) (F.map_add _ _)
  have hweight : F (H₁, H₂) w = ((d + b : ℕ) : ℂ) • w := by
    calc
      F (H₁, H₂) w = F (exchangePlaneLocalTotal e, exchangePlaneLocalTotal f) w +
          F (exchangePlaneComplementTotal e, exchangePlaneComplementTotal f) w :=
        (congrArg (fun X : g₁ × g₂ ↦ F X w) hsum.symm).trans hmap
      _ = (d : ℂ) • w + (b : ℂ) • w := congrArg₂ (fun x y ↦ x + y) hlocal hrest
      _ = ((d + b : ℕ) : ℂ) • w := by rw [← add_smul, Nat.cast_add]
  obtain ⟨hA, hAbound⟩ := minuscule_prefix_spectral_bounds ξ v hv (p + 1)
  obtain ⟨hB, hBbound⟩ := minuscule_prefix_spectral_bounds η z hz (q + 1)
  rw [fullPrefix_eq_total] at hA hAbound hB hBbound
  simp only [Fin.isLt, if_true] at hAbound hBbound
  have hb := tensor_sum_eigenvalue_realPart_le
    (LieModule.toEnd ℂ g₁ V H₁) (LieModule.toEnd ℂ g₂ W H₂)
    (∑ i, (ξ i : ℝ)) (∑ j, (η j : ℝ)) hA hB hAbound hBbound
    ((d + b : ℕ) : ℂ) w hw hweight
  have hr : ((d + b : ℕ) : ℝ) ≤ (((∑ i, ξ i) + (∑ j, η j) : ℕ) : ℝ) := by
    simpa only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_sum] using hb
  exact_mod_cast hr

end ClassicalFPP.SectionFive
