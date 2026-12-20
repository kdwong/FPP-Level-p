import ClassicalFPP.SectionFiveTotalWeightParity
import ClassicalFPP.SectionFiveExchangeSmallFibreClassification

/-! Parity is a consequence of the actual independent coefficient occurrence. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct DirectSum Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

variable (ν : Weight 2)
local notation "W" => (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ))
private local instance fibreGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing : LieRingModule G W :=
  LieRingModule.compLieHom W (quaternionicSymmetricTensorLieAction ν)
private local instance fibreModule : LieModule ℂ G W :=
  LieModule.compLieHom W (quaternionicSymmetricTensorLieAction ν)

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
private local instance independentRing : LieRingModule G M :=
  LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
private local instance independentModule : LieModule ℂ G M :=
  LieModule.compLieHom M (exchangeIndependentModuleAction M)

/-- The image of the actual independent highest tensor has its prescribed
total Cartan weight, with the original long-root normalization. -/
theorem exchangeIndependent_fibre_highest_total_weight (f : W →ₗ⁅ℂ,G⁆ M) :
    ⁅exchangeH 1 1, f (quaternionicResidualCoefficientHighest ν)⁆ =
      ((ν 0 + ν 1 : ℕ) : ℂ) • f (quaternionicResidualCoefficientHighest ν) := by
  let w := quaternionicResidualCoefficientHighest ν
  have hp := quaternionicSymmetricTensor_primitive ν
  have h₀ : ⁅finiteSl2Generator (0 : Fin 2) 2, w⁆ = (ν 0 : ℂ) • w := hp.2.1 0
  have h₁ : ⁅finiteSl2Generator (1 : Fin 2) 2, w⁆ = (ν 1 : ℂ) • w := hp.2.1 1
  have hs : ⁅finiteSl2Generator (0 : Fin 2) 2 + finiteSl2Generator (1 : Fin 2) 2, w⁆ =
      ((ν 0 + ν 1 : ℕ) : ℂ) • w := by
    rw [add_lie, h₀, h₁, ← add_smul, Nat.cast_add]
  have he : minusculeIndependentLinesLieHom
      (finiteSl2Generator (0 : Fin 2) 2 + finiteSl2Generator (1 : Fin 2) 2) = exchangeH 1 1 := by
    have he₀ : minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 2) =
        exchangeH 0 1 := by simpa using exchangeIndependentLines_generator 0 2
    have he₁ : minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 2) =
        exchangeH 1 0 := by simpa using exchangeIndependentLines_generator 1 2
    rw [map_add, he₀, he₁]
    simpa only [one_smul, add_comm] using (exchangeH_linear 1 1).symm
  calc
    ⁅exchangeH 1 1, f w⁆ = ⁅minusculeIndependentLinesLieHom
        (finiteSl2Generator (0 : Fin 2) 2 + finiteSl2Generator (1 : Fin 2) 2), f w⁆ :=
      congrArg (fun X : exchangeLie ↦ ⁅X, f w⁆) he.symm
    _ = f ⁅finiteSl2Generator (0 : Fin 2) 2 + finiteSl2Generator (1 : Fin 2) 2, w⁆ :=
      (f.map_lie _ w).symm
    _ = f (((ν 0 + ν 1 : ℕ) : ℂ) • w) := congrArg f hs
    _ = ((ν 0 + ν 1 : ℕ) : ℂ) • f w := f.toLinearMap.map_smul _ w

variable [LieModule.IsIrreducible ℂ exchangeLie M]

/-- The local parity condition follows from a nonzero homomorphism of
the literal independent coefficient, rather than from a branching formula. -/
theorem exchangeHighest_independent_fibre_parity
    (μ : Weight 2) (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (f : W →ₗ⁅ℂ,G⁆ M) (hf : f ≠ 0) :
    (ν 0 + ν 1) % 2 = (μ 0 + μ 1) % 2 := by
  let w := quaternionicResidualCoefficientHighest ν
  have hw : f w ≠ 0 := fun hz ↦ (quaternionicSymmetricTensor_primitive ν).1
    (exchangeIndependent_fibre_hom_injective ν f hf (hz.trans f.toLinearMap.map_zero.symm))
  have hvH : ⁅exchangeH 1 1, v⁆ = ((μ 0 + μ 1 : ℕ) : ℂ) • v := by
    simpa only [mul_one, Nat.cast_add] using hH 1 1
  have ht : (minusculeDiagonal (fun _ : Fin 2 ↦ (1 : ℂ))).val = exchangeH 1 1 := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [minusculeDiagonal, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
        exchangeH, exchangeCartan, Matrix.diagonal, Matrix.fromBlocks,
        Sum.inl_ne_inr, Sum.inr_ne_inl]
  have hspan : (⨆ m : ℤ, (LieAlgebra.ad ℂ exchangeLie (exchangeH 1 1)).eigenspace
      (2 * (m : ℂ))) = ⊤ := by
    simpa only [ht] using minuscule_ad_total_even_spectrum 2
  obtain ⟨m, hm⟩ := eigenvalue_mem_coset_of_irreducible (exchangeH 1 1) 2
    ((μ 0 + μ 1 : ℕ) : ℂ) ((ν 0 + ν 1 : ℕ) : ℂ) hspan v (f w) hv hw hvH
    (exchangeIndependent_fibre_highest_total_weight ν f)
  have hint : ((ν 0 + ν 1 : ℕ) : ℤ) = ((μ 0 + μ 1 : ℕ) : ℤ) + 2 * m := by
    exact_mod_cast hm
  omega

variable [Module.Finite ℂ M] [Nontrivial M]

/-- Under the degree bound, actual occurrence of Sym^0 tensor Sym^l
gives the two local rows with no supplied interlacing or parity hypothesis. -/
theorem exchangeHighest_weight_zero_fibre_types_of_occurrence
    (l : ℕ) (μ : Weight 2) (hdom : μ 1 ≤ μ 0) (hdegree : μ 0 + μ 1 ≤ l + 2)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆ M)
    (hf : f ≠ 0) :
    (μ 0 = l ∧ μ 1 = 0) ∨ (μ 0 = l + 1 ∧ μ 1 = 1) := by
  have hp := exchangeHighest_independent_fibre_parity ![0, l] μ v hv hH f hf
  exact exchangeHighest_weight_zero_fibre_types l μ hdom hdegree
    (by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] using hp.symm)
    v hv hH hE₀ hE₁ f hf

end ClassicalFPP.SectionFive
