import ClassicalFPP.LieSurjectiveSection
import ClassicalFPP.SectionFiveExchangeFibreParity

/-! The local exchange lists in the actual direction of Frobenius reciprocity. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct DirectSum Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
universe u
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

variable (ν : Weight 2)
local notation "W" => (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ))
private local instance fibreGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreRing : LieRingModule G W :=
  LieRingModule.compLieHom W (quaternionicSymmetricTensorLieAction ν)
private local instance fibreModule : LieModule ℂ G W :=
  LieModule.compLieHom W (quaternionicSymmetricTensorLieAction ν)

variable {M : Type u} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
private local instance independentRing : LieRingModule G M :=
  LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
private local instance independentModule : LieModule ℂ G M :=
  LieModule.compLieHom M (exchangeIndependentModuleAction M)

/-- Every nonzero Frobenius homomorphism onto the actual independent
symmetric coefficient has a nonzero equivariant section. Complete
reducibility is quoted for the established two independent sl2 factors. -/
theorem exchangeIndependent_frobenius_section (f : M →ₗ⁅ℂ,G⁆ W) (hf : f ≠ 0) :
    ∃ j : W →ₗ⁅ℂ,G⁆ M, (∀ w, f (j w) = w) ∧ j ≠ 0 := by
  letI : LieModule.IsIrreducible ℂ G W := quaternionicSymmetricTensor_lieIrreducible ν
  have hc : TauCeti.HasInvariantOutsideIrreducible.{u} ℂ G :=
    hasInvariantOutsideIrreducible_finiteDirectSum
      (fun _ : Fin 2 ↦ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (fun _ ↦ TauCeti.hasInvariantOutsideIrreducible_of_toLieSubalgebra_eq_top
        (t := TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1))
        (TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := ℂ)
          (zero_ne_one : (0 : Fin 2) ≠ 1)))
  obtain ⟨j, hj⟩ := exists_lieModuleHom_rightInverse_of_surjective hc f
    (nonzero_lieModuleHom_to_irreducible_surjective f hf)
  refine ⟨j, hj, fun hzero ↦ ?_⟩
  let w := quaternionicResidualCoefficientHighest ν
  have hjw : j w = 0 := by rw [hzero]; rfl
  exact (quaternionicSymmetricTensor_primitive ν).1
    ((hj w).symm.trans ((congrArg f hjw).trans f.toLinearMap.map_zero))

variable [Nontrivial M] [LieModule.IsIrreducible ℂ exchangeLie M]

/-- The zero-fibre local type list for a nonzero homomorphism from the
actual compact type to its inducing coefficient. Parity and lower bounds
are consequences of this Frobenius homomorphism. -/
theorem exchangeHighest_weight_zero_frobenius_types
    (l : ℕ) (μ : Weight 2) (hdom : μ 1 ≤ μ 0) (hdegree : μ 0 + μ 1 ≤ l + 2)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = ((μ 0 : ℂ) * a + (μ 1 : ℂ) * b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : M →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)))
    (hf : f ≠ 0) :
    (μ 0 = l ∧ μ 1 = 0) ∨ (μ 0 = l + 1 ∧ μ 1 = 1) := by
  obtain ⟨j, hj, hjne⟩ := exchangeIndependent_frobenius_section ![0, l] f hf
  exact exchangeHighest_weight_zero_fibre_types_of_occurrence l μ hdom hdegree
    v hv hH hE₀ hE₁ j hjne

/-- The weight-one local type list in the same Frobenius direction,
including l=0, by the common equivariant-section construction. -/
theorem exchangeHighest_weight_one_frobenius_types
    (l : ℕ) (μ : Weight 2) (hdegree : μ 0 + μ 1 ≤ l + 1)
    (v : M) (hv : v ≠ 0)
    (hH : ∀ a b : ℂ, ⁅exchangeH a b, v⁆ = ((μ 0 : ℂ) * a + (μ 1 : ℂ) * b) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : M →ₗ⁅ℂ,G⁆ (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![1, l] i) (ℂ × ℂ)))
    (hf : f ≠ 0) :
    (μ 0 = l ∧ μ 1 = 1) ∨ (μ 0 = l + 1 ∧ μ 1 = 0) := by
  obtain ⟨j, hj, hjne⟩ := exchangeIndependent_frobenius_section ![1, l] f hf
  exact exchangeHighest_weight_one_fibre_types l μ hdegree v hv hH hE₀ hE₁ j hjne

end ClassicalFPP.SectionFive
