import ClassicalFPP.SectionFiveExchangePrefixBound
import ClassicalFPP.SectionFiveExchangeHighestFibreExclusion

/-! Independent coefficient occurrence and the local exchange types. -/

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

/-- Every nonzero independent coefficient homomorphism is injective. -/
theorem exchangeIndependent_fibre_hom_injective
    (f : W →ₗ⁅ℂ,G⁆ M) (hf : f ≠ 0) : Function.Injective f := by
  letI : LieModule.IsIrreducible ℂ G W := quaternionicSymmetricTensor_lieIrreducible ν
  apply (LieModuleHom.ker_eq_bot f).mp
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop ↦ hf ?_
  apply LieModuleHom.ext
  intro u
  change f u = 0
  exact show u ∈ f.ker from htop ▸ LieSubmodule.mem_top u

variable [Module.Finite ℂ M] [Nontrivial M] [LieModule.IsIrreducible ℂ exchangeLie M]

/-- A nonzero homomorphism from the actual independent symmetric coefficient
implies both compact prefix bounds; no branching inequalities are assumed. -/
theorem exchangeHighest_independent_fibre_bounds
    (μ : Weight 2) (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((μ 0 : ℂ) * u + (μ 1 : ℂ) * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : W →ₗ⁅ℂ,G⁆ M) (hf : f ≠ 0) :
    ν 1 ≤ μ 0 ∧ ν 0 + ν 1 ≤ μ 0 + μ 1 := by
  let w := quaternionicResidualCoefficientHighest ν
  have hp := quaternionicSymmetricTensor_primitive ν
  have hw : f w ≠ 0 := fun hz ↦ hp.1
    (exchangeIndependent_fibre_hom_injective ν f hf (hz.trans f.toLinearMap.map_zero.symm))
  have hCartan (i : Fin 2) :
      ⁅![exchangeH 0 1, exchangeH 1 0] i, f w⁆ = (ν i : ℂ) • f w := by
    have he : minusculeIndependentLinesLieHom (finiteSl2Generator i 2) =
        ![exchangeH 0 1, exchangeH 1 0] i := by
      fin_cases i
      · simpa using exchangeIndependentLines_generator 0 2
      · simpa using exchangeIndependentLines_generator 1 2
    have hs : ⁅finiteSl2Generator i 2, w⁆ = (ν i : ℂ) • w := hp.2.1 i
    calc
      ⁅![exchangeH 0 1, exchangeH 1 0] i, f w⁆ =
          ⁅minusculeIndependentLinesLieHom (finiteSl2Generator i 2), f w⁆ :=
        congrArg (fun X : exchangeLie ↦ ⁅X, f w⁆) he.symm
      _ = f ⁅finiteSl2Generator i 2, w⁆ := (f.map_lie _ w).symm
      _ = f ((ν i : ℂ) • w) := congrArg f hs
      _ = (ν i : ℂ) • f w := f.toLinearMap.map_smul _ w
  exact exchangeHighest_independent_weight_bounds μ v (f w) hv hw hH hE₀ hE₁
    (ν 0) (ν 1)
    (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hCartan 1)
    (by simpa only [Matrix.cons_val_zero] using hCartan 0)

end ClassicalFPP.SectionFive
