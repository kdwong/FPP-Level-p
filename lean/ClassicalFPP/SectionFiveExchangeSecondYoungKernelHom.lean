import ClassicalFPP.SectionFiveExchangeSecondYoungKernel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The nonzero cyclic two-row constituent and independent-line Hom vanishing. -/

noncomputable section
open LieAlgebra LieModule MvPolynomial Matrix
open scoped TensorProduct DirectSum Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
private local instance doubleAddGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule
private local instance degreeInnerAddGroup (d : ℕ) :
    AddCommGroup (exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) :=
  TensorProduct.addCommGroup
private local instance degreeDoubleAddGroup (d : ℕ) :
    AddCommGroup ((exchangePolynomialDegree (J := ExchangeIndex) d ⊗[ℂ] Vec) ⊗[ℂ] Vec) :=
  TensorProduct.addCommGroup
private local instance kernelAddGroup (n : ℕ) : AddCommGroup (exchangeSecondYoungKernel n) :=
  AddSubgroupClass.toAddCommGroup (exchangeSecondYoungKernel n)
private local instance kernelAddMonoid (n : ℕ) : AddCommMonoid (exchangeSecondYoungKernel n) :=
  (kernelAddGroup n).toAddCommMonoid
private local instance kernelModule (n : ℕ) : Module ℂ (exchangeSecondYoungKernel n) :=
  SubmoduleClass.module (exchangeSecondYoungKernel n)
private local instance kernelLieRing (n : ℕ) : LieRingModule exchangeLie (exchangeSecondYoungKernel n) :=
  (exchangeSecondYoungKernel n).instLieRingModuleSubtypeMem
private local instance kernelLieModule (n : ℕ) : LieModule ℂ exchangeLie (exchangeSecondYoungKernel n) :=
  LieSubmodule.instLieModule (N := exchangeSecondYoungKernel n)

/-- The constructed two-row highest tensor belongs to the actual invariant
symmetric homogeneous kernel. -/
theorem exchangeSecondYoungVector_mem_kernel (n : ℕ) :
    exchangeSecondYoungVector n ∈ exchangeSecondYoungKernel n := by
  have h₀ : ((X (Sum.inl (1 : Fin 2) : ExchangeIndex) : Pol) ^ (n + 2)).IsHomogeneous (n + 2) := by
    simpa using (isHomogeneous_X ℂ (Sum.inl (1 : Fin 2) : ExchangeIndex)).pow (n + 2)
  have h₁ : ((X (Sum.inl (1 : Fin 2) : ExchangeIndex) : Pol) ^ (n + 1) * X (Sum.inl (0 : Fin 2) : ExchangeIndex)).IsHomogeneous (n + 2) := by
    simpa [Nat.add_assoc] using ((isHomogeneous_X ℂ (Sum.inl (1 : Fin 2) : ExchangeIndex)).pow (n + 1)).mul
      (isHomogeneous_X ℂ (Sum.inl (0 : Fin 2) : ExchangeIndex))
  have h₂ : ((X (Sum.inl (1 : Fin 2) : ExchangeIndex) : Pol) ^ n * X (Sum.inl (0 : Fin 2) : ExchangeIndex) ^ 2).IsHomogeneous (n + 2) := by
    simpa using ((isHomogeneous_X ℂ (Sum.inl (1 : Fin 2) : ExchangeIndex)).pow n).mul
      ((isHomogeneous_X ℂ (Sum.inl (0 : Fin 2) : ExchangeIndex)).pow 2)
  let p₀ : exchangePolynomialDegree (J := ExchangeIndex) (n + 2) := ⟨_, h₀⟩
  let p₁ : exchangePolynomialDegree (J := ExchangeIndex) (n + 2) := ⟨_, h₁⟩
  let p₂ : exchangePolynomialDegree (J := ExchangeIndex) (n + 2) := ⟨_, h₂⟩
  let z : (exchangePolynomialDegree (J := ExchangeIndex) (n + 2) ⊗[ℂ] Vec) ⊗[ℂ] Vec :=
    (p₀ ⊗ₜ[ℂ] exchangeA) ⊗ₜ[ℂ] exchangeA -
      (p₁ ⊗ₜ[ℂ] exchangeB) ⊗ₜ[ℂ] exchangeA -
      (p₁ ⊗ₜ[ℂ] exchangeA) ⊗ₜ[ℂ] exchangeB +
      (p₂ ⊗ₜ[ℂ] exchangeB) ⊗ₜ[ℂ] exchangeB
  have hz : exchangeDoubleDegreeInclusion (n + 2) z = exchangeSecondYoungVector n := by
    simp only [z, map_add, map_sub, exchangeDoubleDegreeInclusion_tmul,
      exchangeSecondYoungVector, p₀, p₁, p₂]
  have hswap : exchangeAuxiliarySwap (exchangeSecondYoungVector n) = exchangeSecondYoungVector n := by
    simp only [exchangeSecondYoungVector, map_sub, map_add, exchangeAuxiliarySwap_tmul]
    abel
  change ((exchangeSecondYoungVector n ∈
      ((exchangeDoubleDegreeInclusion (n + 2)).restrictLie (exchangeSymplecticLie (Fin 2))).range) ∧
    exchangePartialMultiplication (exchangeSecondYoungVector n) = 0) ∧
      exchangeAuxiliarySwap (exchangeSecondYoungVector n) - exchangeSecondYoungVector n = 0
  exact ⟨⟨⟨z, hz⟩, exchangeSecondYoungVector_partialMultiplication n⟩, sub_eq_zero.mpr hswap⟩

/-- The invariant Young kernel is finite dimensional, as a subspace of the
range of the original finite homogeneous tensor inclusion. -/
instance exchangeSecondYoungKernel_finite (n : ℕ) : Module.Finite ℂ (exchangeSecondYoungKernel n) := by
  let F := (exchangeDoubleDegreeInclusion (n + 2)).restrictLie (exchangeSymplecticLie (Fin 2))
  letI : AddCommGroup F.range := AddSubgroupClass.toAddCommGroup F.range
  letI : AddCommMonoid F.range := (inferInstance : AddCommGroup F.range).toAddCommMonoid
  letI : Module ℂ F.range := SubmoduleClass.module F.range
  letI : Module.Finite ℂ F.range := by
    change Module.Finite ℂ (LinearMap.range F.toLinearMap)
    exact Module.Finite.range F.toLinearMap
  let j : exchangeSecondYoungKernel n →ₗ[ℂ] F.range :=
    { toFun := fun w ↦ ⟨w.val, w.property.1.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : F.range ↦ z.val) h
  exact Module.Finite.of_injective j hj

/-- The original exchange Lie span of the prescribed two-row highest tensor. -/
def exchangeSecondYoungCyclic (n : ℕ) : LieSubmodule ℂ exchangeLie Double :=
  LieSubmodule.lieSpan ℂ exchangeLie {exchangeSecondYoungVector n}

private local instance cyclicAddGroup (n : ℕ) : AddCommGroup (exchangeSecondYoungCyclic n) :=
  AddSubgroupClass.toAddCommGroup (exchangeSecondYoungCyclic n)
private local instance cyclicAddMonoid (n : ℕ) : AddCommMonoid (exchangeSecondYoungCyclic n) :=
  (cyclicAddGroup n).toAddCommMonoid
private local instance cyclicModule (n : ℕ) : Module ℂ (exchangeSecondYoungCyclic n) :=
  SubmoduleClass.module (exchangeSecondYoungCyclic n)

theorem exchangeSecondYoungCyclic_le_kernel (n : ℕ) :
    exchangeSecondYoungCyclic n ≤ exchangeSecondYoungKernel n := by
  apply LieSubmodule.lieSpan_le.mpr
  intro w hw
  rcases Set.mem_singleton_iff.mp hw with rfl
  exact exchangeSecondYoungVector_mem_kernel n

theorem exchangeSecondYoungCyclic_ne_bot (n : ℕ) : exchangeSecondYoungCyclic n ≠ ⊥ := by
  intro h
  have ht : exchangeSecondYoungVector n ∈ exchangeSecondYoungCyclic n :=
    LieSubmodule.subset_lieSpan (Set.mem_singleton _)
  have hz : exchangeSecondYoungVector n = 0 := by simpa only [h, LieSubmodule.mem_bot] using ht
  exact exchangeSecondYoungVector_ne_zero n hz

instance exchangeSecondYoungCyclic_finite (n : ℕ) : Module.Finite ℂ (exchangeSecondYoungCyclic n) := by
  letI : Module.Finite ℂ (exchangeSecondYoungKernel n).toSubmodule := exchangeSecondYoungKernel_finite n
  exact Submodule.finiteDimensional_of_le (show (exchangeSecondYoungCyclic n).toSubmodule ≤
    (exchangeSecondYoungKernel n).toSubmodule from exchangeSecondYoungCyclic_le_kernel n)

/-- Restriction of the actual invariant kernel to the established independent
long-root embedding, preserving its original normalization. -/
def exchangeIndependentSecondYoungKernelAction (n : ℕ) :
    G →ₗ⁅ℂ⁆ Module.End ℂ (exchangeSecondYoungKernel n) :=
  (LieModule.toEnd ℂ exchangeLie (exchangeSecondYoungKernel n)).comp minusculeIndependentLinesLieHom

section IndependentFibre
variable (n : ℕ)
local notation "W" => (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ))
local notation "T" => exchangeSecondYoungKernel n
private local instance sourceAddGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
private local instance sourceLieRing : LieRingModule G W :=
  LieRingModule.compLieHom W (quaternionicSymmetricTensorLieAction ![0, n + 2])
private local instance sourceLieModule : LieModule ℂ G W :=
  LieModule.compLieHom W (quaternionicSymmetricTensorLieAction ![0, n + 2])
private local instance targetLieRing : LieRingModule G T :=
  LieRingModule.compLieHom T (exchangeIndependentSecondYoungKernelAction n)
private local instance targetLieModule : LieModule ℂ G T :=
  LieModule.compLieHom T (exchangeIndependentSecondYoungKernelAction n)

/-- No copy of the literal independent coefficient Sym^0(C2) tensor
Sym^(n+2)(C2) occurs in the actual symmetric homogeneous Young kernel. -/
theorem exchangeSecondYoungKernel_fibre_hom_eq_zero (f : W →ₗ⁅ℂ,G⁆ T) : f = 0 := by
  by_contra hf
  letI : LieModule.IsIrreducible ℂ G W := quaternionicSymmetricTensor_lieIrreducible ![0, n + 2]
  have hker : f.ker = ⊥ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop ↦ hf ?_
    apply LieModuleHom.ext
    intro w
    change f w = 0
    exact show w ∈ f.ker from htop ▸ LieSubmodule.mem_top w
  have hinj := (LieModuleHom.ker_eq_bot f).mp hker
  let v := quaternionicResidualCoefficientHighest ![0, n + 2]
  have hp := quaternionicSymmetricTensor_primitive ![0, n + 2]
  have hv : v ≠ 0 := hp.1
  have hsE (i : Fin 2) : ⁅finiteSl2Generator i 0, v⁆ = 0 := hp.2.2 i
  have hsH₀ : ⁅finiteSl2Generator (0 : Fin 2) 2, v⁆ = 0 := by
    change quaternionicSymmetricTensorLieAction ![0, n + 2] (finiteSl2Generator 0 2) v = 0
    simpa only [Matrix.cons_val_zero, Nat.cast_zero, zero_smul] using hp.2.1 0
  have hsH₁ : ⁅finiteSl2Generator (1 : Fin 2) 2, v⁆ = ((n : ℂ) + 2) • v := by
    change quaternionicSymmetricTensorLieAction ![0, n + 2] (finiteSl2Generator 1 2) v = _
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_ofNat] using hp.2.1 1
  have hmap (X : G) : (f ⁅X, v⁆).val = ⁅minusculeIndependentLinesLieHom X, (f v).val⁆ :=
    congrArg Subtype.val (f.map_lie X v)
  have hfzero : (f (0 : W)).val = 0 :=
    congrArg Subtype.val (show f (0 : W) = 0 from f.toLinearMap.map_zero)
  have hE (i : Fin 2) :
      ⁅![exchangeE 1, exchangeE 3] i, (f v).val⁆ = 0 := by
    have he : minusculeIndependentLinesLieHom (finiteSl2Generator i 0) =
        (2 : ℂ) • ![exchangeE 1, exchangeE 3] i := by
      fin_cases i
      · simpa using exchangeIndependentLines_generator 0 0
      · simpa using exchangeIndependentLines_generator 1 0
    have ht : ⁅minusculeIndependentLinesLieHom (finiteSl2Generator i 0), (f v).val⁆ = 0 :=
      (hmap (finiteSl2Generator i 0)).symm.trans
        ((congrArg (fun u : W ↦ (f u).val) (hsE i)).trans hfzero)
    have heq := congrArg (fun X : exchangeLie ↦ ⁅X, (f v).val⁆) he
    have hscalar : ⁅(2 : ℂ) • ![exchangeE 1, exchangeE 3] i, (f v).val⁆ =
        (2 : ℂ) • ⁅![exchangeE 1, exchangeE 3] i, (f v).val⁆ :=
      congrArg (fun D : Module.End ℂ Double ↦ D (f v).val)
        ((LieModule.toEnd ℂ exchangeLie Double).map_smul (2 : ℂ) (![exchangeE 1, exchangeE 3] i))
    have hz := hscalar.symm.trans (heq.symm.trans ht)
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hH₀ : ⁅exchangeH 0 1, (f v).val⁆ = 0 := by
    have hh : minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 2) =
        exchangeH 0 1 := by simpa using exchangeIndependentLines_generator 0 2
    calc
      ⁅exchangeH 0 1, (f v).val⁆ =
          ⁅minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 2), (f v).val⁆ :=
        congrArg (fun X : exchangeLie ↦ ⁅X, (f v).val⁆) hh.symm
      _ = (f ⁅finiteSl2Generator (0 : Fin 2) 2, v⁆).val :=
        (hmap (finiteSl2Generator (0 : Fin 2) 2)).symm
      _ = (f (0 : W)).val := congrArg (fun u : W ↦ (f u).val) hsH₀
      _ = 0 := hfzero
  have hH₁ : ⁅exchangeH 1 0, (f v).val⁆ = ((n : ℂ) + 2) • (f v).val := by
    have hh : minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 2) =
        exchangeH 1 0 := by simpa using exchangeIndependentLines_generator 1 2
    calc
      ⁅exchangeH 1 0, (f v).val⁆ =
          ⁅minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 2), (f v).val⁆ :=
        congrArg (fun X : exchangeLie ↦ ⁅X, (f v).val⁆) hh.symm
      _ = (f ⁅finiteSl2Generator (1 : Fin 2) 2, v⁆).val :=
        (hmap (finiteSl2Generator (1 : Fin 2) 2)).symm
      _ = (f (((n : ℂ) + 2) • v)).val := congrArg (fun u : W ↦ (f u).val) hsH₁
      _ = ((n : ℂ) + 2) • (f v).val :=
        congrArg Subtype.val (show f (((n : ℂ) + 2) • v) = ((n : ℂ) + 2) • f v from
          f.toLinearMap.map_smul ((n : ℂ) + 2) v)
  have hz : f v = 0 := exchangeSecondYoungKernel_highest_eq_zero n (f v) hH₀ hH₁
    (by simpa only [Matrix.cons_val_zero] using hE 0)
    (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hE 1)
  exact hv (hinj (hz.trans f.toLinearMap.map_zero.symm))
end IndependentFibre

end ClassicalFPP.SectionFive
