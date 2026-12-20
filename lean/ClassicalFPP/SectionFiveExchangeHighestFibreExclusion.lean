import ClassicalFPP.SectionFiveExchangeHighestEmbedding
import ClassicalFPP.SectionFiveExchangeSecondYoungKernelHom

/-! The two local exclusions for arbitrary irreducible exchange highest types. -/

noncomputable section
open LieAlgebra LieModule MvPolynomial Matrix
open scoped TensorProduct DirectSum Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "G" => (⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
local notation "Pol" => MvPolynomial ExchangeIndex ℂ
local notation "Vec" => (ExchangeIndex → ℂ)
local notation "Double" => (Pol ⊗[ℂ] Vec) ⊗[ℂ] Vec
local notation "Mat" => Matrix ExchangeIndex ExchangeIndex ℂ
private local instance doubleGroup : AddCommGroup Double := TensorProduct.addCommGroup
private local instance doubleModule : Module ℂ Double := TensorProduct.instModule
private local instance kernelGroup (n : ℕ) : AddCommGroup (exchangeSecondYoungKernel n) :=
  AddSubgroupClass.toAddCommGroup (exchangeSecondYoungKernel n)
private local instance kernelMonoid (n : ℕ) : AddCommMonoid (exchangeSecondYoungKernel n) :=
  (kernelGroup n).toAddCommMonoid
private local instance kernelModule (n : ℕ) : Module ℂ (exchangeSecondYoungKernel n) :=
  SubmoduleClass.module (exchangeSecondYoungKernel n)
private local instance kernelLieRing (n : ℕ) : LieRingModule exchangeLie (exchangeSecondYoungKernel n) :=
  (exchangeSecondYoungKernel n).instLieRingModuleSubtypeMem
private local instance kernelLieModule (n : ℕ) : LieModule ℂ exchangeLie (exchangeSecondYoungKernel n) :=
  LieSubmodule.instLieModule (N := exchangeSecondYoungKernel n)
private local instance kernelIndependentRing (n : ℕ) : LieRingModule G (exchangeSecondYoungKernel n) :=
  LieRingModule.compLieHom _ (exchangeIndependentSecondYoungKernelAction n)
private local instance kernelIndependentModule (n : ℕ) : LieModule ℂ G (exchangeSecondYoungKernel n) :=
  LieModule.compLieHom _ (exchangeIndependentSecondYoungKernelAction n)

private local instance fibreGroup (l : ℕ) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance fibreLieRing (l : ℕ) :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ![0, l])
private local instance fibreLieModule (l : ℕ) :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ![0, l])

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] [Nontrivial M]
  [LieRingModule exchangeLie M] [LieModule ℂ exchangeLie M]
  [LieModule.IsIrreducible ℂ exchangeLie M]
private local instance independentRing : LieRingModule G M :=
  LieRingModule.compLieHom M (exchangeIndependentModuleAction M)
private local instance independentModule : LieModule ℂ G M :=
  LieModule.compLieHom M (exchangeIndependentModuleAction M)

section TwoRow
variable (n : ℕ)
private local instance twoRowGroup :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ
private local instance twoRowRing :
    LieRingModule G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ)) :=
  LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ![0, n + 2])
private local instance twoRowModule :
    LieModule ℂ G (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ)) :=
  LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ![0, n + 2])

/-- The independent coefficient Sym^0(C2) tensor Sym^l(C2) is absent from
EVERY irreducible exchange type of highest weight (l,2), for l=n+2. The
polynomial identification is constructed by highest-weight uniqueness. -/
theorem exchangeHighest_twoRow_fibre_hom_eq_zero
    (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = (((n : ℂ) + 2) * u + 2 * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆ M) : f = 0 := by
  let w : exchangeSecondYoungKernel n :=
    ⟨exchangeSecondYoungVector n, exchangeSecondYoungVector_mem_kernel n⟩
  have hw : w ≠ 0 := fun h ↦ exchangeSecondYoungVector_ne_zero n (congrArg Subtype.val h)
  have hwH (u z : ℂ) : ⁅exchangeH u z, w⁆ = (((n : ℂ) + 2) * u + 2 * z) • w :=
    Subtype.ext (exchangeSecondYoungVector_cartan n u z)
  have hwE (i : Fin 4) : ⁅exchangeE i, w⁆ = 0 :=
    Subtype.ext (exchangeSecondYoungVector_positive n i)
  obtain ⟨j, hj, hjv⟩ := exists_injective_lieHom_of_same_exchange_highest
    ((n : ℂ) + 2) 2 v w hv hw hH hwH hE₀ hE₁ (hwE 0) (hwE 1)
  let J : M →ₗ⁅ℂ,G⁆ exchangeSecondYoungKernel n := exchangeIndependentHom j
  have hz := exchangeSecondYoungKernel_fibre_hom_eq_zero n (J.comp f)
  apply LieModuleHom.ext
  intro u
  change f u = 0
  apply hj
  have he := congrArg (fun F : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, n + 2] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆
      exchangeSecondYoungKernel n ↦ F u) hz
  have he' : j (f u) = 0 := he
  exact he'.trans j.toLinearMap.map_zero.symm

end TwoRow

private local instance polynomialGroup (d : ℕ) : AddCommGroup (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  AddSubgroupClass.toAddCommGroup (exchangePolynomialDegree d)
private local instance polynomialMonoid (d : ℕ) : AddCommMonoid (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  (polynomialGroup d).toAddCommMonoid
private local instance polynomialModule (d : ℕ) : Module ℂ (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  SubmoduleClass.module (exchangePolynomialDegree d)
private local instance polynomialMatrixRing (d : ℕ) : LieRingModule Mat (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  (exchangePolynomialDegree d).instLieRingModuleSubtypeMem
private local instance polynomialMatrixModule (d : ℕ) : LieModule ℂ Mat (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  LieSubmodule.instLieModule (N := exchangePolynomialDegree d)
private def polynomialSymplecticAction (d : ℕ) :
    exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  (LieModule.toEnd ℂ Mat (exchangePolynomialDegree d)).comp exchangeLie.incl
private local instance polynomialSymplecticRing (d : ℕ) :
    LieRingModule exchangeLie (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  LieRingModule.compLieHom _ (polynomialSymplecticAction d)
private local instance polynomialSymplecticModule (d : ℕ) :
    LieModule ℂ exchangeLie (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  LieModule.compLieHom _ (polynomialSymplecticAction d)
private local instance polynomialIndependentRing (d : ℕ) :
    LieRingModule G (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  LieRingModule.compLieHom _ (exchangeIndependentPolynomialDegreeAction d)
private local instance polynomialIndependentModule (d : ℕ) :
    LieModule ℂ G (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  LieModule.compLieHom _ (exchangeIndependentPolynomialDegreeAction d)

/-- For ANY irreducible exchange type of highest weight (d,0), the literal
independent coefficient Sym^0(C2) tensor Sym^l(C2) is absent unless d=l.
No irreducibility theorem for the whole polynomial module is assumed. -/
theorem exchangeHighest_symmetric_fibre_hom_eq_zero
    (d l : ℕ) (hdl : d ≠ l) (v : M) (hv : v ≠ 0)
    (hH : ∀ u z : ℂ, ⁅exchangeH u z, v⁆ = ((d : ℂ) * u + (0 : ℂ) * z) • v)
    (hE₀ : ⁅exchangeE 0, v⁆ = 0) (hE₁ : ⁅exchangeE 1, v⁆ = 0)
    (f : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆ M) : f = 0 := by
  have hp : ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d).IsHomogeneous d := by
    simpa using (isHomogeneous_X ℂ (Sum.inl (1 : Fin 2) : ExchangeIndex)).pow d
  let w : exchangePolynomialDegree (J := ExchangeIndex) d := ⟨_, hp⟩
  have hw : w ≠ 0 := by
    intro h
    have hz : (X (Sum.inl (1 : Fin 2)) : Pol) ^ d = 0 := congrArg Subtype.val h
    have hX : (X (Sum.inl (1 : Fin 2)) : Pol) ≠ 0 := X_ne_zero _
    have hpow : (X (Sum.inl (1 : Fin 2)) : Pol) ^ d ≠ 0 := pow_ne_zero d hX
    exact hpow hz
  have hwH (u z : ℂ) : ⁅exchangeH u z, w⁆ = ((d : ℂ) * u + (0 : ℂ) * z) • w := by
    apply Subtype.ext
    change SplitSymplecticEnd.definingDerivation (exchangeCartan u z)
      ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d) =
        ((d : ℂ) * u + (0 : ℂ) * z) • ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d)
    have hb : exchangeCartan u z *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1 =
        u • Pi.single (Sum.inl (1 : Fin 2)) 1 := (exchangeCartan_vectors u z).2
    simpa only [mul_zero, zero_mul, add_zero] using exchange_power_eigen (exchangeCartan u z)
      (Sum.inl (1 : Fin 2)) u hb d
  have hwE (i : Fin 4) : ⁅exchangeE i, w⁆ = 0 := by
    apply Subtype.ext
    change SplitSymplecticEnd.definingDerivation (exchangePositiveRoot i)
      ((X (Sum.inl (1 : Fin 2)) : Pol) ^ d) = 0
    have hb : exchangePositiveRoot i *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1 =
        (0 : ℂ) • Pi.single (Sum.inl (1 : Fin 2)) 1 := by
      simpa only [exchangeB, zero_smul] using (exchangePositiveRoot_vectors i).2
    simpa only [mul_zero, zero_smul] using exchange_power_eigen (exchangePositiveRoot i)
      (Sum.inl (1 : Fin 2)) 0 hb d
  obtain ⟨j, hj, hjv⟩ := exists_injective_lieHom_of_same_exchange_highest
    (d : ℂ) 0 v w hv hw hH hwH hE₀ hE₁ (hwE 0) (hwE 1)
  let J : M →ₗ⁅ℂ,G⁆ exchangePolynomialDegree (J := ExchangeIndex) d := exchangeIndependentHom j
  have hz := exchangeSymmetric_fibre_hom_eq_zero d l hdl (J.comp f)
  apply LieModuleHom.ext
  intro u
  change f u = 0
  apply hj
  have he := congrArg (fun F : (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ)) →ₗ⁅ℂ,G⁆
      exchangePolynomialDegree (J := ExchangeIndex) d ↦ F u) hz
  have he' : j (f u) = 0 := he
  exact he'.trans j.toLinearMap.map_zero.symm

end ClassicalFPP.SectionFive
