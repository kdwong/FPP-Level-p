import ClassicalFPP.SectionFiveExchangeSymmetricFibre
import ClassicalFPP.SectionFiveExchangeDegree
import ClassicalFPP.SectionFiveMinusculeIndependentLines
import ClassicalFPP.SectionFiveQuaternionicSymmetricTensorIrreducible

/-! Vanishing of the actual independent-line symmetric fibre in the wrong symmetric degree. -/

noncomputable section
open LieAlgebra LieModule MvPolynomial Matrix
open scoped TensorProduct DirectSum BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing
local notation "a" => LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "G" => (⨁ _ : Fin 2, a)

/-- The existing independent long-root embedding has the prescribed exchange
root operators, with its original raising and lowering normalizations. -/
theorem exchangeIndependentLines_generator (i : Fin 2) (k : Fin 3) :
    minusculeIndependentLinesLieHom (finiteSl2Generator i k) =
      ![![(2 : ℂ) • exchangeE 1, (1 / 2 : ℂ) • exchangeF 1, exchangeH 0 1],
        ![(2 : ℂ) • exchangeE 3, (1 / 2 : ℂ) • exchangeF 3, exchangeH 1 0]] i k := by
  rw [finiteSl2Generator, minusculeIndependentLinesLieHom_of, minusculeLineLieHom_basis]
  fin_cases i <;> fin_cases k <;> apply Subtype.ext <;>
    ext (j | j) (k | k) <;> fin_cases j <;> fin_cases k <;>
    norm_num [minusculeLongRoot, minusculeNegativeLongRoot, minusculeDiagonal,
      SectionFour.symplecticUpper, SectionFour.symmetricRoot,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      exchangeE, exchangeF, exchangeH, exchangeCartan, exchangePositiveRoot,
      Matrix.fromBlocks, Matrix.single_apply, Matrix.diagonal, Pi.single_apply,
      Sum.inl_ne_inr, Sum.inr_ne_inl]

private theorem first_lowering_zero_of_primitive_zero
    {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [LieRingModule G U] [LieModule ℂ G U]
    (v : U) (hv : v ≠ 0) (hH : ⁅finiteSl2Generator (0 : Fin 2) 2, v⁆ = 0)
    (hE : ⁅finiteSl2Generator (0 : Fin 2) 0, v⁆ = 0) :
    ⁅finiteSl2Generator (0 : Fin 2) 1, v⁆ = 0 := by
  let j := DirectSum.lieAlgebraOf ℂ (Fin 2) (fun _ ↦ a) 0
  let t := TauCeti.isSl2Triple_single (R := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hj : j (LieAlgebra.SpecialLinear.singleSubSingle 0 1 (1 : ℂ)) ≠ 0 := by
    intro hz
    have h := congrArg (fun X : G ↦ X (0 : Fin 2)) hz
    have hzero : LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) = 0 := by
      simpa [j, DirectSum.lieAlgebraOf] using h
    exact t.h_ne_zero hzero
  let tG := t.map j hj
  have P : tG.HasPrimitiveVectorWith v (0 : ℂ) :=
    { ne_zero := hv
      lie_h := by
        simpa [tG, j, DirectSum.lieAlgebraOf, finiteSl2Generator,
          TauCeti.slFinTwoBasis_two] using hH
      lie_e := by
        simpa [tG, j, DirectSum.lieAlgebraOf, finiteSl2Generator,
          TauCeti.slFinTwoBasis_zero] using hE }
  have hz := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp only [Nat.cast_zero])
  simpa [finiteSl2Generator, TauCeti.slFinTwoBasis_one, j, DirectSum.lieAlgebraOf,
    LieModule.toEnd_apply_apply] using hz

/-- Restriction of the actual homogeneous polynomial action through the
already established independent long-root embedding. -/
def exchangeIndependentPolynomialDegreeAction (d : ℕ) :
    G →ₗ⁅ℂ⁆ Module.End ℂ (exchangePolynomialDegree (J := ExchangeIndex) d) :=
  (LieModule.toEnd ℂ (Matrix ExchangeIndex ExchangeIndex ℂ)
    (exchangePolynomialDegree (J := ExchangeIndex) d)).comp
      ((LieAlgebra.Symplectic.sp (Fin 2) ℂ).incl.comp minusculeIndependentLinesLieHom)

variable (d l : ℕ)
local notation "W" => (⨂[ℂ] i : Fin 2, Sym[ℂ]^(![0, l] i) (ℂ × ℂ))
local notation "T" => exchangePolynomialDegree (J := ExchangeIndex) d
private local instance sourceAddCommGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
private local instance sourceLieRingModule : LieRingModule G W :=
  LieRingModule.compLieHom W (quaternionicSymmetricTensorLieAction ![0, l])
private local instance sourceLieModule : LieModule ℂ G W :=
  LieModule.compLieHom W (quaternionicSymmetricTensorLieAction ![0, l])
private local instance targetLieRingModule : LieRingModule G T :=
  LieRingModule.compLieHom T (exchangeIndependentPolynomialDegreeAction d)
private local instance targetLieModule : LieModule ℂ G T :=
  LieModule.compLieHom T (exchangeIndependentPolynomialDegreeAction d)

/-- The literal Sym^0(C2) tensor Sym^l(C2) inducing coefficient has no
independent-line Lie embedding into the actual degree-d symplectic polynomial
module unless d=l. No branching formula is assumed. -/
theorem exchangeSymmetric_fibre_hom_eq_zero (hdl : d ≠ l) (f : W →ₗ⁅ℂ,G⁆ T) : f = 0 := by
  by_contra hf
  letI : LieModule.IsIrreducible ℂ G W := quaternionicSymmetricTensor_lieIrreducible ![0, l]
  have hker : f.ker = ⊥ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop ↦ hf ?_
    apply LieModuleHom.ext
    intro w
    change f w = 0
    have hw : w ∈ f.ker := htop ▸ LieSubmodule.mem_top w
    exact hw
  have hinj := (LieModuleHom.ker_eq_bot f).mp hker
  let v := quaternionicResidualCoefficientHighest ![0, l]
  have hp := quaternionicSymmetricTensor_primitive ![0, l]
  have hv : v ≠ 0 := hp.1
  have hsE (i : Fin 2) : ⁅finiteSl2Generator i 0, v⁆ = 0 := hp.2.2 i
  have hsH₀ : ⁅finiteSl2Generator (0 : Fin 2) 2, v⁆ = 0 := by
    change quaternionicSymmetricTensorLieAction ![0, l] (finiteSl2Generator 0 2) v = 0
    simpa only [Matrix.cons_val_zero, Nat.cast_zero, zero_smul] using hp.2.1 0
  have hsH₁ : ⁅finiteSl2Generator (1 : Fin 2) 2, v⁆ = (l : ℂ) • v := by
    change quaternionicSymmetricTensorLieAction ![0, l] (finiteSl2Generator 1 2) v = (l : ℂ) • v
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hp.2.1 1
  have hsF := first_lowering_zero_of_primitive_zero v hv hsH₀ (hsE 0)
  have hfv : (f v).val ≠ 0 := by
    intro hz
    apply hv
    apply hinj
    exact (Subtype.ext hz).trans f.toLinearMap.map_zero.symm
  have he₀ : minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 0) =
      (2 : ℂ) • exchangeE 1 := by simpa using exchangeIndependentLines_generator 0 0
  have hf₀ : minusculeIndependentLinesLieHom (finiteSl2Generator (0 : Fin 2) 1) =
      (1 / 2 : ℂ) • exchangeF 1 := by simpa using exchangeIndependentLines_generator 0 1
  have he₁ : minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 0) =
      (2 : ℂ) • exchangeE 3 := by simpa using exchangeIndependentLines_generator 1 0
  have hh₁ : minusculeIndependentLinesLieHom (finiteSl2Generator (1 : Fin 2) 2) =
      exchangeH 1 0 := by simpa using exchangeIndependentLines_generator 1 2
  have hmap (X : G) : (f ⁅X, v⁆).val = ⁅minusculeIndependentLinesLieHom X, (f v).val⁆ :=
    congrArg Subtype.val (f.map_lie X v)
  have hE₀ : ⁅exchangeE 1, (f v).val⁆ = 0 := by
    have h := (hmap (finiteSl2Generator (0 : Fin 2) 0)).symm
    rw [he₀, smul_lie, hsE 0] at h
    have hz : (2 : ℂ) • ⁅exchangeE 1, (f v).val⁆ = 0 := by simpa only [map_zero, LieSubmodule.coe_zero] using h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hF₀ : ⁅exchangeF 1, (f v).val⁆ = 0 := by
    have h := (hmap (finiteSl2Generator (0 : Fin 2) 1)).symm
    rw [hf₀, smul_lie, hsF] at h
    have hz : (1 / 2 : ℂ) • ⁅exchangeF 1, (f v).val⁆ = 0 := by simpa only [map_zero, LieSubmodule.coe_zero] using h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hE₁ : ⁅exchangeE 3, (f v).val⁆ = 0 := by
    have h := (hmap (finiteSl2Generator (1 : Fin 2) 0)).symm
    rw [he₁, smul_lie, hsE 1] at h
    have hz : (2 : ℂ) • ⁅exchangeE 3, (f v).val⁆ = 0 := by simpa only [map_zero, LieSubmodule.coe_zero] using h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hweight : ⁅exchangeH 1 0, (f v).val⁆ = (l : ℂ) • (f v).val := by
    have h := (hmap (finiteSl2Generator (1 : Fin 2) 2)).symm
    rw [hh₁, hsH₁, map_smul] at h
    exact h
  exact hdl (exchangeSymmetric_fibre_highest_degree (f v).val (f v).property hfv hE₀ hF₀ hE₁ hweight)

end ClassicalFPP.SectionFive
