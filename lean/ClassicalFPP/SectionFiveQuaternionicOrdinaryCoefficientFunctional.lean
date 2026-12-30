import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import ClassicalFPP.SymmetricPowerEigenfunctional

/-! Cartan coefficient functionals for the prescribed quaternionic induction. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

private theorem eigenfunctional_characterTwist
    {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] (χ : PairCharacter P) (Z : Representations P)
    (f : Module.Dual ℂ Z.V) (X : g) (a : ℂ)
    (hf : ∀ v, f (Z.action X v) = a * f v) (v : Z.V) :
    f ((pairCharacterTwist χ Z).action X v) = (a + χ.differential X) * f v := by
  rw [pairCharacterTwist_action, map_add, map_smul, smul_eq_mul, hf, add_mul]

private theorem tensorFunctional_differential
    {ι L : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid L] [Module ℂ L]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (f : ∀ i, V i →ₗ[ℂ] ℂ) (D : ∀ i, L →ₗ[ℂ] Module.End ℂ (V i))
    (X : L) (a : ι → ℂ) (h : ∀ i v, f i (D i X v) = a i * f i v)
    (z : ⨂[ℂ] i, V i) :
    let F := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap f)
    F (piTensorProductDifferential D X z) = (∑ i, a i) * F z := by
  intro F
  have he : F.comp (piTensorProductDifferential D X) = (∑ i, a i) • F := by
    apply LinearMap.ext_on_range (PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := V))
    intro v
    simp only [LinearMap.comp_apply, piTensorProductDifferential_tprod, map_sum,
      LinearMap.smul_apply, smul_eq_mul]
    have hu (i : ι) :
        F (PiTensorProduct.tprod ℂ (Function.update v i (D i X (v i)))) =
          a i * F (PiTensorProduct.tprod ℂ v) := by
      simp only [F, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      have hf : (fun j ↦ f j (Function.update v i (D i X (v i)) j)) =
          Function.update (fun j ↦ f j (v j)) i (a i * f i (v i)) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self, h]
        · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rw [hf]
      simpa only [MultilinearMap.mkPiAlgebra_apply, smul_eq_mul, Function.update_eq_self] using
        (MultilinearMap.mkPiAlgebra ℂ ι ℂ).map_update_smul
          (fun j ↦ f j (v j)) i (a i) (f i (v i))
    simp only [hu, Finset.sum_mul]
  exact LinearMap.congr_fun he z

namespace SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- The coefficient of the first defining coordinate in a symmetric power. -/
def quaternionicLineFirstCoefficient (k : ℕ) : Module.Dual ℂ (Sym[ℂ]^k (ℂ × ℂ)) :=
  symmetricPowerDiagonalFunctional (LinearMap.fst ℂ ℂ ℂ) k

@[simp] theorem quaternionicLineFirstCoefficient_highest (k : ℕ) :
    quaternionicLineFirstCoefficient k (quaternionicLineComplexHighest k) = 1 := by
  simp [quaternionicLineFirstCoefficient, quaternionicLineComplexHighest]

/-- The first symmetric coefficient is an eigenfunctional for every
lower triangular defining matrix, with eigenvalue k times its first entry. -/
theorem quaternionicLineFirstCoefficient_derivation
    (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (htri : A 0 1 = 0)
    (z : Sym[ℂ]^k (ℂ × ℂ)) :
    quaternionicLineFirstCoefficient k
      (symmetricPowerDerivation ((LinearEquiv.finTwoArrow ℂ ℂ).conj
        (Matrix.toLinAlgEquiv' A)) k z) =
      ((k : ℂ) * A 0 0) * quaternionicLineFirstCoefficient k z := by
  apply symmetricPowerDiagonalFunctional_derivation
  intro v
  change ((LinearEquiv.finTwoArrow ℂ ℂ)
    (A.mulVec ((LinearEquiv.finTwoArrow ℂ ℂ).symm v))).1 = A 0 0 * v.1
  simp [Matrix.mulVec, Fin.sum_univ_two, htri]

variable {s : ℕ}
local notation "W" lam => ⨂[ℂ] i : Fin s, Sym[ℂ]^(lam i) (ℂ × ℂ)

/-- The tensor product of the first symmetric coefficient functionals. -/
def quaternionicResidualFirstCoefficient (lam : Weight s) : Module.Dual ℂ (W lam) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin s) ℂ).compLinearMap
    (fun i ↦ quaternionicLineFirstCoefficient (lam i)))

@[simp] theorem quaternionicResidualFirstCoefficient_highest (lam : Weight s) :
    quaternionicResidualFirstCoefficient lam (quaternionicResidualCoefficientHighest lam) = 1 := by
  simp [quaternionicResidualFirstCoefficient, quaternionicResidualCoefficientHighest,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "C" lam => quaternionicResidualOrdinaryFullCoefficientCoordinates s m lam
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d

/-- The specified Cartan coefficient on the actual finite inducing module. -/
def quaternionicResidualOrdinaryFirstCoefficient (lam : Weight s) :
    Module.Dual ℂ (Z lam).V :=
  (quaternionicResidualFirstCoefficient lam).comp (C lam).toLinearMap

/-- The actual Cartan coefficient is nonzero, including in rank zero. -/
theorem quaternionicResidualOrdinaryFirstCoefficient_ne_zero (lam : Weight s) :
    quaternionicResidualOrdinaryFirstCoefficient s m lam ≠ 0 := by
  intro h
  have he := LinearMap.congr_fun h ((C lam).symm (quaternionicResidualCoefficientHighest lam))
  change quaternionicResidualFirstCoefficient lam
    ((C lam) ((C lam).symm (quaternionicResidualCoefficientHighest lam))) = 0 at he
  rw [(C lam).apply_symm_apply, quaternionicResidualFirstCoefficient_highest] at he
  exact one_ne_zero he

attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient
  quaternionicResidualOrdinaryFullCoefficientCoordinates

/-- On the inverse image of the lower triangular Levi Borel, the entire
actual normalized coefficient has the specified eigenfunctional with weights
$(x_i+\lambda_i/2,x_i-\lambda_i/2)$ on each defining block. -/
theorem quaternionicResidualOrdinaryFirstCoefficient_action
    (lam : Weight s) (x : Fin s → ℝ) (X : L)
    (htri : ∀ i, quaternionicResidualOrdinaryPositiveLineMatrix s m i X 0 1 = 0)
    (v : (Z lam).V) :
    let Z' := pairCharacterTwist (quaternionicResidualOrdinaryLeviParameters s m lam x) (Z lam)
    let F : Module.Dual ℂ Z'.V := quaternionicResidualOrdinaryFirstCoefficient s m lam
    F (Z'.action X v) =
      (∑ i, (((x i : ℂ) + (lam i : ℂ) / 2) *
        quaternionicResidualOrdinaryPositiveLineMatrix s m i X 0 0 +
        ((x i : ℂ) - (lam i : ℂ) / 2) *
        quaternionicResidualOrdinaryPositiveLineMatrix s m i X 1 1)) *
          F v := by
  intro Z' F'
  let χ := quaternionicResidualOrdinaryLeviParameters s m lam x
  let F₀ := quaternionicResidualOrdinaryFirstCoefficient s m lam
  let F := quaternionicResidualFirstCoefficient lam
  let a (i : Fin s) := (lam i : ℂ) * quaternionicResidualOrdinaryPositiveLineMatrix s m i X 0 0
  have hraw (i : Fin s) (z : Sym[ℂ]^(lam i) (ℂ × ℂ)) :
      quaternionicLineFirstCoefficient (lam i)
        (quaternionicResidualOrdinaryRawLineDifferential s m i (lam i) X z) =
          a i * quaternionicLineFirstCoefficient (lam i) z := by
    rw [quaternionicResidualOrdinaryRawLineDifferential_apply]
    exact quaternionicLineFirstCoefficient_derivation (lam i) _ (htri i) z
  have ht := tensorFunctional_differential
    (fun i ↦ quaternionicLineFirstCoefficient (lam i))
    (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i))
    X a hraw ((C lam) v)
  have hrawValue (u : (Z lam).V) : F₀ ((Z lam).action X u) = (∑ i, a i) * F₀ u := by
    dsimp only [F₀, quaternionicResidualOrdinaryFirstCoefficient, LinearMap.comp_apply]
    exact (congrArg F
      (quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action s m lam X u)).trans
        (tensorFunctional_differential
          (fun i ↦ quaternionicLineFirstCoefficient (lam i))
          (fun i ↦ quaternionicResidualOrdinaryRawLineDifferential s m i (lam i))
          X a hraw ((C lam) u))
  have hscalar : (∑ i, a i) + χ.differential X =
      ∑ i, (((x i : ℂ) + (lam i : ℂ) / 2) *
        quaternionicResidualOrdinaryPositiveLineMatrix s m i X 0 0 +
        ((x i : ℂ) - (lam i : ℂ) / 2) *
        quaternionicResidualOrdinaryPositiveLineMatrix s m i X 1 1) := by
    rw [quaternionicResidualOrdinaryLeviParameters_differential,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [a, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    ring
  exact (eigenfunctional_characterTwist χ (Z lam) F₀ X (∑ i, a i) hrawValue v).trans
    (congrArg (fun c : ℂ ↦ c * F₀ v) hscalar)

end SectionFive
end ClassicalFPP
