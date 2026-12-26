import ClassicalFPP.SectionFiveQuaternionicOrdinaryDensityCoordinates

/-! The original quaternionic infinitesimal-parameter dictionary and its exact rho shift. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem sum_smul_add_sub_eq
    {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℂ V]
    (a b c d : J → ℂ) (L : J → V) (he : ∀ i, a i + b i - c i = d i) :
    (∑ i, a i • L i) + (∑ i, b i • L i) - (∑ i, c i • L i) = ∑ i, d i • L i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul, ← sub_smul, he]

variable (s m : ℕ)
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "h" => quaternionicOrdinaryFullCartan s m
local notation "CC" => quaternionicOrdinaryCartanCoordinates s m
local notation "C" => quaternionicResidualOrdinaryPositiveCartan s m

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The linear weight with the prescribed defining-coordinate coefficients
on the original full Cartan. -/
def quaternionicOrdinaryCartanWeight (b : A → ℂ) : Module.Dual ℂ h :=
  ∑ i : A, b i • ((LinearMap.proj (R := ℂ) (φ := fun _ : A ↦ ℂ) i).comp (CC).toLinearMap)

theorem quaternionicOrdinaryCartanWeight_apply (b : A → ℂ) (H : h) :
    quaternionicOrdinaryCartanWeight s m b H = ∑ i : A, b i * (CC) H i := by
  simp only [quaternionicOrdinaryCartanWeight, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
  rfl

/-- The already established coefficient-functional weight before the
ordinary half-density is inserted. -/
def quaternionicOrdinaryCoefficientCartanCoordinates (lam : Weight s) (x : Fin s → ℝ) : A → ℂ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ (x i : ℂ) + (lam i : ℂ) / 2)
    (fun i ↦ (x i : ℂ) - (lam i : ℂ) / 2))

/-- The paper's parameter: the residual string 1,...,m and the two
entries $x_i \pm (\lambda_i+1)/2$ on each retained quaternionic line. -/
def quaternionicOrdinaryInfinitesimalCoordinates (lam : Weight s) (x : Fin s → ℝ) : A → ℂ :=
  Sum.elim (fun j ↦ (j.val : ℂ) + 1)
    (Sum.elim (fun i ↦ (x i : ℂ) + ((lam i + 1 : ℕ) : ℂ) / 2)
      (fun i ↦ (x i : ℂ) - ((lam i + 1 : ℕ) : ℂ) / 2))

/-- The original full Cartan parameter in the explicit quaternionic dictionary. -/
def quaternionicOrdinaryInfinitesimalParameter (lam : Weight s) (x : Fin s → ℝ) :
    Module.Dual ℂ h :=
  quaternionicOrdinaryCartanWeight s m (quaternionicOrdinaryInfinitesimalCoordinates s m lam x)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicResidualOrdinaryPositiveCartan quaternionicOrdinaryPositiveCartan
attribute [local irreducible] quaternionicOrdinaryFullCartan

/-- The coefficient weight plus the actual ordinary half-density,
less the full positive-root half-sum, is exactly the paper's parameter. -/
theorem quaternionicOrdinaryCoefficient_density_rho_shift (lam : Weight s) (x : Fin s → ℝ) :
    quaternionicOrdinaryCartanWeight s m (quaternionicOrdinaryCoefficientCartanCoordinates s m lam x) +
      quaternionicOrdinaryHalfDensityWeight s m - ((C).rho : Module.Dual ℂ h) =
        quaternionicOrdinaryInfinitesimalParameter s m lam x := by
  classical
  let k : A → ℂ := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun i ↦ (m : ℂ) + 2 * i.val + 3 / 2)
      (fun i ↦ (m : ℂ) + 2 * i.val + 3 / 2))
  let a : A → ℂ := fun i ↦ (quaternionicOrdinaryChamberCoordinates s m i : ℂ)
  have hd : quaternionicOrdinaryHalfDensityWeight s m = quaternionicOrdinaryCartanWeight s m k := by
    apply LinearMap.ext
    intro H
    have hcomm : (∑ j : A, k j * (CC) H j) = ∑ j : A, (CC) H j * k j :=
      Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
    have hs := quaternionicOrdinaryPairedCoordinateSum s m ((CC) H)
      (fun i ↦ (m : ℂ) + 2 * i.val + 3 / 2)
    exact (quaternionicOrdinaryHalfDensityWeight_apply s m H).trans
      ((quaternionicOrdinaryCartanWeight_apply s m k H).trans (hcomm.trans hs)).symm
  have hr : ((C).rho : Module.Dual ℂ h) = quaternionicOrdinaryCartanWeight s m a := by
    apply LinearMap.ext
    intro H
    exact (quaternionicOrdinaryRho_apply s m H).trans
      (quaternionicOrdinaryCartanWeight_apply s m a H).symm
  have hc (i : A) : quaternionicOrdinaryCoefficientCartanCoordinates s m lam x i + k i - a i =
      quaternionicOrdinaryInfinitesimalCoordinates s m lam x i := by
    rcases i with i | (i | i) <;>
      simp [quaternionicOrdinaryCoefficientCartanCoordinates, quaternionicOrdinaryInfinitesimalCoordinates,
        k, a, quaternionicOrdinaryChamberCoordinates, quaternionicOrdinaryChamberMagnitudes] <;>
      push_cast <;> ring
  calc
    _ = quaternionicOrdinaryCartanWeight s m (quaternionicOrdinaryCoefficientCartanCoordinates s m lam x) +
        quaternionicOrdinaryCartanWeight s m k - quaternionicOrdinaryCartanWeight s m a :=
      congrArg₂ (fun d r : Module.Dual ℂ h ↦
        quaternionicOrdinaryCartanWeight s m (quaternionicOrdinaryCoefficientCartanCoordinates s m lam x) + d - r)
        hd hr
    _ = _ := sum_smul_add_sub_eq
      (quaternionicOrdinaryCoefficientCartanCoordinates s m lam x) k a
      (quaternionicOrdinaryInfinitesimalCoordinates s m lam x)
      (fun i ↦ (LinearMap.proj (R := ℂ) (φ := fun _ : A ↦ ℂ) i).comp (CC).toLinearMap) hc

end ClassicalFPP.SectionFive
