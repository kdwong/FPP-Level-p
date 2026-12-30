import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.FockFinite
import AlgebraicFPP.Symplectic.CyclicCompact

noncomputable section
open Module Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.CyclicSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "extend" => UniversalEnvelopingAlgebra.lift ℂ r

open RationalComodule
variable {B : Type} [CommRing B] [Bialgebra ℂ B]

private theorem eval_injective {T : Type} [AddCommGroup T] [Module ℂ T]
    [TauCeti.Comodule ℂ B T] [TauCeti.Comodule ℂ B V]
    (ht : ∀ S : TauCeti.Subcomodule ℂ B T, S = ⊥ ∨ S = ⊤)
    {y : T} (hy : y ≠ 0) :
    Function.Injective (fun f : Hom ℂ B T V ↦ f y) := by
  intro f g he
  let F := f + (-1 : ℂ) • g
  have hF (x : T) : x ∈ kernel F ↔ f x = g x := by
    change F x = 0 ↔ _
    rw [show F = f + (-1 : ℂ) • g from rfl, Hom.add_apply, Hom.smul_apply, neg_one_smul,
      ← sub_eq_add_neg, sub_eq_zero]
  rcases ht (kernel F) with hb | ha
  · have hm := (hF y).mpr he
    rw [hb] at hm
    exact (hy (TauCeti.Subcomodule.mem_bot.mp hm)).elim
  apply Hom.ext
  intro x
  apply (hF x).mp
  rw [ha]
  exact TauCeti.Subcomodule.mem_top _

/-- If one infinitesimal compact operator acts as the Euler operator
plus a scalar, the rational representation has finite multiplicities.
Evaluation at a single eigenvector of a simple compact type is injective. -/
theorem finite_multiplicities {σ : Type} [Fintype σ]
    (c : TauCeti.Comodule ℂ B V)
    (j : V →ₗ[ℂ] MvPolynomial σ ℂ) (hj : Function.Injective j)
    (D : AlgebraicGroupLieAlgebra ℂ B) (z : ℂ)
    (he : letI := c; ∀ p, j (lieAction V D p) = Oscillator.euler σ (j p) + z • j p) :
    FiniteTypeMultiplicities c := by
  let _ := c
  intro n d hd
  let _ := d
  let T := Fin n → ℂ
  let : Nontrivial T := hd.1
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (lieAction T D)
  obtain ⟨y,hy⟩ := ha.exists_hasEigenvector
  let _ : AddCommGroup (Hom ℂ B T V) := Module.addCommMonoidToAddCommGroup ℂ
  let ev : Hom ℂ B T V →ₗ[ℂ] V :=
    { toFun := fun f ↦ f y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let F := j.comp ev
  have hF : Function.Injective F := hj.comp (eval_injective hd.2 hy.2)
  refine Oscillator.finite_of_euler_scalar (σ := σ) (V := Hom ℂ B T V) F hF (a-z) ?_
  intro f
  change Oscillator.euler σ (j (f y)) = (a-z) • j (f y)
  have h : lieAction V D (f y) = f (lieAction T D y) := differential_natural D f y
  rw [hy.apply_eq_smul, map_smul] at h
  have h' := he (f y)
  rw [h, map_smul] at h'
  rw [sub_smul]
  exact eq_sub_of_add_eq h'.symm

end ClassicalFPP.CyclicSpace
