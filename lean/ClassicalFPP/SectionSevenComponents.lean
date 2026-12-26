import ClassicalFPP.SectionSevenDeterminant
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! The determinant character in the compact and the unipotent
parts of an exchange of two planes. -/

noncomputable section
open Filter Matrix Equiv
open scoped Topology Classical MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionSeven

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem detSign_local (x : GL n ℝ) : ∀ᶠ y in 𝓝 x, detSign y = detSign x := by
  have hd : Continuous (fun y : GL n ℝ ↦ y.val.det) := Units.continuous_val.matrix_det
  have h : ContinuousAt (fun y : GL n ℝ ↦ SignType.sign y.val.det) x :=
    ContinuousAt.comp (f := fun y : GL n ℝ ↦ y.val.det)
      (continuousAt_sign_of_ne_zero x.det_ne_zero) hd.continuousAt
  have he : ∀ᶠ s in 𝓝 (SignType.sign x.val.det), s = SignType.sign x.val.det := by
    simp [nhds_discrete]
  filter_upwards [h.eventually he] with y hy
  apply Units.ext
  exact congrArg (fun s : SignType ↦ (s : ℤ)) hy

theorem productSign_local {G ι : Type*} [TopologicalSpace G] [Group G] [Fintype ι]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (p : ∀ i, G →* GL (m i) ℝ) (hp : ∀ i, Continuous (p i)) (x : G) :
    ∀ᶠ y in 𝓝 x, productSign p y = productSign p x := by
  have he (i) : ∀ᶠ y in 𝓝 x, detSign (p i y) = detSign (p i x) :=
    (hp i).continuousAt.eventually (detSign_local _)
  filter_upwards [eventually_all.mpr he] with y hy
  rw [productSign, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
  exact Finset.prod_congr rfl (fun i _ ↦ hy i)

/-- Every element of a real vector root group is a square. -/
theorem root_positive {G : Type*} [Group G] (χ : G →* ℤˣ)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (u : E → G)
    (hu : ∀ x y, u (x+y) = u x * u y) (x : E) : χ (u x) = 1 := by
  have h : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x = x := by
    rw [← add_smul]
    norm_num
  rw [← h, hu, map_mul, Int.units_mul_self]

theorem plane_exchange_positive {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : E → GL (Fin 2 × n) ℝ) (hu : ∀ x y, u (x+y) = u x * u y) (x : E) (p : Perm n) :
    detSign (permutationGL (Equiv.prodCongrRight (fun _ : Fin 2 ↦ p)) * u x) = 1 := by
  rw [map_mul, determinant_permutation, planePermutation_sign, root_positive _ _ hu, one_mul]

end ClassicalFPP.SectionSeven
