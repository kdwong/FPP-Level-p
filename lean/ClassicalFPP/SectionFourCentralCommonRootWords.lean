import ClassicalFPP.SectionFourCentralCommonRootCoordinates
import ClassicalFPP.SectionFourCentralResidualCrossRoots

/-! Integer coordinates of every actual root of the central common
Cartan, with an exact bijection onto the type-C root set. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

namespace ClassicalFPP.SectionFour

section Coordinates

variable {m : ℕ} {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The weight with integer coefficients v in the ordered Cartan
coordinates z. -/
def integerCoordinateFunctional (z : H ≃ₗ[ℂ] (Fin m → ℂ)) (v : Fin m → ℤ) :
    Module.Dual ℂ H :=
  ∑ i, (v i : ℂ) • ((LinearMap.proj i).comp z.toLinearMap)

theorem integerCoordinateFunctional_apply (z : H ≃ₗ[ℂ] (Fin m → ℂ))
    (v : Fin m → ℤ) (x : H) :
    integerCoordinateFunctional z v x = ∑ i, (v i : ℂ) * z x i := by
  simp [integerCoordinateFunctional]

theorem integerCoordinateFunctional_injective (z : H ≃ₗ[ℂ] (Fin m → ℂ)) :
    Function.Injective (integerCoordinateFunctional z) := by
  intro v w he
  funext i
  apply Int.cast_injective (α := ℂ)
  have h := LinearMap.congr_fun he (z.symm (Pi.single i 1))
  simpa [integerCoordinateFunctional_apply, Pi.single_apply, mul_ite] using h

theorem integerCoordinateFunctional_root (z : H ≃ₗ[ℂ] (Fin m → ℂ))
    (p q : Fin m ⊕ Fin m) (x : H) :
    integerCoordinateFunctional z (integerSymplecticRoot p q) x =
      nativeSignedDiagonal (z x) p - nativeSignedDiagonal (z x) q := by
  rw [integerCoordinateFunctional_apply]
  cases p <;> cases q <;>
    simp [integerSymplecticRoot, nativeSignedDiagonal, Pi.single_apply,
      add_mul, Finset.sum_add_distrib, ite_mul, sub_eq_add_neg]

end Coordinates

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "a" => originalNativeFullCartan n
local notation "b" => centralCommonCartan s hs
local notation "E" => centralNativeFullCartanEquiv s hs

/-- The common Cartan has the original ordered full diagonal coordinates. -/
def centralCommonCartanCoordinates : (b) ≃ₗ[ℂ] (Fin n → ℂ) :=
  (E).symm.toLinearEquiv.trans (originalNativeFullCartanCoordinates n)

local notation "z" => centralCommonCartanCoordinates s hs

theorem centralCommonCartanCoordinates_apply (H : (b)) (i : Fin n) :
    (z) H i = (centralCommonCoordinates s hs H.val).val (.inl i) (.inl i) := by
  have he := centralNativeFullCartanEquiv_coordinates s hs ((E).symm H)
  rw [(E).apply_symm_apply] at he
  change ((originalNativeSymplecticMatrixCoordinates n).lie ((E).symm H).val).val
    (.inl i) (.inl i) = _
  exact congrArg (fun X : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦
    X.val (.inl i) (.inl i)) he.symm

theorem centralCommonCartanCoordinates_parameter (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    (z) ⟨originalNativeParameterElement n l, centralParameter_mem_commonCartan s hs l hl⟩ =
      fun i ↦ (l i : ℂ) := by
  funext i
  rw [centralCommonCartanCoordinates_apply, centralCommonCoordinates_parameter s hs l hl]
  simp

/-- Every actual common-Cartan root has an integer type-C word. -/
theorem centralCommon_root_integerWord (beta : (b).root) :
    ∃ v ∈ integerSymplecticRootSet n,
      ∀ H : (b), beta.1 H = integerCoordinateFunctional (z) v H := by
  obtain ⟨F, hF, _⟩ := centralCommon_exists_rootEquiv s hs
  let alpha := F.symm beta
  obtain ⟨p, q, hpq, hp⟩ := originalNativeFull_root_coordinates n alpha
  refine ⟨integerSymplecticRoot p q,
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, hpq⟩, rfl⟩, ?_⟩
  intro H
  have h := hF alpha ((E).symm H)
  rw [show F alpha = beta from F.apply_symm_apply beta, (E).apply_symm_apply] at h
  rw [h, hp, integerCoordinateFunctional_root]
  rfl

/-- Every integer type-C word occurs as an actual common-Cartan root. -/
theorem centralCommon_exists_root_of_integerWord (v : Fin n → ℤ)
    (hv : v ∈ integerSymplecticRootSet n) :
    ∃ beta : (b).root, ∀ H : (b), beta.1 H = integerCoordinateFunctional (z) v H := by
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hv
  have hpq' : p ≠ q := (Finset.mem_offDiag.mp hpq).2.2
  obtain ⟨alpha, ha⟩ := exists_originalNativeFull_root_of_pair n p q hpq'
  obtain ⟨F, hF, _⟩ := centralCommon_exists_rootEquiv s hs
  refine ⟨F alpha, ?_⟩
  intro H
  have h := hF alpha ((E).symm H)
  rw [(E).apply_symm_apply] at h
  rw [h, integerCoordinateFunctional_root]
  exact LinearMap.congr_fun ha ((E).symm H)

/-- An exact bijection, so repeated signed matrix positions do not
introduce multiplicities in the actual root count. -/
theorem centralCommon_exists_rootIntegerEquiv :
    ∃ F : (b).root ≃ {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n},
      ∀ (beta : (b).root) (H : (b)),
        beta.1 H = integerCoordinateFunctional (z) (F beta).val H := by
  let f : (b).root → {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n} := fun beta ↦
    ⟨(centralCommon_root_integerWord s hs beta).choose,
      (centralCommon_root_integerWord s hs beta).choose_spec.1⟩
  have he (beta : (b).root) (H : (b)) :
      beta.1 H = integerCoordinateFunctional (z) (f beta).val H :=
    (centralCommon_root_integerWord s hs beta).choose_spec.2 H
  have hinj : Function.Injective f := by
    intro alpha beta hab
    apply (IsKilling.rootSystem (b)).root.injective
    apply LinearMap.ext
    intro H
    change alpha.1 H = beta.1 H
    rw [he alpha H, he beta H, congrArg Subtype.val hab]
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨beta, hb⟩ := centralCommon_exists_root_of_integerWord s hs v.val v.property
    refine ⟨beta, Subtype.ext ?_⟩
    apply integerCoordinateFunctional_injective (z)
    ext H
    exact (he beta H).symm.trans (hb H)
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, he⟩

end ClassicalFPP.SectionFour
