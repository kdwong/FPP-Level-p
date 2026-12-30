import AlgebraicFPP.DerivationSeries
import AlgebraicFPP.FiniteExponential
import ClassicalFPP.ClassicalGroup
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-! A tangent vector at a real point of an affine algebraic group is
realized by a curve of real points. We use the exponential of a left
invariant derivation on finite-dimensional spaces of coefficients. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule
open scoped TensorProduct
namespace ClassicalFPP.DerivationSeries
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
  (p : A →ₐ[ℝ] ℝ)
local notation "T" => D.toLinearMap

/-- Every function lies in a finite dimensional invariant subspace. -/
def LocallyFinite : Prop :=
  ∀ a : A, ∃ S : Submodule ℝ A, FiniteDimensional ℝ S ∧ a ∈ S ∧ ∀ x ∈ S, T x ∈ S

variable (h : LocallyFinite D)
include h in
theorem exponential (a : A) :
    (∀ t, Summable (term D p t a)) ∧ value D p 0 a = p a ∧
    HasDerivAt (fun t ↦ value D p t a) (p (D a)) 0 := by
  obtain ⟨S,hS,ha,hs⟩ := h a
  letI := hS
  obtain ⟨f,h₀,hd,hf⟩ := finite_coefficient (T) p.toLinearMap a S ha hs
  have e (t : ℝ) : value D p t a = f t := (hf t).tsum_eq
  refine ⟨fun t ↦ (hf t).summable,(e 0).trans h₀,?_⟩
  simp only [e]
  exact hd

theorem constant (t r : ℝ) : value D p t (algebraMap ℝ A r) = r := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [term]
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have he : T (algebraMap ℝ A r) = 0 := D.map_algebraMap r
  simp only [term,pow_succ (T),End.mul_apply,he,map_zero,mul_zero]

/-- Evaluation of the exponential at a character is again a character. -/
def curve (h : LocallyFinite D) (t : ℝ) : A →ₐ[ℝ] ℝ where
  toFun := value D p t
  map_one' := by simpa using constant D p t 1
  map_zero' := by simpa using constant D p t 0
  map_mul' a b := value_mul D p t a b ((exponential D p h a).1 t) ((exponential D p h b).1 t)
  map_add' a b := by
    unfold value
    rw [← ((exponential D p h a).1 t).tsum_add ((exponential D p h b).1 t)]
    exact tsum_congr fun n ↦ by simp only [term,map_add,mul_add]
  commutes' r := constant D p t r

section Group
variable {K : Type} [CommRing K] [HopfAlgebra ℝ K]

theorem invariant_locally_finite (Z : AlgebraicGroupLieAlgebra ℝ K) :
    LocallyFinite Z.val := by
  intro a
  obtain ⟨S,hS,ha⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℝ) (C := K) a
  refine ⟨S.toSubmodule,hS,ha,fun x hx ↦ ?_⟩
  letI := S.instComodule
  let y : S := ⟨x,hx⟩
  let φ : K →ₗ[ℝ] ℝ := (Coalgebra.counit : K →ₗ[ℝ] ℝ).comp Z.val.toLinearMap
  have hv : coactComponent φ (S.subtype y) = S.subtype (coactComponent φ y) := by
    rw [coactComponent_apply,coactComponent_apply,← S.subtype.map_coact_apply,
      LinearMap.tensorComponent_map,LinearMap.comp_id]
    rfl
  have he : coactComponent φ (S.subtype y) = Z.val x :=
    congrArg (fun F : Derivation ℝ K K ↦ F x) (extend_evaluateDerivationAtIdentity ℝ K Z.val Z.property)
  rw [he] at hv
  exact hv.symm ▸ (coactComponent φ y).property

/-- At the identity the curve has the given tangent functional on every
regular function. -/
theorem real_curve (Z : AlgebraicGroupLieAlgebra ℝ K) :
    ∃ c : ℝ → K →ₐ[ℝ] ℝ, c 0 = Bialgebra.counitAlgHom ℝ K ∧
      ∀ a : K, HasDerivAt (fun t ↦ c t a) (Coalgebra.counit (R := ℝ) (Z.val a)) 0 := by
  let p := Bialgebra.counitAlgHom ℝ K
  have h := invariant_locally_finite Z
  exact ⟨curve Z.val p h,AlgHom.ext fun a ↦ (exponential Z.val p h a).2.1,
    fun a ↦ (exponential Z.val p h a).2.2⟩

end Group
end ClassicalFPP.DerivationSeries
