import AlgebraicFPP.RealAlgebraicCurve
import AlgebraicFPP.RegularDifferential

/-! Tangent curves in the compact real form of the given Cartan pair. -/
noncomputable section
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.ClassicalLinearRealGroup
set_option autoImplicit false
set_option maxHeartbeats 660000

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
local notation "B" => ℂ ⊗[ℝ] K
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] K)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A
local instance : Algebra K ℝ := counitAlgebra ℝ K

/-- A tangent functional which is real on the original algebra is the
complexification of a real tangent functional. -/
theorem real_tangent (D : 𝔨)
    (h : ∀ a : K, ∃ y : ℝ, tangentFunctional (B) D (1 ⊗ₜ[ℝ] a) = (y : ℂ)) :
    ∃ Z : AlgebraicGroupLieAlgebra ℝ K, ∀ a : K,
      tangentFunctional (B) D (1 ⊗ₜ[ℝ] a) =
        (Coalgebra.counit (R := ℝ) (Z.val a) : ℂ) := by
  let i : K →ₗ[ℝ] B := TensorProduct.mk ℝ ℂ K 1
  let d := Complex.reCLM.toLinearMap.comp (((tangentFunctional (B) D).restrictScalars ℝ).comp i)
  have he (a : K) : tangentFunctional (B) D (1 ⊗ₜ[ℝ] a) = (d a : ℂ) := by
    obtain ⟨y,hy⟩ := h a
    change _ = ((tangentFunctional (B) D (1 ⊗ₜ[ℝ] a)).re : ℂ)
    rw [hy,Complex.ofReal_re]
  have hm (a b : K) :
      d (a * b) = Coalgebra.counit (R := ℝ) a * d b + Coalgebra.counit (R := ℝ) b * d a := by
    apply Complex.ofReal_injective
    have ht := tangentFunctional_mul D (1 ⊗ₜ[ℝ] a) (1 ⊗ₜ[ℝ] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,he,he,he] at ht
    have hcu : Coalgebra.counit (R := ℂ) (1 : ℂ) = 1 := (Bialgebra.counitAlgHom ℂ ℂ).map_one
    have hal (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl
    simp only [TensorProduct.counit_tmul,Algebra.smul_def,hcu,mul_one,hal] at ht
    push_cast
    convert ht using 1
    ring
  let u : Derivation ℝ K ℝ := Derivation.mk' d hm
  refine ⟨identityDerivationEquivLeftInvariant ℝ K u,fun a ↦ ?_⟩
  rw [he]
  exact congrArg Complex.ofReal (counit_extendIdentityDerivation ℝ K u a).symm

/-- The curve of real points has the prescribed derivative also on all
complex regular functions. -/
theorem real_tangent_curve (D : 𝔨)
    (h : ∀ a : K, ∃ y : ℝ, tangentFunctional (B) D (1 ⊗ₜ[ℝ] a) = (y : ℂ)) :
    ∃ c : ℝ → K →ₐ[ℝ] ℝ, c 0 = Bialgebra.counitAlgHom ℝ K ∧
      ∀ a : B, HasDerivAt (fun t ↦ complexPoint K (c t) a) (tangentFunctional (B) D a) 0 := by
  obtain ⟨Z,hZ⟩ := real_tangent D h
  obtain ⟨c,h₀,hc⟩ := DerivationSeries.real_curve Z
  refine ⟨c,h₀,fun a ↦ ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul z a =>
    have he : tangentFunctional (B) D (z ⊗ₜ[ℝ] a) =
        z * (Coalgebra.counit (R := ℝ) (Z.val a) : ℂ) := by
      rw [← hZ,← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    have ht := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hc a)).const_mul z
    rw [he]
    exact ht

variable [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] {G : ClassicalLinearRealGroup A}

/-- The compact real Lie algebra differentiates actual compact points. -/
theorem HasCompactPair.curve :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
    ∀ (D : 𝔨), complexificationConjugation 𝔤₀ (P.inclusion D) = P.inclusion D →
    ∃ c : ℝ → K →ₐ[ℝ] ℝ, c 0 = Bialgebra.counitAlgHom ℝ K ∧
      ∀ a : B, HasDerivAt (fun t ↦ complexPoint K (c t) a) (tangentFunctional (B) D a) 0 := by
  letI := G.simple
  intro P h D hX
  obtain ⟨r,hr,_,hd,_⟩ := h
  apply real_tangent_curve
  intro a
  obtain ⟨b,rfl⟩ := hr.1 a
  rw [← hd]
  apply Complex.conj_eq_iff_real.mp
  rw [← differential_conjugate,hX]

end ClassicalFPP.ClassicalLinearRealGroup
