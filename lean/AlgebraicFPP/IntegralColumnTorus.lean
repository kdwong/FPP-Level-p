import SharedGK.Modules.Basic
import AlgebraicFPP.DiagonalMatrixTorus

noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct DirectSum ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {V : Type} [AddCommGroup V] [Module ℂ V] [r : TauCeti.Comodule ℂ A V]
  (D : ι → AlgebraicGroupLieAlgebra ℂ A)

  {κ : Type} (b : Module.Basis κ ℂ V)
  (inj : Function.Injective (lieAction (B := A) V))
  (closed : ∀ p : WithConv (A →ₐ[ℂ] ℂ), pointRepresentation r p = 1 → p = 1)
  (hw : ∀ i k, ∃ a : ℤ, lieAction V (D i) (b k) = (a : ℂ) • b k)

attribute [local instance 100] LieRing.ofAssociativeRing

include closed inj b hw in
/-- A simultaneous integral diagonal action on a faithful representation
integrates to a morphism from the split torus. No independence of the
weights or choice of primitive generators is required. -/
theorem torus_of_integral_columns :
    ∃ f : A →ₐc[ℂ] DiagonalLaurentCoordinate ι,
      ∀ i, coordinateTangentMap f (diagonalLaurentTangent i) = D i := by
  let Y := fun i ↦ Complex.I • D i
  let c := -(1 : ℂ) * Complex.I
  have hc : c * Complex.I = 1 := by
    simp [c,mul_assoc,Complex.I_mul_I]
  have hd (i j : ι) : ⁅D i,D j⁆ = 0 := by
    apply inj
    rw [(lieAction (B := A) V).map_lie,map_zero]
    apply b.ext
    intro k
    obtain ⟨a,ha⟩ := hw i k
    obtain ⟨d,hb⟩ := hw j k
    change lieAction V (D i) (lieAction V (D j) (b k)) -
      lieAction V (D j) (lieAction V (D i) (b k)) = 0
    rw [ha,hb,map_smul,map_smul,ha,hb,smul_comm,sub_self]
  have he (i j : ι) : ⁅Y i,Y j⁆ = 0 := by
    simp only [Y,smul_lie,lie_smul,hd,smul_zero]
  have hh (i : ι) (k : κ) :
      ∃ z : ℂ, lieAction V (Y i) (b k) = z • b k ∧ ∃ l : ℤ, c * z = l := by
    obtain ⟨a,ha⟩ := hw i k
    refine ⟨Complex.I * (a : ℂ),?_,a,?_⟩
    · rw [show Y i = Complex.I • D i from rfl,map_smul,LinearMap.smul_apply,ha,mul_smul]
    rw [← mul_assoc,hc,one_mul]
  have hp (i : ι) : degreePoint (Y i) (2 * π) ^ 1 = 1 := by
    rw [pow_one]
    apply closed
    apply b.ext
    intro k
    obtain ⟨a,ha⟩ := hw i k
    have hv : b k ∈ (lieAction V (Y i)).maxGenEigenspace (Complex.I * (a : ℂ)) := by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rw [Module.End.mem_eigenspace_iff,show Y i = Complex.I • D i from rfl,
        map_smul,LinearMap.smul_apply,ha,mul_smul]
    change atPoint (degreePoint (Y i) (2 * π)).ofConv r (b k) = b k
    rw [degreePoint_weight _ _ r _ hv,Complex.ofReal_mul,Complex.ofReal_ofNat,
      ← mul_assoc,mul_comm _ (a : ℂ),Complex.exp_int_mul_two_pi_mul_I,one_smul]
  obtain ⟨f,hf⟩ := integral_torus Y c b inj he hh
    (fun i ↦ by simpa only [Nat.cast_one,c] using integral_of_period (Y i) 1 (hp i))
  refine ⟨f,fun i ↦ ?_⟩
  rw [hf,show Y i = Complex.I • D i from rfl,smul_smul,hc,one_smul]

end ClassicalFPP.WeightLattice
