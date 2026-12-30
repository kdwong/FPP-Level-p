import AlgebraicFPP.IntegralTorus

/-! The diagonal torus for a finite covering of a matrix group. -/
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
  (b : Module.Basis ι ℂ V)
  (inj : Function.Injective (lieAction (B := A) V))
  (hw : ∀ i k, lieAction V (D i) (b k) = (if i = k then 1 else (0 : ℂ)) • b k)
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
attribute [local instance 100] LieRing.ofAssociativeRing

include inj b hw in
theorem diagonal_commute (i j : ι) : ⁅D i,D j⁆ = 0 := by
  apply inj
  rw [(lieAction (B := A) V).map_lie,map_zero]
  apply b.ext
  intro k
  change lieAction V (D i) (lieAction V (D j) (b k)) -
    lieAction V (D j) (lieAction V (D i) (b k)) = 0
  rw [hw,hw,map_smul,map_smul,hw,hw,smul_comm,sub_self]

include b hw in
theorem diagonal_period (i : ι) :
    pointRepresentation r (degreePoint (Complex.I • D i) (2 * π)) = 1 := by
  apply b.ext
  intro k
  let z : ℂ := if i = k then 1 else 0
  have hv : b k ∈ (lieAction V (Complex.I • D i)).maxGenEigenspace (Complex.I * z) := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff,map_smul,LinearMap.smul_apply,hw,mul_smul]
  change atPoint (degreePoint (Complex.I • D i) (2 * π)).ofConv r (b k) = b k
  rw [degreePoint_weight _ _ r (Complex.I*z) hv]
  by_cases h : i = k <;> simp [z,h,Complex.exp_two_pi_mul_I]

include inj b hw in
/-- The compact group may have a finite central kernel. An exponent
for this kernel is the only scaling required on the diagonal torus. -/
theorem torus_of_matrix_cover (d : ℕ)
    (hk : ∀ p : G, pointRepresentation r p = 1 → p ^ d = 1) :
    ∃ f : A →ₐc[ℂ] DiagonalLaurentCoordinate ι,
      ∀ i, coordinateTangentMap f (diagonalLaurentTangent i) = (d : ℂ) • D i := by
  let Y := fun i ↦ Complex.I • D i
  let c := -(d : ℂ) * Complex.I
  have hc : c * Complex.I = (d : ℂ) := by
    rw [show c = -(d : ℂ) * Complex.I from rfl,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg]
  have he : ∀ i j, ⁅Y i,Y j⁆ = 0 := by
    intro i j
    simp only [Y,smul_lie,lie_smul,diagonal_commute D b inj hw,smul_zero]
  have hh (i k : ι) :
      ∃ z : ℂ, lieAction V (Y i) (b k) = z • b k ∧ ∃ l : ℤ, c * z = l := by
    refine ⟨Complex.I * (if i = k then 1 else 0),?_,if i = k then Int.ofNat d else 0,?_⟩
    · rw [show Y i = Complex.I • D i from rfl,map_smul,LinearMap.smul_apply,hw,mul_smul]
    rw [← mul_assoc,hc]
    split_ifs <;> simp
  obtain ⟨f,hf⟩ := integral_torus Y c b inj he hh
    (fun i ↦ integral_of_period (Y i) d (hk _ (diagonal_period D b hw i)))
  refine ⟨f,fun i ↦ ?_⟩
  rw [hf,show Y i = Complex.I • D i from rfl,smul_smul,hc]

end ClassicalFPP.WeightLattice
