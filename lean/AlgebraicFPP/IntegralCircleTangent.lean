import AlgebraicFPP.IntegralCircle
import ClassicalFPP.RationalTangentJordan

/-! Differential of an algebraic circle in a faithful representation. -/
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
  (D : AlgebraicGroupLieAlgebra ℂ A)
local notation "T" => D.val.toLinearMap
local notation "E" => fun a : ℂ ↦ Module.End.maxGenEigenspace D.val.toLinearMap a
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
variable {ι : Type} [DecidableEq ι] (i : ι) (c : ℂ)
local notation "U" => DiagonalLaurentCoordinate ι
local notation "ε" => (Coalgebra.counit : A →ₗ[ℂ] ℂ)
local notation "H" => WithConv ((U) →ₐ[ℂ] ℂ)
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)
local notation "ρ" => pointRepresentation (reg)
variable (h : IntegralDegrees D c)
local notation "m₀" a:arg => degreeRow i c a

variable [Fintype ι]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]

theorem circle_tangent_on_weight (j : ι) (a : ℂ) {v : V}
    (hv : v ∈ (lieAction V D).maxGenEigenspace a) :
    lieAction V (coordinateTangentMap (circle D i c h) (diagonalLaurentTangent j)) v =
      (((m₀ a) j : ℤ) : ℂ) • v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let f := matrixCoefficientHom (B := A) φ
  have hf (u : V) : f (lieAction V D u) = (T) (f u) :=
    (differential_natural D f u).symm.trans
      (LinearMap.congr_fun (regular_lieAction_eq_derivation D) _)
  have hm := map_maxGenEigenspace_of_intertwining (f := lieAction V D) (g := T)
    f.toLinearMap hf a hv
  rw [map_sub,← evaluate_matrixCoefficient_tangent _ φ v,
    coordinateTangentMap_functional,diagonalLaurentTangent_functional]
  change diagonalLaurentExponent j (laurentRestriction D i c (f.toLinearMap v)) - _ = 0
  rw [laurentRestriction_apply D i c a hm,map_smul,diagonalLaurentExponent_monomial,
    show ε (f.toLinearMap v) = φ v from counit_matrixCoefficient φ v,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

/-- A faithful differential and a simultaneous basis of integral
weights identify the tangent of the resulting circle. -/
theorem circle_tangent {κ : Type} (b : Module.Basis κ ℂ V)
    (inj : Function.Injective (lieAction (B := A) V))
    (hw : ∀ k, ∃ z : ℂ, lieAction V D (b k) = z • b k ∧ ∃ l : ℤ, c * z = l)
    (j : ι) :
    coordinateTangentMap (circle D i c h) (diagonalLaurentTangent j) =
      if j = i then c • D else 0 := by
  apply inj
  apply b.ext
  intro k
  obtain ⟨a,he,l,hl⟩ := hw k
  have hv : b k ∈ (lieAction V D).maxGenEigenspace a :=
    by
      apply Module.End.eigenspace_le_maxGenEigenspace
      rwa [Module.End.mem_eigenspace_iff]
  rw [circle_tangent_on_weight D i c h j a hv,degreeRow_eq i c hl]
  split_ifs with hij
  · subst j
    rw [Pi.single_eq_same,← hl,map_smul,LinearMap.smul_apply,he,mul_smul]
  rw [Pi.single_eq_of_ne hij,Int.cast_zero,zero_smul,map_zero,LinearMap.zero_apply]

end ClassicalFPP.WeightLattice
