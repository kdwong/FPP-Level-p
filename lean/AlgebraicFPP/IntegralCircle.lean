import AlgebraicFPP.IntegralCocharacter
import ClassicalFPP.RationalPointHomBialgebra
import ClassicalFPP.CompactTorusPoints

/-! The algebraic circle defined by an integral regular action. -/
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
local notation "m" a:arg => diagonalLaurentMonomial (degreeRow i c a)

/-- The regular representation distinguishes all algebraic points,
irrespective of reducedness of the coordinate ring. -/
theorem regular_point_injective :
    Function.Injective (pointRepresentation (inferInstance : TauCeti.Comodule ℂ A A)) := by
  intro p q hp
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  have he := congrArg (fun x ↦ (1 : G).ofConv x) (LinearMap.congr_fun hp a)
  change (1 : G).ofConv (atPoint p.ofConv (reg) a) =
    (1 : G).ofConv (atPoint q.ofConv (reg) a) at he
  rwa [regular_atPoint_eval,regular_atPoint_eval,one_mul,one_mul] at he

def circlePoint (p : H) : G := toConv (p.ofConv.comp (laurentAlg D i c h))

theorem circlePoint_action (p : H)
    {V : Type} [AddCommGroup V] [Module ℂ V] (r : TauCeti.Comodule ℂ A V)
    (a : ℂ) {v : V} (hv : letI := r; v ∈ (lieAction V D).maxGenEigenspace a) :
    pointRepresentation r (circlePoint D i c h p) v = p.ofConv (m a) • v := by
  letI := r
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let f := matrixCoefficientHom (B := A) φ
  have hf (u : V) : f (lieAction V D u) = (T) (f u) :=
    (differential_natural D f u).symm.trans
      (LinearMap.congr_fun (regular_lieAction_eq_derivation D) _)
  have hm := map_maxGenEigenspace_of_intertwining (f := lieAction V D) (g := T)
    f.toLinearMap hf a hv
  change φ (atPoint (circlePoint D i c h p).ofConv r v - _) = 0
  rw [map_sub,← matrixCoefficient_atPoint r,map_smul]
  change p.ofConv (laurentRestriction D i c (f.toLinearMap v)) - _ = 0
  rw [laurentRestriction_apply D i c a hm,map_smul,smul_eq_mul,smul_eq_mul]
  rw [show ε (f.toLinearMap v) = φ v from counit_matrixCoefficient φ v,mul_comm,sub_self]

theorem circlePoint_regular (p : H) (a : ℂ) {v : A} (hv : v ∈ E a) :
    (ρ) (circlePoint D i c h p) v = p.ofConv (m a) • v := by
  apply circlePoint_action
  change v ∈ (lieAction A D).maxGenEigenspace a
  rwa [regular_lieAction_eq_derivation D]

theorem circlePoint_one : circlePoint D i c h 1 = 1 := by
  apply regular_point_injective
  rw [map_one]
  apply LinearMap.ext
  intro v
  induction v using regular_induction D with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mem a v hv =>
    rw [circlePoint_regular D i c h 1 a hv]
    change (Coalgebra.counit (R := ℂ)) (m a) • v = v
    simp [diagonalLaurentMonomial,AddMonoidAlgebra.counit_single]

theorem monomial_mul_eval (p q : H) (b : ι → ℤ) :
    (p*q).ofConv (diagonalLaurentMonomial b) =
      p.ofConv (diagonalLaurentMonomial b) * q.ofConv (diagonalLaurentMonomial b) := by
  rw [AlgHom.convMul_apply,
    (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) b).comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul]

theorem circlePoint_mul (p q : H) :
    circlePoint D i c h (p*q) = circlePoint D i c h p * circlePoint D i c h q := by
  apply regular_point_injective
  rw [map_mul]
  apply LinearMap.ext
  intro v
  induction v using regular_induction D with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mem a v hv =>
    rw [Module.End.mul_apply,circlePoint_regular D i c h _ a hv,circlePoint_regular D i c h _ a hv,
      map_smul,circlePoint_regular D i c h _ a hv,monomial_mul_eval,smul_smul,mul_comm]

theorem laurent_separates [Fintype ι] : AlgebraicPointsSeparate (U) :=
  fun x y hxy ↦ CompactTorus.evaluation_separating ι x y (fun t ↦ hxy _)

/-- A homomorphism from the diagonal torus, trivial on the other coordinates. -/
def circle [Fintype ι] : A →ₐc[ℂ] U :=
  bialgHomOfPointHom laurent_separates (laurentAlg D i c h)
    { toFun := circlePoint D i c h
      map_one' := circlePoint_one D i c h
      map_mul' := circlePoint_mul D i c h } (fun _ ↦ rfl)

end ClassicalFPP.WeightLattice
