import AlgebraicFPP.PeriodicTangent
import ClassicalFPP.DiagonalLaurentTangent

/-! The Laurent algebra map of a single integral Lie direction. -/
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
local notation "ε" => Coalgebra.counit (R := ℂ) (A := A)

/-- The character of the i-th coordinate circle on a homogeneous
space. The value away from integral degrees is immaterial. -/
def degreeRow (a : ℂ) : ι → ℤ := Pi.single i ⌊(c * a).re⌋

theorem degreeRow_eq {a : ℂ} {k : ℤ} (ha : c * a = (k : ℂ)) :
    degreeRow i c a = Pi.single i k := by
  simp [degreeRow,ha]

theorem degreeRow_add (h : IntegralDegrees D c) {a b : ℂ} {x y : A}
    (hx : x ∈ E a) (hy : y ∈ E b) (nx : x ≠ 0) (ny : y ≠ 0) :
    degreeRow i c (a+b) = degreeRow i c a + degreeRow i c b := by
  obtain ⟨m,hm⟩ := h a x hx nx
  obtain ⟨n,hn⟩ := h b y hy ny
  have he : c * (a+b) = ((m+n : ℤ) : ℂ) := by rw [mul_add,hm,hn,Int.cast_add]
  rw [degreeRow_eq i c he,degreeRow_eq i c hm,degreeRow_eq i c hn,Pi.single_add]

private def grading : DirectSum.Decomposition (E) :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.independent_maxGenEigenspace (T)) (weight_span D)).chooseDecomposition

private def onDegree (a : ℂ) : E a →ₗ[ℂ] U :=
  ((ε).comp (E a).subtype).smulRight (diagonalLaurentMonomial (degreeRow i c a))

def laurentRestriction : A →ₗ[ℂ] U := by
  letI := grading D
  exact (DirectSum.toModule ℂ ℂ (U) (onDegree D i c)).comp
    (DirectSum.decomposeLinearEquiv (E)).toLinearMap

theorem laurentRestriction_apply (a : ℂ) {x : A} (hx : x ∈ E a) :
    laurentRestriction D i c x = ε x • diagonalLaurentMonomial (degreeRow i c a) := by
  letI := grading D
  let w : E a := ⟨x,hx⟩
  change DirectSum.toModule ℂ ℂ (U) (onDegree D i c)
    (DirectSum.decomposeLinearEquiv (E) (w : A)) = _
  rw [DirectSum.decomposeLinearEquiv_apply,DirectSum.decompose_coe]
  change DirectSum.toModule ℂ ℂ (U) (onDegree D i c) (DirectSum.lof ℂ ℂ (E) a w) = _
  rw [DirectSum.toModule_lof]
  rfl

theorem laurentRestriction_one : laurentRestriction D i c 1 = 1 := by
  have h : (1 : A) ∈ E 0 := by
    apply Module.End.eigenspace_le_maxGenEigenspace
    rw [Module.End.mem_eigenspace_iff]
    change D.val 1 = _
    simp
  rw [laurentRestriction_apply D i c 0 h,
    show degreeRow i c 0 = 0 by simp [degreeRow]]
  simp [diagonalLaurentMonomial,AddMonoidAlgebra.one_def]

theorem laurentRestriction_mul (h : IntegralDegrees D c) (x y : A) :
    laurentRestriction D i c (x*y) = laurentRestriction D i c x * laurentRestriction D i c y := by
  induction x using regular_induction D with
  | zero => simp
  | add x z hx hz => simp only [add_mul,map_add,hx,hz]
  | mem a x hx =>
    induction y using regular_induction D with
    | zero => simp
    | add y z hy hz => simp only [mul_add,map_add,hy,hz]
    | mem b y hy =>
      by_cases nx : x = 0
      · simp [nx]
      by_cases ny : y = 0
      · simp [ny]
      rw [laurentRestriction_apply D i c (a+b) (product_mem_tangentGenEigenspace D.val _ _ hx hy),
        laurentRestriction_apply D i c a hx,laurentRestriction_apply D i c b hy,
        degreeRow_add D i c h hx hy nx ny,smul_mul_assoc,mul_smul_comm,smul_smul]
      simp [diagonalLaurentMonomial,AddMonoidAlgebra.single_mul_single,Bialgebra.counit_mul]

def laurentAlg (h : IntegralDegrees D c) : A →ₐ[ℂ] U :=
  AlgHom.ofLinearMap (laurentRestriction D i c) (laurentRestriction_one D i c)
    (laurentRestriction_mul D i c h)

end ClassicalFPP.WeightLattice
