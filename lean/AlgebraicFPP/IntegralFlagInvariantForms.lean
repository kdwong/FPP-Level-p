import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneLifts
import ClassicalFPP.RationalConnectedBilinearForm
import ClassicalFPP.SectionSixOrthogonalForm

/-! Orthogonality of the two rational defining representations. -/

noncomputable section
open Module Matrix Langlands.RealCoveringGroups
  Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 2600
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.RowRotation
open RationalComodule CompactFactor PlaneRotation TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A I J V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V]
local notation "A₁" => ℂ ⊗[ℝ] A
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)


open SectionSeven.Axes
variable {c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {b : Basis I ℂ V}
    {X : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → Matrix I I ℂ}


variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))]
  (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hc : ∀ z : ℂ ⊗[ℝ] A, z*z=z → z=0 ∨ z=1)
  (h : MatrixOn c b X) (hsk : ∀ t, (X t)ᵀ = -X t)

include hs hc h hsk in
theorem invariant_of_orthonormal (Q : LinearMap.BilinForm ℂ V)
    (hq : ∀ i j, Q (b i) (b j) = if i=j then 1 else 0)
    (p : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (x y : V) :
    Q (pointRepresentation c p x) (pointRepresentation c p y) = Q x y := by
  apply bilinear_invariant_of_connected hs hc c c Q _ p.ofConv
  intro t
  let D := infinitesimal c t
  have he : LinearMap.comp Q D = - (Q.compl₂ D) := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change Q (D (b i)) (b j) = -Q (b i) (D (b j))
    dsimp only [D]
    rw [h,h]
    simp only [map_sum,map_smul, LinearMap.sum_apply, LinearMap.smul_apply,hq,smul_eq_mul,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    exact congrArg (fun B : Matrix I I ℂ ↦ B i j) (hsk t)
  intro v w
  change Q (D v) w + Q v (D w) = 0
  apply eq_neg_iff_add_eq_zero.mp
  exact LinearMap.congr_fun (LinearMap.congr_fun he v) w

def euclideanForm (b : Basis I ℂ V) : LinearMap.BilinForm ℂ V :=
  b.constr ℂ b.coord

theorem euclideanForm_apply (i j : I) :
    euclideanForm b (b i) (b j) = if i=j then 1 else 0 := by
  rw [euclideanForm, Basis.constr_basis]
  simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]

include hsk h hs hc in
theorem orthogonal_action {G : Type} [Group G]
    (κ : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
    Nonempty (SectionSix.OrthogonalForm ((pointRepresentation c).comp κ)) := by
  let Q := euclideanForm b
  have e : Q = Q.flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change euclideanForm b (b i) (b j) = euclideanForm b (b j) (b i)
    simp [euclideanForm_apply, eq_comm]
  have es : Q.IsSymm := ⟨fun i j ↦ LinearMap.congr_fun (LinearMap.congr_fun e i) j⟩
  refine ⟨⟨Q,es,?_,fun k ↦ invariant_of_orthonormal hs hc h hsk _ euclideanForm_apply (κ k)⟩⟩
  intro x hx
  apply b.ext_elem
  intro i
  have hq : Q (b i) = b.coord i := b.constr_basis ℂ b.coord i
  have hh := LinearMap.congr_fun hx (b i)
  rw [es.eq,hq] at hh
  simpa [Basis.coord_apply] using hh

#print axioms orthogonal_action
end ClassicalFPP.OrdinaryGrading.RowRotation
