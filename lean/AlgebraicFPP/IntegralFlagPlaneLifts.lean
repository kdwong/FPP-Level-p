import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagDefiningRow
import AlgebraicFPP.SpinRealFrame

/-! The rotations of a row fixing all complementary axes. -/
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

theorem MatrixOn.unit (h : MatrixOn c b X) {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)} {i j : I} (hs : X D = skewUnit i j)
    (l : I) :
    infinitesimal c D (b l) = (if j = l then b i else 0) - (if i = l then b j else 0) := by
  rw [h,hs]
  simp only [skewUnit,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib]
  simp [Matrix.single_apply,ite_smul,ite_and]

theorem MatrixOn.vanishes (h : MatrixOn c b X) {D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)} (hs : X D = 0) :
    ∀ v, infinitesimal c D v = 0 := by
  have he : infinitesimal c D = 0 := by
    apply b.ext
    intro i
    rw [h,hs]
    simp
  simp [he]

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) W} {f : Basis J ℂ W}
    {Y : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → Matrix J J ℂ}
    (K : ABPTV.CompactRealization A)
local notation "ρ" => (pointRepresentation c).comp K.complexPoints
local notation "σ" => (pointRepresentation d).comp K.complexPoints

def PlanesOn (X : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → Matrix I I ℂ) (Y : (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) → Matrix J J ℂ) : Prop :=
  ∀ i j, i ≠ j → ∃ D : 𝔨,
    (CoordinateConjugation.complexification A).tangent D = D ∧
    X D = skewUnit i j ∧ Y D = 0

theorem lifted {L : Type} [Fintype L] [DecidableEq L] (p : L ↪ I)
    (h : MatrixOn c b X) (g : MatrixOn d f Y) (hp : PlanesOn X Y) :
    SectionSix.HasRotations (ρ) (fun l ↦ b (p l))
      (fun k ↦ (σ) k = 1 ∧ ∀ i : {i // i ∉ Set.range p}, (ρ) k (b i) = b i) := by
  apply rotations_fix c d K (fun l ↦ b (p l)) (fun i : {i // i ∉ Set.range p} ↦ b i)
  intro i j hij
  obtain ⟨D,hr,hx,hy⟩ := hp _ _ (p.injective.ne hij)
  refine ⟨D,hr,?_,?_,?_,?_,g.vanishes hy⟩
  · rw [h.unit hx]
    simp [hij.symm]
  · rw [h.unit hx]
    simp [hij]
  · intro l hli hlj
    rw [h.unit hx]
    simp [hli.symm,hlj.symm]
  intro t
  have hn (l : L) : p l ≠ t.val := fun e ↦ t.property ⟨l,e⟩
  rw [h.unit hx]
  simp [hn]

#print axioms lifted
end ClassicalFPP.OrdinaryGrading.RowRotation
