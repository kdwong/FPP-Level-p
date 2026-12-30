import AlgebraicFPP.UnitarySingleDirection
import ClassicalFPP.SectionThreeUnitaryGaps

/-! The first-level inequalities for a rectangle and an inward parallelogram. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)

/-- The rectangular assertion (U2) of Theorem 3.1. Both signs are
obtained on the same irreducible representation and the same form. -/
theorem rectangular_directions_of_standard (std : C.IsStandard) :
    F.RectangularDirectionsStatement := by
  intro d k H ℓ h hd h₁ hk _ _ hpos gap lo hi
  have hb : (d.block k).topSize = (d.block k).bottomSize := by
    have h' := (hd.1 k).2.1
    rw [hk] at h'
    exact h'
  have hx : d.ParallelogramExponents k := .inl (d.interior_exponents hd gap lo hi)
  obtain ⟨hp,hq⟩ := single_sizes hd h₁ k hb
  have hzero : (d.block k).orientationOffset = 0 := by
    simp [UnitaryBlock.orientationOffset,hk]
  constructor
  · refine ⟨⟨0,hp⟩,⟨q-1,by omega⟩,?_⟩
    apply single_direction std hd h₁ k hb hx .plus (a := 1/2) (by norm_num) le_rfl
      (by rw [hzero]; norm_num) H hpos
    exact ⟨fun i hi ↦ False.elim (by change i.val < 0 at hi; omega),
      fun j hj ↦ False.elim (by change q-1 < j.val at hj; omega)⟩
  refine ⟨⟨p-1,by omega⟩,⟨0,hq⟩,?_⟩
  apply single_direction std hd h₁ k hb hx .minus (a := 1/2) (by norm_num) le_rfl
    (by rw [hzero]; norm_num) H hpos
  exact ⟨fun i hi ↦ False.elim (by change p-1 < i.val at hi; omega),
    fun j hj ↦ False.elim (by change j.val < 0 at hj; omega)⟩

/-- The inward assertions (i) and (ii) of Theorem 3.2. -/
theorem parallelogram_inward_of_standard (std : C.IsStandard) :
    F.ParallelogramInwardStatement := by
  intro d k H hd h₁ hk _ _ hpos hx
  have hb := UnitaryDeterminant.balanced d k hd (.inl hk)
  obtain ⟨hp,hq⟩ := single_sizes hd h₁ k hb
  refine ⟨⟨p-1,by omega⟩,⟨0,hq⟩,by change p-1+1 = p; omega,rfl,?_⟩
  apply single_direction std hd h₁ k hb hx .minus (a := 0) le_rfl (by norm_num)
    (by norm_num [UnitaryBlock.orientationOffset,hk,sourceSign]) H hpos
  exact ⟨fun i hi ↦ False.elim (by change p-1 < i.val at hi; omega),
    fun j hj ↦ False.elim (by change j.val < 0 at hj; omega)⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
