import SharedGK.Modules.Basic
import AlgebraicFPP.StarCompactTriangular
import AlgebraicFPP.IntegrationByMinors
import ClassicalFPP.SectionEightAxisRestriction

noncomputable section
open CategoryTheory TauCeti.Comodule
open Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 410000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Representations SectionSix CompactWeightData Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
local notation "B" => ℂ ⊗[ℝ] A
local notation "K₀" => P.compactLiePair hA
local notation "𝔫" => positiveRootSubalgebra D.h D.positiveElement
local notation "Λ" => Module.Dual ℂ D.h

local notation "V₀" => Fin n → ℂ
local notation "e₀" => Pi.basisFun ℂ (Fin n)
local notation "opp" => opposite (n := n)

open ABPTV.InvariantDifferentials
open private ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at
  ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines
  from AlgebraicFPP.IntegrationByMinors

local notation "I₀" => Fin n ⊕ Fin n
local notation "j₀" => (⟨Sum.inl,Sum.inl_injective⟩ : Fin n ↪ (I₀))
local notation "f₀" => ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns (j₀)

private theorem upper_embedding_injective : Function.Injective (f₀) := by
  intro x y he
  funext i
  exact (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at (j₀) x i).symm.trans
    ((congrFun he _).trans (ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_at (j₀) y i))

theorem upper_equivariant (X : P.k) (v : V₀) :
    (f₀) ((C.upperBlock X).toLin' v) = C.axisRepresentation X.val ((f₀) v) := by
  apply ClassicalFPP.ABPTV.InvariantDifferentials.extendColumns_intertwines (j₀) (C.compact X).val _ v
  intro a ha b
  cases a with
  | inl i => exact (ha ⟨i,rfl⟩).elim
  | inr i =>
    exact (matrixTheta_eq_self_iff _ _).mp (C.compact_fixed X) _ _
      (by simp [side] : side (.inr i) ≠ side (.inl b))

/-- The compact action on the first maximal isotropic subspace. -/
def upperAction : P.k →ₗ⁅ℂ⁆ Module.End ℂ (V₀) where
  toFun X := (C.upperBlock X).toLin'
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro v
    apply upper_embedding_injective
    rw [LinearMap.add_apply,map_add,C.upper_equivariant,C.upper_equivariant,C.upper_equivariant]
    change C.axisRepresentation (X.val + Y.val) _ = _
    rw [map_add,LinearMap.add_apply]
  map_smul' := by
    intro r X
    apply LinearMap.ext
    intro v
    apply upper_embedding_injective
    change (f₀) ((C.upperBlock (r • X)).toLin' v) = (f₀) (r • (C.upperBlock X).toLin' v)
    rw [map_smul,C.upper_equivariant,C.upper_equivariant]
    change C.axisRepresentation (r • X.val) _ = _
    rw [map_smul,LinearMap.smul_apply]
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro v
    apply upper_embedding_injective
    let a := (C.upperBlock X).toLin'
    let b := (C.upperBlock Y).toLin'
    change (f₀) ((C.upperBlock ⁅X,Y⁆).toLin' v) = (f₀) (a (b v) - b (a v))
    dsimp only [a,b]
    rw [map_sub,C.upper_equivariant,C.upper_equivariant,C.upper_equivariant,
      C.upper_equivariant,C.upper_equivariant]
    change C.axisRepresentation ⁅X.val,Y.val⁆ _ = _
    rw [LieHom.map_lie]
    rfl

end ClassicalFPP.SectionEight.StarCoordinates
