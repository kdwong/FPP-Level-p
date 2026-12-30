import AlgebraicFPP.UnitaryTwoRowTensor
import AlgebraicFPP.UnitaryRowActions
import AlgebraicFPP.UnitaryTangentIntertwiner

/-! The compact tensor operator for a prescribed two-row extremal vector. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4150
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open RationalComodule Representations UnitarySection UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
local notation "k" => AlgebraicGroupLieAlgebra ℂ (B₀)
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)

/-- A two-row extremal vector of an ambient module gives a compact
intertwiner with that specified contraction on the dual highest line. -/
theorem compact_tensor_of_extremal (hc : C.HasStandardCompactTypes)
    (hp : 0 < p) (hq : 0 < q)
    {μ ν : UnitaryWeight p q} (hμ : μ.IsDominantIntegral) (hν : ν.IsDominantIntegral)
    (X : Representations.{0} P) [FiniteDimensional ℂ X.V] {w : X.V}
    (hw : RowExtremal (C.topAction X) μ.top ν.top w)
    (hw' : RowExtremal (C.bottomAction X) μ.bottom ν.bottom w) :
    let τ := F.compactType μ hμ
    let δ := F.compactType ν hν
    ∃ (b : δ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((Res).obj X) R.separates)
      (l : Module.Dual ℂ (Vᶜ τ)) (x : Vᶜ τ) (y : Vᶜ δ),
      l x = 1 ∧ HighestGrade.contract l (linearMap b y) = w ∧
      ∀ D (z : Fin (p+q) → ℂ), C.lie (P.inclusion D) = Matrix.diagonal z →
        ∀ v, l (typeLie τ D v) = (∑ j, μ.matrixEntry j * z j) * l v := by
  let τ := F.compactType μ hμ
  let δ := F.compactType ν hν
  obtain ⟨x,y,l,f,hl,hf,hd,hact⟩ := compact_two_row_tensor C.compact hp hq hμ hν
    (hc.1 μ hμ) (hc.1 ν hν) (C.topAction X) (C.bottomAction X) (C.rows_commute X) hw hw'
  have h (D : k) (v : Vᶜ δ) :
      f ((δ.tangentObject P).action ((K).inclusion D) v) =
        (tensorProduct (τ.tangentObject P) ((Res).obj X) R.separates).action
          ((K).inclusion D) (f v) := by
    rw [tangentObject_action,tangent_tensor_action,← C.rows_action_sum X D]
    exact hact D v
  obtain ⟨b,hb⟩ := C.lift_compact_tangent (T := δ.tangentObject P)
    (S := tensorProduct (τ.tangentObject P) ((Res).obj X) R.separates) f h
  refine ⟨b,l,x,y,hl,?_,?_⟩
  · rw [hb]
    exact hf
  intro D z hz
  exact hd D z ((C.inclusion D).symm.trans hz)

end UnitaryMatrixCoordinates

end ClassicalFPP
