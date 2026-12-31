import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedSubgroup
import AlgebraicFPP.PlaneRowsAction
import AlgebraicFPP.PlaneSpecialGroup
import AlgebraicFPP.GeneratedTorus

/-! Recovery of the special orthogonal factor from its paired tangents. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q (Fin n × Bool))

open RationalComodule PlaneRotation CompactFactor ABPTV
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (J → ℂ))
local notation "A₁" => ℂ ⊗[ℝ] A₀
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ (A₁)


open SectionSeven.Axes
local notation "ι" => Fin n × Bool
local notation "T₀" => DiagonalLaurentCoordinate (Fin n)

variable {B₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
    [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B₀)]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B₀))]
local notation "B₁" => ℂ ⊗[ℝ] B₀

theorem special_factor (π : (A₁) →ₐc[ℂ] (B₁))
    (hb : AlgebraicPointsSeparate (B₁)) (hc : ∀ x : B₁, x*x=x → x=0 ∨ x=1)
    (hr : IsLinearlyReductive.{0} (B₁))
    (hi : Function.Injective (deriv c)) (hπ : Function.Injective (coordinateTangentMap π))
    (hm : ∀ D, coordinateTangentMap π D ∈ P.paired c)
    (ho : ∀ Y : Matrix (ι) (ι) ℂ, Yᵀ = -Y → ∃ D, deriv c (coordinateTangentMap π D) = P.spread Y)
    (r : (B₁) →ₐc[ℂ] T₀)
    (ht : ∀ i, deriv c (coordinateTangentMap (r.comp π) (diagonalLaurentTangent i)) =
      P.spread (Complex.I • skewUnit (i,true) (i,false))) :
    ∃ a : TauCeti.Comodule ℂ (B₁) ((ι) → ℂ), Special a ∧
      (∀ D, deriv c (coordinateTangentMap π D) = P.spread (deriv a D)) ∧
      ∀ p, array c (pointPullback π p) = P.along (array a p) := by
  let d := corestrictRationalComodule π.toCoalgHom c
  have hx (D) : ∃ M, deriv d D = P.spread M := by
    obtain ⟨M,_,he⟩ := hm D
    exact ⟨M,(deriv_pull c π D).trans he⟩
  obtain ⟨a,ha,he⟩ := P.restricted_action d hb hc hx
  have ht' (D) : deriv c (coordinateTangentMap π D) = P.spread (deriv a D) :=
    (deriv_pull c π D).symm.trans (ha D)
  refine ⟨a,?_,ht',fun p ↦ (array_pull c π p).symm.trans (he p)⟩
  apply special a hb hc hr _ _ r
  · intro i
    apply P.spread_faithful
    rw [←ht',←ht,coordinateTangentMap_comp,LieHom.comp_apply]
  · intro D E h
    apply hπ
    apply hi
    rw [ht',ht',h]
  · intro Y
    constructor
    · rintro ⟨D,rfl⟩
      obtain ⟨M,hM,e⟩ := hm D
      rw [P.spread_faithful ((ht' D).symm.trans e),hM]
    intro hY
    obtain ⟨D,hD⟩ := ho Y hY
    exact ⟨D,P.spread_faithful ((ht' D).symm.trans hD)⟩

#print axioms special_factor
end PairedFrame
end ClassicalFPP.OrdinaryGrading
