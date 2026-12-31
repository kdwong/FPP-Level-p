import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectFlags
import AlgebraicFPP.PlaneGradedInduction

/-! Passage from two commuting ambient gradings to the relative parabolic. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


namespace IsFlag
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B} {M : GKCoordinates B V} [pM : M.Presentation]
    {N : NormalizedData P.pairCoordinates M} {H : ℂ ⊗[ℝ] g}


variable {C : Type} [CommRing C] [HopfAlgebra ℂ C] {Y : ℂ ⊗[ℝ] g}
    {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
    {L : GKCoordinates C (SRV.elementCentralizer Y)} [L.Presentation]
    {O : NormalizedData P.pairCoordinates L} {I : NormalizedData L M}
    (R : IsFlag P u H N) (S : IsFlag P v Y O) (T : FlagRefinement N O I)
    (e : I.parabolicData.parabolic = N.parabolicData.parabolic.comap
      (SRV.elementCentralizer Y).incl)
    (H₀ : SRV.elementCentralizer Y) (eh : H₀.val = H)

local notation "co" => (SRV.elementCentralizer Y).incl

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
include R S T e eh in
theorem relative (h : V ≤ SRV.elementCentralizer Y) :
    Graded I H₀ (LieSubalgebra.inclusion h) := by
  subst H
  refine ⟨fun _ _ hw ↦ Subtype.ext (congrArg (fun z : SRV.elementCentralizer Y ↦ z.val) hw),?_,?_,?_⟩
  · ext X
    have he : X ∈ SRV.elementCentralizer H₀ ↔ X.val ∈ V := by
      rw [R.centralizer]
      change ⁅H₀,X⁆ = 0 ↔ ⁅H₀.val,X.val⁆ = 0
      exact ⟨fun hx ↦ congrArg (fun z : SRV.elementCentralizer Y ↦ z.val) hx,fun h ↦ Subtype.ext h⟩
    rw [he]
    exact ⟨by rintro ⟨x,rfl⟩;exact x.property,
      fun hx ↦ ⟨⟨X.val,hx⟩,Subtype.ext rfl⟩⟩
  · rw [e,R.parabolic]
    ext X
    exact ⟨restrict_nonnegative H₀ X,map_nonnegative H₀ (co)⟩
  intro X
  have hx : X.val.val ∈ N.parabolicData.parabolic :=
    show X.val ∈ N.parabolicData.parabolic.comap (co) from e ▸ X.property
  let z : N.parabolicData.parabolic := ⟨X.val.val,hx⟩
  have hz := T.factors z X (Subtype.ext (S.fixed _ X.val.property))
  apply restrict_positive
  change X.val.val - (I.parabolicData.projection X).val ∈ _
  rw [←hz]
  exact R.difference z

#print axioms relative
end IsFlag
end ClassicalFPP.OrdinaryGrading
