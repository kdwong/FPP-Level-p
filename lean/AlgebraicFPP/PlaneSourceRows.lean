import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualRows
import AlgebraicFPP.PlaneDoubledWeight
import ClassicalFPP.SectionSevenEvaluation

/-! The compact row test follows from the inducing strings and one visible root. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

variable {r : ℕ} {l : Fin r → ℕ} {I : Finset (Fin r)} {j : Fin r}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {A K M L Y : Type} [Group K] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup Y] [Module ℂ Y]
  {α : Representation ℂ K A} {μ : Representation ℂ K M} {τ : Representation ℂ K Y}
  {c : TauCeti.Comodule ℂ B M} {d : TauCeti.Comodule ℂ B L}


/-- Restriction of a compact type to the plane stabilizer and the circle
strings of the inducing coefficient. There is no neighboring type in these data. -/
inductive StringRows (l : Fin r → ℕ) (rot : Fin r → Dual ℂ B)
    (c : TauCeti.Comodule ℂ B M) (d : TauCeti.Comodule ℂ B L) : Prop where
  | mk {D G R V X : Type} [Group G] [Fintype D]
      [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
      [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
      [AddCommGroup V] [Module ℂ V]
      (u : V) (U : EvenRow l u) (F : CliffordAlgebra (form D) →ₐ[ℂ] End ℂ X)
      (e : PairedAxes r D) (β : Representation ℂ G R) [IsIrreducible β]
      (dim : finrank ℂ R * 2 ^ r = finrank ℂ X)
      (torus : Fin r → End ℂ V) (eigen : U.HasTorus torus)
      (basis : V →ₗ[ℂ] X →ₗ[ℂ] M) (span : Function.Surjective (TensorProduct.lift basis))
      (T : PlaneFibre l u F e Complex.I β basis torus c d)
      (ht : ∀ i, T.rotation i = rot i) : StringRows l rot c d

theorem StringRows.rotated {rot : Fin r → Dual ℂ B} {ζ : Dual ℂ A}
    (T : StringRows l rot c d) {φ : Dual ℂ M}
    (weight : ∀ i v, φ (rowAction c (rot i) v) = ((2*(l i:ℤ):ℤ):ℂ) * φ v)
    (proj : j ∈ I → LeadingTerm.Projected α μ τ ζ φ) :
    RotatedRows l I j rot α μ τ ζ c d := by
  cases T with
  | mk u U F e β dim torus eigen basis span J ht =>
    exact .leading u U F e β dim torus eigen basis span J ht φ
      (fun i ↦ (ht i).symm ▸ weight i) proj

end ClassicalFPP.SectionSeven

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix TwoRows CompactPlane OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing


open LieAlgebra
variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (C : Cut α β) (E : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (N : NormalizedData P.pairCoordinates M)
  {μ : CompactType A}


variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  {Q : ProperThetaStableParabolic P B'} [Q.ambientPair.Presentation]
  (D₀ : BottomLayerCartan D Q) {K : Type} [Group K]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

include D₀ in
theorem rotated_of_visible {τ : CompactType A} {j : Fin (rank α β)}
    {ζ : Dual ℂ (ℂ ⊗[ℝ] g)} {I : Finset (Fin (rank α β))}
    (hμ : D.IsHighestWeight μ (C.initial E.dualBasis))
    (hτ : D.IsHighestWeight τ (C.raised E.dualBasis j)) (hn : D.IsNeighbor μ τ)
    (hv : j ∈ I → Visible D (E.dualBasis (.inl j)) ζ)
    {L : Type} [AddCommGroup L] [Module ℂ L] {d : TauCeti.Comodule ℂ B L}
    (u : Fin (rank α β) → AlgebraicGroupLieAlgebra ℂ B)
    (hu : ∀ i, N.parabolicData.ambientPair.inclusion (u i) = (2:ℂ) •
      (D.h.incl (pairedPlane C.fit E i)).val)
    (T : StringRows C.degree (fun i ↦ tangentFunctional B (u i)) (planeSource N μ) d) :
    RotatedRows C.degree I j (fun i ↦ tangentFunctional B (u i))
      (adjointAt κ P.pairCoordinates) (typeAt κ μ) (typeAt κ τ) ζ (planeSource N μ) d := by
  obtain ⟨φ,hne,hφ⟩ := D₀.compact_top_functional μ hμ
  have he : C.raised E.dualBasis j = C.initial E.dualBasis + E.dualBasis (.inl j) :=
    raised_spin_weight E.dualBasis (tailWeight α C.size) 0 j
  rw [he] at hτ
  exact T.rotated (fun i ↦ doubled_weight C E N hφ i (u i) (hu i))
    (fun hj ↦ from_root κ (hv hj) hφ hτ hn)

#print axioms rotated_of_visible
end ClassicalFPP.SectionSeven.LeadingTerm
