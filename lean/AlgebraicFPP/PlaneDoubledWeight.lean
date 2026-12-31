import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBothEntries
import AlgebraicFPP.PlaneTopFunctional
import AlgebraicFPP.PlaneRotationDifferential
import AlgebraicFPP.PlaneCompactFrobenius

/-! Doubled rotation weights of the leading compact coefficient. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
open ClassicalFPP.RationalComodule TauCeti.Comodule
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000

namespace ClassicalFPP.SectionSeven.LeadingTerm
open SectionSix TwoRows CompactPlane OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing


variable {a b : ℕ} {α : Weight a} {β : Weight b}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  (C : Cut α β) (E : Basis (Fin (rank α β) ⊕ Fin (zeroLength β)) ℂ D.h)
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (N : NormalizedData P.pairCoordinates M)
  {μ : CompactType A}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem doubled_value (i : Fin (rank α β)) :
    C.initial E.dualBasis ((2:ℂ) • pairedPlane C.fit E i) = ((2*(C.degree i:ℤ):ℤ):ℂ) := by
  rw [map_smul,smul_eq_mul,pairedPlane,map_add,mul_add,
    (C.initial_entries E).1,(C.initial_entries E).2]
  simp [topValue,highestRow]

theorem doubled_weight {φ : Dual ℂ (Fin μ.dim → ℂ)}
    (hφ : TopFunctional (P.compactRationalAction μ.action) D.h D.positiveElement
      (C.initial E.dualBasis) φ)
    (i : Fin (rank α β)) (u : AlgebraicGroupLieAlgebra ℂ B)
    (hu : N.parabolicData.ambientPair.inclusion u = (2 : ℂ) •
      (D.h.incl (pairedPlane C.fit E i)).val) (v : Fin μ.dim → ℂ) :
    φ (rowAction (planeSource N μ) (tangentFunctional B u) v) =
      ((2*(C.degree i:ℤ):ℤ):ℂ) * φ v := by
  let X := (2 : ℂ) • pairedPlane C.fit E i
  have he : N.parabolicData.compact.tangent u = P.compactTangentEquiv (D.h.incl X) := by
    apply P.injective_inclusion
    rw [P.compactTangentEquiv_inclusion]
    exact (DFunLike.congr_fun N.parabolicData.compact.inclusion_eq.symm u).trans hu
  have hc : rowAction (planeSource N μ) (tangentFunctional B u) v =
      P.compactRationalAction μ.action (D.h.incl X) v := by
    refine (corestrict_coactComponent N.parabolicData.compact.coordinate.toCoalgHom μ.action
      (tangentFunctional B u) v).trans ?_
    rw [N.parabolicData.compact.tangent_eq,he]
    rfl
  rw [hc,← doubled_value C E i]
  exact hφ.weight X v

#print axioms doubled_weight
end ClassicalFPP.SectionSeven.LeadingTerm
