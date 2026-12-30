import AlgebraicFPP.SpinOrdinaryFrame
import AlgebraicFPP.SpinPairedStabilizer
import AlgebraicFPP.SplitInductionGeometry

/-! Compact coordinates for the ordinary parabolic of a paired split element. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]
  (H : ℂ ⊗[ℝ] g₀) [(splitLevi P H).Presentation]
  (K : ABPTV.CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hreal : complexificationConjugation g₀ H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A} {ζ : Dual ℂ (ℂ ⊗[ℝ] g₀)}

local notation "N" => splitInduction P H K hP hreal hp
local notation "κ" => K.complexPoints

private local instance (n : ℕ) : Module.Finite ℂ (standardSpace (Fin n)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card (Fin n) / 2))).ExteriorAlgebra

theorem OrdinarySpinFrame.of_diagonal
    {V : Type} [AddCommGroup V] [Module ℂ V] (c₀ : RationalRepresentation A V)
    {F : CliffordAlgebra (form (Fin (c+d))) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin (c+d)))}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] Module.End ℂ (standardSpace (Fin c))}
    {ε δ : ℂ} (hε : ε * ε = 1) (hδ : δ * δ = 1) (Ω : SpinPairMap (c+d) c K.K)
    (q : IntertwiningMap ((adjointAt κ P.pairCoordinates).dual.comp Ω.p)
      (Ω.large.tprod Ω.small))
    (r : Representation.Equiv ((typeAt κ μ).dual.comp Ω.p) ((Ω.first F ε).tprod (Ω.second G δ)))
    (t : Representation.Equiv ((Representation.dual ((pointRepresentation c₀).comp κ)).comp Ω.p)
      ((Ω.first F (-ε)).tprod (Ω.small.tprod (Ω.second G δ))))
    (j : IntertwiningMap (Ω.large.tprod Ω.small)
      ((adjointAt κ P.pairCoordinates).comp Ω.p))
    (x : Fin c → ℂ) (hH : H = j (pairedElement (firstAxes c d) x))
    (hz : q ζ = ∑ i ∈ I, Pi.basisFun ℂ (Fin (c+d)) (firstAxes c d i) ⊗ₜ[ℂ]
      Pi.basisFun ℂ (Fin c) i) :
    OrdinarySpinFrame (N) κ d I ζ μ (fun ν ↦ ν.Occurs c₀) := by
  refine .mk c₀ hε hδ Ω q r t ?_ hz
  intro s
  rw [OrdinaryGrading.compact_coordinate]
  have hs := pairedSigns_stabilizer (Ω := Ω) P.pairCoordinates.adjoint κ j (firstAxes c d) x s
  rw [← hH] at hs
  exact hs

end ClassicalFPP.SectionSeven
