import ClassicalFPP.SectionSevenConstituent
import ClassicalFPP.SectionSevenFullRow

/-! The weights of the defining tensor on either compact row. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀


open ClassicalFPP.SectionSix
variable {a ε : ℕ}

abbrev RowSpace (ε a : ℕ) := CompactRowIndex (Fin ε) (Fin a) → ℂ

/-- The compact torus acts by the signed coordinates and, in
odd dimension, the zero weight on the unpaired line. -/
def DefiningRow (w : Fin a → Dual ℂ D.h) (c : RationalRepresentation A₀ (RowSpace ε a)) : Prop :=
  ∀ (Y : D.h) x i, P.compactRationalAction c Y x i =
    compactRowCartanWeight (fun k ↦ w k Y) i * x i

include C in
theorem defining_constituent {w : Fin a → Dual ℂ D.h}
    {c : RationalRepresentation A₀ (RowSpace ε a)} (h : DefiningRow w c)
    (hμ : D.IsHighestWeight μ χ) (hν : ν.Occurs (compactTensor c μ)) :
    ∃ s : CompactRowIndex (Fin ε) (Fin a),
      D.IsHighestWeight ν (χ + compactRowCartanWeight w s) := by
  let b := (Pi.basisFun ℂ (CompactRowIndex (Fin ε) (Fin a))).dualBasis
  let ω := fun i : CompactRowIndex (Fin ε) (Fin a) ↦ -compactRowCartanWeight w i
  have hb (i) (Y : D.h) (x : RowSpace ε a) :
      -b i (P.compactRationalAction c Y x) = ω i Y * b i x := by
    have hv (z : RowSpace ε a) : b i z = z i := by simp [b]
    rw [hv,hv,h]
    rcases i with i | i | i <;> simp [ω,compactRowCartanWeight]
  obtain ⟨ψ,hψ⟩ := D.exists_highestWeight ν
  obtain ⟨s,hs⟩ := compact_constituent C c b ω hb hμ hν hψ
  change ψ + -compactRowCartanWeight w s = χ at hs
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at hs
  exact ⟨s,hs ▸ hψ⟩

end ClassicalFPP.SectionSeven
