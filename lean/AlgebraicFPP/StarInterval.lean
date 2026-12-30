import SharedGK.Modules.Basic
import AlgebraicFPP.FineSelectedSignatures
import AlgebraicFPP.Symplectic.SelectedParameter
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SectionEightIntervalDominance
import ClassicalFPP.SectionEightIntervalShift
import ClassicalFPP.SectionEightBottom

/-! The selected inducing representation for the interval parabolic of
Section 8, with the parameter fixed by induction in stages. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 275000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix ABPTV RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP
variable [(T.parabolic hD L hd).ambientPair.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A} (hX : Simple X)
  (hl : D.IsLowestJoint R X.obj.toJointRepresentation μ)
  (hw : D.IsHighestWeight μ (C.weight m))

/-- The grading and compatibility required in Theorem 2.3 follow from
the order of the shifted sites. -/
def input : BottomLayerInput (Uᵢ) X :=
  C.intervalInput (Uᵢ) L ((simple_iff_irreducible R X).mp hX)
    ((D.lowest_joint_iff (R := R) (inCoordinates (P := P.pairCoordinates) R X) μ).mp hl)
    hw (T.dominant hD L hd hK hP) (T.compact_grading_apply hD L hd hK hP)

local notation "Iᵢ" => T.input hD L hd hK hP hX hl hw

/-- The parameter refers to the common fine Cartan, while the compact
type belongs to the selected constituent at the interval grading. -/
def selected : CorrespondingLeviDatum (Uᵢ) X (C.weight m)
    (realCoordinateWeightMap C.basis (S).signedContent) :=
  (Uᵢ).selectedAtFineParameter (Iᵢ) (ABPTV.theorem23 P)

local notation "Zᵢ" => T.selected hD L hd hK hP hX hl hw
local notation "ψᵢ" => (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P)

theorem selected_lowest (k : Fin d) :
    C.basis.repr (Zᵢ).lowestWeight (L.index k) = (t : ℂ) / 2 :=
  T.residual_lowest hD L hd hK hP (Zᵢ).weight_shift k

theorem selected_coordinate (k : Fin d) :
    (C.foldedBasis (Uᵢ)).repr (ψᵢ) (L.index k) =
      (C.fullBasis (Uᵢ)).repr (Zᵢ).parameter (L.index k) :=
  T.residual_parameter hD L hd hK hP (ψᵢ) k

theorem selected_hermitian : (Zᵢ).HermiticityPreserved :=
  (Uᵢ).selected_fine_hermitian (Iᵢ) (ABPTV.theorem23 P)

theorem selected_signatures : (Zᵢ).HasBottomLayerSignatures :=
  (Uᵢ).selected_fine_signatures (Iᵢ) (ABPTV.theorem23 P)

end ClassicalFPP.SectionEight.DiagonalChamber
