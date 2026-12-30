import SharedGK.Modules.Basic
import AlgebraicFPP.StarResidualKernel
import ClassicalFPP.SectionEightResidualCut
import AlgebraicFPP.StarInterval

/-! The actual product covering for a proper retained interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

variable [Nontrivial (Fin n)]

include ha in
/-- The actual retained Levi factor in the proper case. Its compact
realization, Cartan involution and compact weights are obtained by
restriction from the given pair. -/
theorem starResidualCover
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (L : Longest (S) d t) (hd : d < n) (hn : 2 ≤ d) :
    letI := (E)
    let T := C.chamber (Sites.shifted_strict hm hp)
    let Q := T.parabolic hD L hd
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    HasResidualCover C L (T.bottom hD L hd hK hP) := by
  letI : P.pairCoordinates.Presentation := ambientPresentation P ha
  let T := C.chamber (Sites.shifted_strict hm hp)
  let Q := T.parabolic hD L hd
  letI := restrictedPresentation Q (K.reductiveLevis hP Q)
  let U := T.bottom hD L hd hK hP
  let O := T.residualCut hD L hn hd
  refine residual_cover_of_kernel K hK hD L U O hn ?_
  intro i
  exact (L.in_retained _).mp (Set.mem_range_self i)

end ClassicalFPP.ABPTV
