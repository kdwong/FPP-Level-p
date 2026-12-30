import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightPositiveChains
import ClassicalFPP.SectionEightTransfer
import AlgebraicFPP.Unitary

/-! Transfer of a unitary witness on the unfolded compact rows. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open CategoryTheory Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open ABPTV SectionFive RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {n : ℕ}
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {X : Langlands.HarishChandra.HC.{0} ρP.pair} {μ : CompactType A₀}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {d δ r : ℕ} {t ε : ℤ}

namespace PositiveChain
open StarCoordinates
local notation "S" => Sites.ofWeight m hm hp
variable {v : Fin n → ℝ} (T : PositiveChain (Sites.ofWeight m hm hp) d v) (C : StarCoordinates D n)

def changed (ε : UnitaryDirection) (i : Fin T.p) (j : Fin T.q) :=
  exteriorShift m (T.rows.top i) (T.rows.bottom j) (Rows.sign ε)

abbrev baseType : CompactType T.A :=
  T.F.compactType T.B.lowestWeight T.valid.2.2.2.2.2.2

/-- The lowest type and its shifted type in the selected Levi product.
The invariant form is arbitrary. The same spectator occurs in both
compact types in the product case. -/
def Placed (X : Langlands.HarishChandra.HC.{0} ρP.pair) (μ : CompactType A₀) : Prop :=
  SectionFive.CompactRealization T.F.conjugation ∧
    ∀ (ε : UnitaryDirection) (i : Fin T.p) (j : Fin T.q)
      (hu : (T.B.lowestWeight.shift ε i j).IsDominantIntegral),
      Antitone (T.changed ε i j) →
      T.baseType.Occurs (T.F.representation T.B).coaction →
      (T.F.compactType _ hu).Occurs (T.F.representation T.B).coaction →
      SectionSeven.SpinPosition D X μ (C.weight m) (C.weight (T.changed ε i j) - C.weight m)
        (ABPTV.theorem23 P) T.F.conjugation
        (T.F.representation T.B) T.baseType
        (T.F.compactType _ hu)

theorem signs
    {ε : UnitaryDirection} {i : Fin T.p} {j : Fin T.q}
    (hw : T.F.DirectionalWitness T.B T.H ε i j)
    (hu : (T.B.lowestWeight.shift ε i j).IsDominantIntegral) :
    ResidualSigns T.F.conjugation (T.F.representation T.B)
      T.baseType (T.F.compactType _ hu) := by
  obtain ⟨_,hocc,hp⟩ := T.normalized.2.2
  have ht := T.baseType.isotypic_nontrivial_of_occurs _ hocc
  obtain ⟨u,hu,hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.nontrivial_iff_ne_bot.mp ht)
  obtain ⟨_,w,hw,hn⟩ := hw.1
  exact ⟨T.H,⟨u,hu⟩,⟨w,hw⟩,mul_neg_of_pos_of_neg (hp u hu hu₀) hn⟩

/-- A negative unitary witness can fail to transfer only at one of the
two explicitly described positions in the original compact row. -/
theorem obstructed [Nontrivial (Fin n)] (L : Longest (S) d t)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (H : ABPTV.InvariantHermitianForm (P := P) ρP X) (hH : H.Nondegenerate)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction μ) (hμ : D.IsHighestWeight μ (C.weight m))
    (hpos : T.Placed C X μ)
    (hno : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X)) : T.Obstructed L := by
  intro ε i j hw
  by_cases h₁ : T.rows.blocked d (if ε = .plus then false else true) (lowerIndex T.B ε i j)
  · exact .inl h₁
  right
  by_contra h₂
  obtain ⟨pts,pos⟩ := hpos
  obtain ⟨hu,_⟩ := hw.1
  have ht : Antitone (T.changed ε i j) := T.rows.dominant L T.valid hu h₁ h₂
  obtain ⟨F,hF⟩ := T.signs hw hu
  apply hno
  exact covered_factor_indefinite (L := T.presentation) (unitaryObject (E := T.presentation) T.F T.B T.valid) H hH hlow
    (unitaryObject_simple (E := T.presentation) T.F T.B T.valid) pts (pos ε i j hu ht) F hF
    (fun {_} _ _ {_} _ Q ↦ C.compact_dominant Q ht)
    (C.exterior_neighbor hA hconn μ hm hμ (T.rows.distinct i j) (Rows.sign_cases ε) ht)

end PositiveChain
end ClassicalFPP.SectionEight
