import AlgebraicFPP.CoordinateVanishing
import AlgebraicFPP.OrthogonalZeroRanks
import AlgebraicFPP.IntegralBlockFactors

/-! The two integral gradings of the original Harish-Chandra module. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionThree IntegralDatum

variable {a b ε δ : ℕ} {A₀ g₀ B : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {C : BottomLayerCartan D Q}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {f : Basis (FullIndex a b ε δ) ℂ (Dual ℂ Q.C.h)}
  {α : Weight a} {β : Weight b} {X : HC.{0} ρP.pair} {μ : CompactType A₀}

local notation "Idx" => FullIndex a b ε δ

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))

namespace IntegralCartan

variable (F : IntegralCartan C e f α β)
    (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (Λ : Q.C.DominantRealParameter)

local notation "c" => integralContents α β ε δ
local notation "T" => ABPTV.theorem23 P

/-- The unitary block correspondence and the sign character of ordinary
induction. At zero grading the given infinitesimal character is used
directly. At nonzero grading it is read from the fine Levi of the
original module. -/
def BlockSeries (F : IntegralCartan C e f α β) (hβ : Antitone β)
    (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
    (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
    (hμ : D.IsHighestWeight μ (integralRows e α β))
    (Λ : Q.C.DominantRealParameter) : Prop :=
  if ∀ i, (c) i = 0 then
    let v := fun i ↦ (f.repr Λ.val.val i).re
    OrdinarySigns e X μ (T) hβ hdim v
  else
    ∃ (hdom : C.Dominant (fun _ ↦ True) (integralRows e α β + (2 : ℂ) • D.rho))
      (hg : ∀ i, (f i Q.grading).re = (c) i),
      let I := F.input hdom hg hX hlow hμ
      let ψ := C.fineParameter I (T)
      let v := fun i ↦ (f.repr ψ i).re
      PositiveBlockFactors e X μ (T) α β ε δ v ∧
      OrdinarySigns e X μ (T) hβ hdim v

include F hα hβ hε hδ hdim in
theorem compact_zero_at_selected (heven : EvenCoordinates C e f α β)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (I : ABPTV.BottomLayerInput C X) (hw : I.weight = integralRows e α β)
    (hg : ∀ i, (f i Q.grading).re = (c) i) :
    CompactZero α β ε δ (fun i ↦ (f.repr (C.fineParameter I (T)) i).re) := by
  intro he hd
  by_cases hε₀ : ε = 0
  · apply (heven hε₀ (by omega) hdim hd).fine_zero F hg I (T) hw
    have hδ₀ : δ = 0 := by omega
    subst ε
    subst δ
    obtain ⟨⟨i,hi⟩⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt
      (zero_ranks hα hβ hdim hd))
    exact ⟨.inl (.inl i),hi⟩
  have hn : ∀ i, 0 ≤ (c) i := by
    rintro ((i | i) | z)
    · exact le_max_left _ _
    · exact le_max_left _ _
    exact le_rfl
  exact C.fine_zero_grade I (T) F.stable f F.roots (F.odd (by omega) (by omega))
    (c) hn hg ⟨.inr (⟨0,by omega⟩,⟨0,by omega⟩),rfl⟩ H hH Λ hχ

include hα hε hδ in
theorem series_of_blocks (heven : EvenCoordinates C e f α β)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (h : F.BlockSeries hβ hdim hX hlow hμ Λ) :
    F.Series hβ hdim hX hlow hμ := by
  unfold BlockSeries at h
  unfold Series
  by_cases hz : ∀ i, (c) i = 0
  · rw [if_pos hz] at h
    let v := fun i ↦ (f.repr Λ.val.val i).re
    have hb : PositiveBlockFactors e X μ (T) α β ε δ v := by
      intro i hi
      exact (hi.ne' (hz i)).elim
    have hz₀ : CompactZero α β ε δ v := by
      intro he hd
      by_cases hε₀ : ε = 0
      · obtain ⟨i,hi⟩ := (heven hε₀ (by omega) hdim hd).1 hz (ABPTV.inCoordinates ρP X)
          μ hlow.1 hμ Λ.val.val hχ
        exact ⟨i,hz i,congrArg Complex.re hi⟩
      let : Nontrivial X.obj.V := hX.1
      obtain ⟨i,hi⟩ := F.odd (by omega) (by omega) Λ.val.val
        (hermitian_character_of_stableCartan C F.stable H hH Λ hχ Λ.val.val hχ)
      exact ⟨i,hz i,congrArg Complex.re hi⟩
    obtain ⟨ν,ho,hs⟩ := PositiveBlockFactors.ordinary hα hβ hε hδ hdim hb hz₀ h
    refine ⟨ν,ho,?_⟩
    rw [if_pos hz]
    exact ⟨Λ.val.val,hχ,hs⟩
  rw [if_neg hz] at h
  obtain ⟨hdom,hg,hb,hord⟩ := h
  let I := F.input hdom hg hX hlow hμ
  let v := fun i ↦ (f.repr (C.fineParameter I (T)) i).re
  have hz₀ : CompactZero α β ε δ v :=
    F.compact_zero_at_selected hα hβ hε hδ hdim Λ heven H hH hχ I rfl hg
  obtain ⟨ν,ho,hs⟩ := PositiveBlockFactors.ordinary hα hβ hε hδ hdim hb hz₀ hord
  refine ⟨ν,ho,?_⟩
  rw [if_neg hz]
  exact ⟨hdom,hg,hs,hb.chains⟩

end IntegralCartan
end ClassicalFPP.SectionSix
