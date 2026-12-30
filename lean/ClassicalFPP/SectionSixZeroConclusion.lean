import AlgebraicFPP.HCHermitianCriterion
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSixProposition64
import ClassicalFPP.SectionSixMatchedSpectrum
import ClassicalFPP.SectionSixWholeMoving
import ClassicalFPP.SectionSixOddHermitian

/-! Section 6 when all contents vanish. -/

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option Elab.async false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Module LieAlgebra ClassicalFPP.SectionThree
private theorem character_unique {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
    [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]
    {Y : HC.{0} ρP.pair} (hY : (ABPTV.inCoordinates ρP Y).IsIrreducible) (G : PositiveCartan (ℂ ⊗[ℝ] g))
    (x : Dual ℂ G.h) (Λ : G.DominantRealParameter)
    (hx : HasInfinitesimalCharacter Y.obj.lieAction (G.centralCharacter x))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction Λ.centralCharacter) :
    G.centralCharacter x = G.centralCharacter Λ.val.val := by
  let : Nontrivial Y.obj.V := hY.1
  obtain ⟨w, hw⟩ := exists_ne (0 : Y.obj.V)
  ext a
  exact smul_left_injective ℂ hw ((hx a w).symm.trans (hΛ a w))

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

variable {α : Weight a} {β : Weight b}
  {X : HC.{0} ρP.pair} {μ : CompactType A₀} (h23 : ABPTV.Theorem23Statement P)
  (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hα : Antitone α) (hβ : Antitone β)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (hX : (ABPTV.inCoordinates ρP X).IsIrreducible) (hlow : D.IsLowest (ABPTV.inCoordinates ρP X).coaction μ)
  (hμ : D.IsHighestWeight μ (integralRows (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) α β))
  (rule : OrthogonalVectorRule (signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD) ε δ)
  (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
  (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)

local notation "datum" => retainedDatum hβ hdim ν

include hε hδ hα hX hlow hμ rule hH hχ in
/-- When the retained group is the whole group, the Cartan may be
taken from any compatible auxiliary parabolic. No induction from that
parabolic is used. In odd split rank the fixed zero follows from
Hermiticity of the original module. -/
theorem zero_content_conclusion
    (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
    (hzero : ∀ i, integralContents α β ε δ i = 0)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x))
    (hpar : RetainedSpectrum α β ε δ (datum) (fun i ↦ ((basis₁).repr x i).re))
    (hord : ∀ I, (datum).Admissible I → ∃ T : (datum).Column I,
      T.Realization (basis₀) X μ h23 α β ε δ)
    (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP D X) := by
  let v : FullIndex a b ε δ → ℝ := fun i ↦ ((basis₁).repr x i).re
  obtain ⟨hd, hv, _⟩ := matched_spectrum hα hβ hε hδ hdim ν v hpar
  have hz : (datum).SplitZero := by
    apply split_zero_from_ambient hα hβ hε hδ hdim ν v hpar hzero
    intro he hd'
    obtain ⟨i, hi⟩ := signature_odd_hermitian_zero hθ C hD he hd' h24 hX H hH Λ hχ x hx
    exact ⟨i, congrArg Complex.re hi⟩
  have hr : Set.range Q.C.rootSystem.root =
      compactRowCoordinateRoots (Fin ((datum).d % 2)) (basis₁) := by
    rw [hd]
    exact signature_original_full_root_range P hθ D Q C hD hε hδ
  have he := character_unique (Y := X) hX Q.C x Λ hx hχ
  have hc : integralContents α β ε δ = fun _ ↦ 0 := funext hzero
  rw [hc] at hv
  obtain ⟨I, hI⟩ := whole_moving_lines Q.C (basis₁) (datum) hr hz Λ x he hv hout
  exact proposition64 (e := basis₀) (X := X) (h23 := h23) (R := datum)
    (signature_real_rows P hθ D hD) rule hα hβ hdim hμ hlow H hH hI
    (hord I hI)

end ClassicalFPP.SectionSix
