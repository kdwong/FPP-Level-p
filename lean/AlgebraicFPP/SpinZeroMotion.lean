import ClassicalFPP.SectionSevenSelection
import AlgebraicFPP.OrthogonalHermitianZero

/-! The motion of a genuine spin module when the content grading vanishes. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSeven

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

local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD

open ClassicalFPP.SectionThree

variable {X : HC.{0} ρP.pair}

open private ClassicalFPP.SectionSeven.motion_at_zero from ClassicalFPP.SectionSevenSelection

/-- In the zero grading case the odd split condition follows from the
effect of the adjoint involution on the infinitesimal character. -/
theorem whole_motion_of_real_character
    {α : Weight a} {β : Weight b} (hα : Antitone α) (hβ : Antitone β)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (hz : ∀ i, contents α β ε δ i = 0) (hout : Λ.OutsideFPP)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hi : (ABPTV.inCoordinates ρP X).IsIrreducible) :
    let L := lines ((ε + δ) % 2) (contents α β ε δ) (fun i ↦ ((basis₁).repr Λ.val.val i).re)
    ∃ I, LineMotion L.d L.x I := by
  refine ClassicalFPP.SectionSeven.motion_at_zero Q.C (basis₁) ((ε + δ) % 2) (by omega)
    (contents α β ε δ) hz (signature_original_full_root_range P hθ D Q C hD he hd) Λ ?_ hout
  refine lines_split (v := fun i ↦ ((basis₁).repr Λ.val.val i).re) hα hβ he hd ?_
  intro he' hd'
  exact Exists.imp (fun i hv ↦ ⟨hz i, congrArg Complex.re hv⟩)
    (signature_hermitian_zero (X := X) hθ C hD he' hd' hi H hH Λ hχ Λ.val.val hχ)

end ClassicalFPP.SectionSeven
