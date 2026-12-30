import ClassicalFPP.CompactInclusionAction
import ClassicalFPP.SectionEightFullCharacter
import ClassicalFPP.SectionEightPlaneCommuting

/-! Action of each compact plane coroot on the character section. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionEight.Retains
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n r δ : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) n t) (C : StarCoordinates D n)
  [P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {μ : CompactType A} (hμ : D.IsHighestWeight μ (C.weight m))

include L hA hK hμ in
theorem character_coroot (M : Representations.{0} P.pairCoordinates)
    (hd : n = 2*r + δ) :
    letI := μ.action
    letI := M.coaction
    ∀ (j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) M.V)
      (v : Fin μ.dim → ℂ) (i : Fin r),
      M.action ((C.splitCoroot hd i : P.k) : ℂ ⊗[ℝ] g) (j v) =
        (2 * (((t:ℝ)/2 : ℝ):ℂ)) • j v := by
  letI := μ.action
  letI := M.coaction
  intro j v i
  have hw := L.active_plane_action C hA hK hμ (C.splitCoroot hd i)
    (C.planeCoroot_trace _ _) v
  rw [CartanPair.action_compact_intertwiner M μ.action (C.splitCoroot hd i) j v,hw]
  rw [show 2 * (((t:ℝ)/2 : ℝ):ℂ) = (t:ℂ) by push_cast; ring]
  exact j.toLinearMap.map_smul _ _

end ClassicalFPP.SectionEight.Retains
