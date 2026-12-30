import ClassicalFPP.SectionEightFullCharacter
import ClassicalFPP.SectionEightDeterminantAction
import AlgebraicFPP.CompactLineCharacter

/-! The character of the full interval, with the differential of the half integral determinant. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains
open SectionSix RationalComodule ABPTV

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) n t) (C : StarCoordinates D n)
  [R : P.pairCoordinates.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {μ : CompactType A} (hμ : D.IsHighestWeight μ (C.weight m))
local notation "A₁" => ℂ ⊗[ℝ] A

include L hA hK hμ

theorem determinant_character :
    ∃ (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (A₁)),
      (∀ (p : (A₁) →ₐ[ℂ] ℂ) v, b (atPoint p μ.action v) = p (η:A₁) * b v) ∧
      (∀ D, C.determinantTrace ((t:ℂ)/2) (P.inclusion D) = tangentFunctional (A₁) D (η:A₁)) := by
  have hd : Module.finrank ℂ (Fin μ.dim → ℂ) = Module.finrank ℂ ℂ := by
    simpa using L.character_dimension C hA hK hμ
  let b := LinearEquiv.ofFinrankEq _ _ hd
  obtain ⟨η,hη,he⟩ := exists_compact_line_character hA μ.action b
  refine ⟨b,η,hη,?_⟩
  intro d
  letI := μ.action
  have h := C.determinant_action ((t:ℂ)/2) (P.compactRationalAction μ.action)
    (L.diagonal_action C hA hK hμ) (P.compactTangentEquiv.symm d) (b.symm 1)
  change RationalComodule.lieAction (B := A₁) (Fin μ.dim → ℂ)
    (P.compactTangentEquiv (P.compactTangentEquiv.symm d)) _ = _ at h
  have hi := P.compactTangentEquiv_inclusion (P.compactTangentEquiv.symm d)
  rw [LieEquiv.apply_symm_apply] at hi h
  rw [he,h,← hi,map_smul,b.apply_symm_apply,smul_eq_mul,mul_one]

end ClassicalFPP.SectionEight.Retains
