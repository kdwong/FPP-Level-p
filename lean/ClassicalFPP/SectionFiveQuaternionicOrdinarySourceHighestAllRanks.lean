import ClassicalFPP.CompactTypeZeroHighest
import ClassicalFPP.SectionFiveQuaternionicOrdinarySourceHighest
import ClassicalFPP.SectionFiveQuaternionicProductConnected

/-! The original source highest-character dimension in every rank, including the empty line family. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- The ACTUAL inducing-torus character space of the ORIGINAL compact type
U=(0^(s+m)|lambda) has dimension one in every rank. -/
theorem quaternionicResidualOrdinarySourceHighestSpace_finrank_all_ranks
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    Module.finrank ℂ (quaternionicResidualOrdinarySourceWeightSpace s m δ (fun i ↦ (lam i : ℤ))) = 1 := by
  by_cases hs : s = 0
  · subst s
    have hw : originalQuaternionicRowWeight (0 + m) 0 (fun _ ↦ 0) lam = 0 := by
      simp [originalQuaternionicRowWeight, minusculeRowWeight]
    rw [hw] at hδ
    obtain ⟨e, he⟩ := (originalQuaternionicSymplecticCartanPair (0 + m) 0).compactType_zero_highest_trivial
      (quaternionicCompactProductAlgebraicPointsSeparate (0 + m) 0)
      (quaternionicCompactProductCoordinate_connected (0 + m) 0)
      (originalQuaternionicCompactWeightData (0 + m) 0) δ hδ
    have hp (p : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (0 + m) 0) →ₐ[ℂ] ℂ)
        (x : Fin δ.dim → ℂ) : atPoint p δ.action x = x := e.injective (he p x)
    have hspace : quaternionicResidualOrdinarySourceWeightSpace 0 m δ (fun i ↦ (lam i : ℤ)) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      apply (Submodule.mem_iInf _).mpr
      intro z
      apply (Submodule.mem_iInf _).mpr
      intro w
      apply Module.End.mem_eigenspace_iff.mpr
      simpa using hp _ x
    rw [hspace, finrank_top]
    simpa using e.finrank_eq
  · exact quaternionicResidualOrdinarySourceHighestSpace_finrank s m (Nat.pos_of_ne_zero hs) δ lam hδ

end ClassicalFPP.SectionFive
