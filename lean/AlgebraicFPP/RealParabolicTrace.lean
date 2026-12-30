import ClassicalFPP.CartanCompactInvariantTrace
import ClassicalFPP.SplitAdjointParabolic
import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.Symplectic.CartanInductionTrace
import ClassicalFPP.PairHermitianDual

/-! Real split gradings, compact traces and the trace coordinates of an ordinary parabolic. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair
open CompactMultiplicity

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (H : ℂ ⊗[ℝ] g) (hr : complexificationConjugation g H = H)
local notation "G" => ℂ ⊗[ℝ] g
local notation "Q" => nonnegativeAdjointSubalgebra H
local notation "σ" => complexificationConjugation g

include hr in
theorem real_nonnegative (X : G) (h : X ∈ Q) : σ X ∈ Q := by
  change X ∈ (⨆ t : {t : ℝ // 0 ≤ t}, (ad ℂ (G) H).eigenspace (t.val : ℂ)) at h
  induction h using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact (Q).zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact (Q).add_mem hx hy
  | mem r X hx =>
    have he : ⁅H,X⁆ = (r.val:ℂ) • X := Module.End.mem_eigenspace_iff.mp hx
    change σ X ∈ (⨆ t : {t : ℝ // 0 ≤ t}, (ad ℂ (G) H).eigenspace (t.val : ℂ))
    apply Submodule.mem_iSup_of_mem r
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H,σ X⁆ = _
    have h₁ := congrArg (σ) he
    rwa [LieHom.map_lie,hr,complexificationConjugation_smul,Complex.conj_ofReal] at h₁

include hr in
theorem compact_parabolic_trace (X : Q) (hx : X.val ∈ P.k) :
    LinearMap.trace ℂ (Q) (ad ℂ (Q) X) = 0 :=
  P.compact_trace_zero_on_real_subspace (Q).toSubmodule (real_nonnegative H hr) X.val
    ((SectionSix.cartan_compact_iff_complexTheta_fixed P _).mp hx) (ad ℂ (Q) X) (fun _ ↦ rfl)

include hr in
theorem ordinary_trace_coordinates (Γ : PairConjugation P.pairCoordinates)
    (hΓ : ∀ X, Γ.lie X = σ X)
    (hs : (Q).toSubmodule ⊔ P.k.toSubmodule = ⊤) :
    Nonempty (TraceCoordinates P.pairCoordinates (Q)) := by
  have htr (X : G) : LinearMap.trace ℂ (G) (ad ℂ (G) X) = 0 :=
    trace_eq_zero_of_bilinForm_skew (killingForm ℂ (G))
      (IsKilling.killingForm_nondegenerate ℂ (G)) _ (LieModule.traceForm_apply_lie_apply' ℂ (G) (G) X)
  have hspan : (Q).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hs
    exact hs
  apply traceCoordinates_of_cartan P P.pairCoordinates (Q) hspan htr LieHom.id (fun _ _ h ↦ h)
  · intro X
    change X.val ∈ P.k
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact X.property
  intro X
  have hc : Γ.lie X.val ∈ P.pairCoordinates.inclusion.range := by
    obtain ⟨D,hD⟩ := X.property
    exact ⟨Γ.coordinate.tangent D,(Γ.inclusion D).symm.trans (congrArg Γ.lie hD)⟩
  rw [hΓ] at hc
  exact ⟨⟨_,hc⟩,rfl,real_nonnegative H hr X.val⟩

end ClassicalFPP.CartanPair
