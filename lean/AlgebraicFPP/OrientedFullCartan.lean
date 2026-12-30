import AlgebraicFPP.OrthogonalPlaneSigns
import ClassicalFPP.SectionSixSignedRootCoordinates
import ClassicalFPP.SectionSixCutGrading

/-! Extension of the orientations of the compact planes to the
full Cartan. The extra coordinate in odd–odd signature stays fixed. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2500
set_option maxHeartbeats 350000

namespace ClassicalFPP.SectionSix

namespace PlaneSigns

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
  {H E : Type} [AddCommGroup H] [Module ℂ H]
  (e : Basis ((Fin a ⊕ Fin b) ⊕ E) ℂ (Dual ℂ H))

def fullUnits : (Fin a ⊕ Fin b) ⊕ E → ℂˣ := Sum.elim s.units (fun _ ↦ 1)

def fullBasis : Basis ((Fin a ⊕ Fin b) ⊕ E) ℂ (Dual ℂ H) := e.unitsSMul s.fullUnits

theorem full_apply (i) (Y : H) : s.fullBasis e i Y = s.fullUnits i • e i Y := by
  rw [fullBasis, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def, LinearMap.smul_apply]

theorem full_repr (χ : Dual ℂ H) (i) :
    (s.fullBasis e).repr χ i = (s.fullUnits i)⁻¹ • e.repr χ i :=
  Basis.repr_unitsSMul _ _ _ _

theorem full_roots (Z : Type) :
    compactRowCoordinateRoots Z (s.fullBasis e) = compactRowCoordinateRoots Z e := by
  let d : (Fin a ⊕ Fin b) ⊕ E → Bool :=
    Sum.elim (Sum.elim s.top.flip s.bottom.flip) (fun _ ↦ false)
  have he : ⇑(s.fullBasis e) = fun i ↦ if d i then -e i else e i := by
    funext i
    rw [fullBasis, Basis.unitsSMul_apply]
    rcases i with (i|j)|z
    · cases hi : s.top.flip i <;> simp [d, fullUnits, units, RowSigns.unit, hi, Units.smul_def]
    · cases hj : s.bottom.flip j <;> simp [d, fullUnits, units, RowSigns.unit, hj, Units.smul_def]
    simp [d,fullUnits]
  rw [he,compactRowCoordinateRoots_signed]

theorem full_restrict {W : Type} [AddCommGroup W] [Module ℂ W]
    (f : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ W)) (ι : W →ₗ[ℂ] H)
    (i : Fin a ⊕ Fin b) (h : (e (.inl i)).comp ι = f i) (Y : W) :
    s.fullBasis e (.inl i) (ι Y) = s.basis f i Y := by
  rw [s.full_apply, ← LinearMap.comp_apply, h, s.apply]
  rfl

theorem full_extra {W : Type} [AddCommGroup W] [Module ℂ W] (ι : W →ₗ[ℂ] H)
    (z : E) (h : (e (.inr z)).comp ι = 0) (Y : W) :
    s.fullBasis e (.inr z) (ι Y) = 0 := by
  rw [s.full_apply, ← LinearMap.comp_apply,h,LinearMap.zero_apply,smul_zero]

theorem full_zero {χ : Dual ℂ H} {i} (h : e.repr χ i = 0) : (s.fullBasis e).repr χ i = 0 := by
  rw [s.full_repr,h,smul_zero]

theorem real_indicator (i : Fin a ⊕ Fin b) (x : ℝ) :
    ∃ y : ℝ, s.units i • (y : ℂ) = (x : ℂ) := by
  cases i with
  | inl i =>
    cases hi : s.top.flip i
    · exact ⟨x,by simp [units,RowSigns.unit,hi]⟩
    exact ⟨-x,by simp [units,RowSigns.unit,hi,Units.smul_def]⟩
  | inr j =>
    cases hj : s.bottom.flip j
    · exact ⟨x,by simp [units,RowSigns.unit,hj]⟩
    exact ⟨-x,by simp [units,RowSigns.unit,hj,Units.smul_def]⟩

end PlaneSigns


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B V : Type} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD


variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "𝔤₀" => SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => (Fin a ⊕ Fin b) ⊕ Fin ε × Fin δ

theorem oriented_full_roots (hε : ε ≤ 1) (hδ : δ ≤ 1) :
    Set.range Q.C.rootSystem.root = compactRowCoordinateRoots (Fin ((ε + δ) % 2)) (e₁) := by
  rw [s.full_roots]
  exact signature_original_full_root_range P hθ D Q C hD hε hδ

theorem oriented_grading (c : J → ℝ) (hz : ∀ z, c (.inr z) = 0)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = c (.inl i)) :
    ∀ i, ((e₁) i Q.grading).re = c i := by
  rw [← C.grading_eq]
  rintro (i|z)
  · exact (congrArg Complex.re (s.full_restrict (basis₁) (basis₀) C.includeCompact i
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD i) C.compactGrading)).trans (hg i)
  exact (congrArg Complex.re (s.full_extra (basis₁) C.includeCompact z
    (signature_full_dualBasis_restrict_unpaired (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D Q C hD z) C.compactGrading)).trans (hz z).symm

theorem oriented_cut (c : J → ℝ) (hz : ∀ z, c (.inr z) = 0)
    (t : ℝ) (ht : 0 < t) :
    ∃ H : Q.C.h, (∃ Y : P.kReal, (H : ℂ ⊗[ℝ] 𝔤₀) = Complex.I ⊗ₜ[ℝ] (Y : 𝔤₀)) ∧
      ∀ i, (e₁) i H = if t ≤ c i then 1 else 0 := by
  choose f hf using fun i ↦ s.real_indicator i (if t ≤ c (.inl i) then 1 else 0)
  let T := (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD).symm
    (fun i ↦ (f i : ℂ))
  refine ⟨C.includeCompact T,
    ⟨⟨_, signatureRotation_mem_kReal (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ f⟩,
      (C.include_eq T).trans (signature_compact_real_coordinates_ambient
        (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D hD f)⟩, ?_⟩
  rintro (i|z)
  · rw [s.full_apply, ← LinearMap.comp_apply,signature_full_dualBasis_restrict_plane,
      signatureChosenCompactDualBasis_apply]
    change s.units i • (signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
      P D hθ hD T i) = _
    simpa only [T,LinearEquiv.apply_symm_apply,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero] using hf i
  rw [s.full_apply,← LinearMap.comp_apply,signature_full_dualBasis_restrict_unpaired,
    hz,if_neg ht.not_ge]
  simp

end ClassicalFPP.SectionSix
