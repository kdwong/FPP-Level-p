import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.SectionEightFullRoots
import ClassicalFPP.RowCut

/-! Reality of the grading for a cut in a compact Cartan. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)

/-- When the full Cartan is compact, reality on the roots characterizes
the imaginary part of its real compact form. -/
theorem imaginary_of_real_roots
    (hT : ∀ Z, T.includeCompact (T.projectCompact Z) = Z)
    (H : Q.C.h) (hH : ∀ α, (Q.C.rootSystem.root α H).im = 0) :
    ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) := by
  let f : T.Weight →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((LinearMap.applyₗ (T.projectCompact H)).restrictScalars ℝ)
  obtain ⟨a,_,ha⟩ := T.exists_realWeight_representing f
  obtain ⟨Z,⟨Y,hY⟩,hZ⟩ := T.exists_projectedParameter_grading a
  have he : T.includeCompact Z = H := by
    apply (Module.evalEquiv ℂ Q.C.h).injective
    apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := Q.C.rootSystem))
    intro α
    change α.1 (T.includeCompact Z) = Q.C.rootSystem.root α H
    rw [hZ,D.symmetric.eq a (T.root α),ha _ (T.isRealWeight_root α)]
    change (((Q.C.rootSystem.root α (T.includeCompact (T.projectCompact H))).re : ℝ) : ℂ) = _
    rw [hT]
    exact Complex.ext rfl (hH α).symm
  exact ⟨Y,by rw [← he,T.include_eq,hY]⟩

/-- A cut with any prescribed threshold has an imaginary compact grading. -/
theorem equal_rank_cut {I E : Type} [Fintype I] [DecidableEq I]
    (hT : ∀ Z, T.includeCompact (T.projectCompact Z) = Z)
    (e : Module.Basis I ℂ (Module.Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (c : I → ℝ) (t : ℝ) :
    ∃ H : Q.C.h, (∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) ∧
      ∀ i, e i H = if t ≤ c i then 1 else 0 := by
  let f : Module.Dual ℂ Q.C.h →ₗ[ℂ] ℂ := e.constr ℂ (fun i ↦ if t ≤ c i then 1 else 0)
  let H := (Module.evalEquiv ℂ Q.C.h).symm f
  have cut (i : I) : e i H = if t ≤ c i then 1 else 0 := by
    rw [show e i H = f (e i) from Module.apply_evalEquiv_symm_apply ℂ Q.C.h _ _]
    simp only [f, Module.Basis.constr_basis]
  exact ⟨H,imaginary_of_real_roots T hT H (orthogonal_cut_real Q.C.rootSystem e he cut),cut⟩

namespace StarCoordinates
variable (C : StarCoordinates D n)

theorem cut (c : Fin n → ℝ) (t : ℝ) :
    ∃ H : Q.C.h, (∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) ∧
      ∀ i, C.foldedBasis T i H = if t ≤ c i then 1 else 0 :=
  equal_rank_cut T (C.include_project T) _ (C.folded_root_range T) c t

end StarCoordinates
end ClassicalFPP.SectionEight
