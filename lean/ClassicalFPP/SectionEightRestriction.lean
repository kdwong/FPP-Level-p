import ClassicalFPP.SectionEightRealWeights
import ClassicalFPP.SectionEightCompactRho

/-! Restriction identifies the full roots with the roots of type D. -/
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
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

include C in
theorem root_lift (α : Q.C.h.root) :
    (T.root α).comp T.projectCompact = Q.C.rootSystem.root α := by
  ext H
  simp only [BottomLayerCartan.root,LinearMap.comp_apply,C.include_project T]

include C in
theorem root_injective : Function.Injective T.root := by
  intro α β h
  apply Q.C.rootSystem.root.injective
  rw [← C.root_lift T α,← C.root_lift T β,h]

theorem full_basis_restrict (i : Fin n) :
    (C.fullBasis T i).comp T.includeCompact = C.basis i := by
  ext H
  rw [LinearMap.comp_apply,C.fullBasis_include,C.basis_apply]

theorem restricted_range :
    Set.range T.root = compactRowCoordinateRoots (Fin 0) C.basis := by
  have hm (v : Module.Dual ℂ D.h) :
      v ∈ Set.range T.root ↔ v.comp T.projectCompact ∈ Set.range Q.C.rootSystem.root := by
    constructor
    · rintro ⟨α,rfl⟩
      exact ⟨α,(C.root_lift T α).symm⟩
    rintro ⟨α,hα⟩
    refine ⟨α,?_⟩
    ext H
    simp only [BottomLayerCartan.root,hα,LinearMap.comp_apply,C.project_include T]
  let L : Module.Dual ℂ D.h →ₗ[ℂ] Module.Dual ℂ Q.C.h := LinearMap.lcomp ℂ ℂ T.projectCompact
  have hi : Function.Injective L := by
    intro v w h
    ext H
    have he := LinearMap.congr_fun h (T.includeCompact H)
    change v (T.projectCompact _) = w (T.projectCompact _) at he
    rwa [C.project_include T] at he
  have he (i : Fin n) : C.fullBasis T i = L (C.basis i) := by
    ext Z
    rw [C.fullBasis_apply]
    exact (C.basis_apply i (T.projectCompact Z)).symm
  ext v
  rw [hm,C.full_root_range]
  change L v ∈ compactRowCoordinateRoots (Fin 0) (C.fullBasis T) ↔ _
  simp only [compactRowCoordinateRoots,Set.mem_setOf_eq,he,← map_sub,← map_add,← map_neg,
    hi.eq_iff,ne_eq,map_eq_zero_iff L hi]

include C in
theorem root_nonzero (α : Q.C.h.root) : T.root α ≠ 0 := by
  have h : T.root α ∈ Set.range T.root := ⟨α,rfl⟩
  rw [C.restricted_range T] at h
  exact h.1

include C in
theorem regular (α : Q.C.h.root) : (T.root α T.positiveElement).re ≠ 0 :=
  T.regular α (C.root_nonzero T α)

include C in
theorem positive (α : Q.C.h.root) :
    Q.C.rootBase.IsPos α ↔ 0 < (T.root α T.positiveElement).re :=
  T.positive_full α (C.root_nonzero T α)

theorem compact_order : StrictAnti fun i ↦ (C.basis i T.positiveElement).re := by
  intro i j hij
  obtain ⟨α,hα⟩ := C.compact_difference hij.ne
  have hp := (T.positive_compact α).mpr
  change 0 < ((α.val : Module.Dual ℂ D.h) D.positiveElement).re →
    0 < ((α.val : Module.Dual ℂ D.h) T.positiveElement).re at hp
  rw [hα,LinearMap.sub_apply,LinearMap.sub_apply,Complex.sub_re,Complex.sub_re,sub_pos,sub_pos,
    C.basis_apply i D.positiveElement,C.basis_apply j D.positiveElement] at hp
  exact hp (C.order hij)

end StarCoordinates
end ClassicalFPP.SectionEight
