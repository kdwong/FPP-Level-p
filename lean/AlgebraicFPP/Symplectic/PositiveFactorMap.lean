import ClassicalFPP.SectionFourParabolicPositiveFactorProjection

/-! Preservation of positive subalgebras for a map between different Levi factors. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "𝔫" => positiveRootSubalgebra (h) Q.C.positiveElement

private theorem positive_evaluation {χ : Module.Dual ℂ (h)} {x : G}
    (hx : x ≠ 0) (hxr : x ∈ rootSpace (h) χ) (hxp : x ∈ (𝔫)) :
    0 < (χ Q.C.positiveElement).re := by
  by_contra hn
  let F : Module.Dual ℂ (h) → LieSubmodule ℂ (h) G := fun α ↦ rootSpace (h) α
  let S : Set (Module.Dual ℂ (h)) := {α | 0 < (α Q.C.positiveElement).re}
  have hi : iSupIndep F :=
    (iSupIndep_genWeightSpace (M := G) (L := h) (R := ℂ)).comp
      (fun α β he ↦ DFunLike.coe_injective he)
  have hd : Disjoint (F χ).toSubmodule (⨆ α ∈ S, F α).toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr
      (hi.disjoint_biSup (x := χ) (y := S) (show χ ∉ S from hn))
  exact hx (Submodule.disjoint_def.mp hd x hxr hxp)

/-- A submodule containing every positive Cartan eigenvector in the
Levi contains the full positive subalgebra of the Levi. -/
theorem positive_span (R : Submodule ℂ Q.l)
    (hr : ∀ (χ : Module.Dual ℂ (h)) (y : Q.l),
      (∀ H, ⁅(j) H,y⁆ = χ H • y) → 0 < (χ Q.C.positiveElement).re → y ∈ R)
    (x : Q.leviPositiveRootSubalgebra) : x.val ∈ R := by
  letI : LieRingModule (h) Q.l := LieRingModule.compLieHom Q.l (j)
  letI : LieModule ℂ (h) Q.l := LieModule.compLieHom Q.l (j)
  let I : Q.l →ₗ⁅ℂ,h⁆ G :=
    { toLinearMap := Q.l.incl.toLinearMap
      map_lie' := fun {_ _} ↦ rfl }
  let S : LieSubmodule ℂ (h) Q.l :=
    (⨆ χ : Module.Dual ℂ (h), ⨆ (_ : 0 < (χ Q.C.positiveElement).re),
      rootSpace (h) χ).comap I
  have hle : S.toSubmodule ≤ R := by
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := S)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ y hy ↦ ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      exact R.zero_mem
    have hir : I y ∈ rootSpace (h) χ :=
      (map_genWeightSpace_le I) (LieSubmodule.mem_map_of_mem hy.2)
    have hp := positive_evaluation Q (χ := χ.toLinear)
      (fun he ↦ hy0 (Subtype.ext he)) hir hy.1
    exact hr χ.toLinear y
      (fun H ↦ Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hir H)) hp
  exact hle (show x.val ∈ S from x.property)

theorem positive_eigenvector (χ : Module.Dual ℂ (h)) (x : Q.l)
    (hx : ∀ H, ⁅(j) H,x⁆ = χ H • x)
    (hp : 0 < (χ Q.C.positiveElement).re) : x ∈ Q.leviPositiveRootSubalgebra := by
  have hr : x.val ∈ rootSpace (h) χ := by
    apply weightSpace_le_genWeightSpace
    rw [mem_weightSpace]
    intro H
    exact congrArg Subtype.val (hx H)
  exact LieSubmodule.mem_iSup_of_mem χ (LieSubmodule.mem_iSup_of_mem hp hr)

variable {A₁ B₁ : Type} {g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} (Q₁ : ProperThetaStableParabolic P₁ B₁)

local notation "j₁" => LieSubalgebra.inclusion Q₁.cartan_le_levi

/-- Cartan equivariance and positivity of every nonzero image of a
positive weight vector suffice for the positive-root compatibility. -/
theorem map_positive (f : Q.l →ₗ⁅ℂ⁆ Q₁.l) (r : Q₁.C.h →ₗ⁅ℂ⁆ (h))
    (he : ∀ H x, ⁅(j₁) H,f x⁆ = f ⁅(j) (r H),x⁆)
    (hp : ∀ (χ : Module.Dual ℂ (h)) (x : Q.l), f x ≠ 0 →
      (∀ H, ⁅(j) H,x⁆ = χ H • x) → 0 < (χ Q.C.positiveElement).re →
        0 < (χ (r Q₁.C.positiveElement)).re)
    (x : Q.leviPositiveRootSubalgebra) : f x.val ∈ Q₁.leviPositiveRootSubalgebra := by
  refine positive_span Q (Q₁.leviPositiveRootSubalgebra.toSubmodule.comap f.toLinearMap)
    ?_ x
  intro χ y hy hχ
  change f y ∈ Q₁.leviPositiveRootSubalgebra
  by_cases hz : f y = 0
  · rw [hz]
    exact Q₁.leviPositiveRootSubalgebra.zero_mem
  refine positive_eigenvector Q₁ (χ.comp r.toLinearMap) _ ?_ (hp χ y hz hy hχ)
  intro H
  change ⁅(j₁) H,f y⁆ = χ (r H) • f y
  rw [he,hy,map_smul]

end ClassicalFPP.PolarRestriction
