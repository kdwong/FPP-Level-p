import SharedGK.Modules.Basic
import AlgebraicFPP.CartanFactorRoots
import ClassicalFPP.AdaptedPositiveCartan

/-! Restriction of a Cartan to a direct summand of a Levi algebra. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CartanFactor

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  (e : (L × S) ≃ₗ⁅ℂ⁆ Q.l)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- Projection of the ambient Cartan to a direct factor of the Levi. -/
def firstMap : Q.C.h →ₗ⁅ℂ⁆ L :=
  (LieHom.fst ℂ L S).comp (e.symm.toLieHom.comp (j))

/-- The inclusion of the same factor in the full Lie algebra. -/
def firstInclusion : L →ₗ⁅ℂ⁆ (𝔤) :=
  Q.l.incl.comp (e.toLieHom.comp (LieHom.inl ℂ L S))

local notation "p₁" => firstMap e
local notation "i₁" => firstInclusion e

theorem first_lie (H : Q.C.h) (x : L) :
    ⁅H.val,(i₁) x⁆ = (i₁) ⁅(p₁) H,x⁆ := by
  have h : ⁅(j) H,e (x,0)⁆ = e (⁅(p₁) H,x⁆,0) := by
    apply e.symm.injective
    change e.symm ⁅(j) H,e (x,0)⁆ = e.symm (e (⁅(p₁) H,x⁆,0))
    rw [LieEquiv.map_lie,e.symm_apply_apply,e.symm_apply_apply]
    exact Prod.ext rfl (lie_zero _)
  exact congrArg Subtype.val h

theorem first_in_cartan (x : L) (hx : x ∈ (p₁).range) :
    (i₁) x ∈ Q.C.h := by
  obtain ⟨Y,rfl⟩ := ((p₁).mem_range x).mp hx
  suffices (i₁) ((p₁) Y) ∈ Q.C.h.normalizer by
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at this
  apply (Q.C.h.mem_normalizer_iff' _).mpr
  intro X hX
  let H : Q.C.h := ⟨X,hX⟩
  change ⁅H.val,(i₁) ((p₁) Y)⁆ ∈ Q.C.h
  rw [first_lie,← LieHom.map_lie,LieModule.IsTrivial.trivial H Y,map_zero,map_zero]
  exact Q.C.h.zero_mem

theorem first_cartan : (p₁).range.IsCartanSubalgebra := by
  refine ⟨(p₁).isNilpotent_range,le_antisymm ?_ (p₁).range.le_normalizer⟩
  intro x hx
  have h : (i₁) x ∈ Q.C.h.normalizer := by
    apply (Q.C.h.mem_normalizer_iff' _).mpr
    intro Y hY
    let H : Q.C.h := ⟨Y,hY⟩
    change ⁅H.val,(i₁) x⁆ ∈ Q.C.h
    rw [first_lie]
    exact first_in_cartan e _ (((p₁).range.mem_normalizer_iff' x).mp hx _ ((p₁).mem_range_self H))
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at h
  refine ((p₁).mem_range _).mpr ⟨⟨_,h⟩,?_⟩
  change (e.symm (e (x,0))).1 = x
  rw [e.symm_apply_apply]

/-- The Cartan of a reductive Levi projects to a Cartan of each
semisimple direct factor. Both restriction maps preserve the splitting. -/
theorem exists_first : ∃ T : PositiveCartan L, Nonempty (CartanFactor Q T e) := by
  letI := first_cartan e
  obtain ⟨Y,hY⟩ := exists_regular_real_evaluation (p₁).range
  let T : PositiveCartan L := ⟨(p₁).range,Y,hY⟩
  let f : T.h →ₗ⁅ℂ⁆ Q.C.h :=
    { toFun := fun Z ↦ ⟨(i₁) Z.val,first_in_cartan e Z.val Z.property⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (i₁) X.val Y.val)
      map_smul' := fun c X ↦ Subtype.ext (map_smul (i₁) c X.val)
      map_lie' := by
        intro X Y
        exact Subtype.ext (LieHom.map_lie (i₁) X.val Y.val) }
  refine ⟨T,⟨⟨f,(p₁).rangeRestrict,?_,?_⟩⟩⟩
  · intro X
    exact Subtype.ext rfl
  intro H
  rfl

end ClassicalFPP.CartanFactor
