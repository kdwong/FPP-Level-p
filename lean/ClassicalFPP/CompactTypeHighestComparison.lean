import ClassicalFPP.LeviCartanTriangular
import ClassicalFPP.RationalConnectedIntertwiners
import ClassicalFPP.RationalCompactGKModule

/-! Uniqueness of the rational compact type up to isomorphism,
for a connected compact group and the prescribed Cartan. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactWeightData

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ V : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  (D : CompactWeightData P)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hK : ∀ z : ℂ ⊗[ℝ] A₀, z * z = z → z = 0 ∨ z = 1)
  (hact : ∀ (a : Dual ℂ D.h) {x : P.k}, x ∈ rootSpace D.h (a : D.h → ℂ) →
    ∀ H : D.h, ⁅H.val,x⁆ = a H • x)
  {μ ν : CompactType A₀} {χ : Dual ℂ D.h}

local notation "A" => ℂ ⊗[ℝ] A₀

include hA hK hact in
theorem same_highest_equiv (hμ : D.IsHighestWeight μ χ) (hν : D.IsHighestWeight ν χ) :
    letI := μ.action
    letI := ν.action
    ∃ f : TauCeti.Comodule.Hom ℂ (A) (Fin μ.dim → ℂ) (Fin ν.dim → ℂ), Function.Bijective f := by
  let _ := μ.action
  let _ := ν.action
  let V₁ := Fin μ.dim → ℂ
  let V₂ := Fin ν.dim → ℂ
  let t := P.compactTangentEquiv
  let ι := t.symm.toLieHom
  have hi : Function.Injective ι := t.symm.injective
  have hq : D.h ≤ ι.range := fun Y _ ↦ t.symm.surjective Y
  have : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  let n := (positiveRootSubalgebra D.h (-D.positiveElement)).comap ι
  let b := (nonnegativeRootSubalgebra D.h D.positiveElement).comap ι
  have hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤ :=
    rootTriangular_comap_sup_eq_top D.h D.positiveElement ι hi hq
  have hn := negativeRoot_comap_le_eigenspaces D.h D.positiveElement ι hi hq
    (fun a _ hx ↦ hact a hx D.positiveElement)
    (t D.positiveElement) (t.symm_apply_apply _)
  obtain ⟨v,hv,hvc,hvp⟩ := hμ
  obtain ⟨w,hw,hwc,hwp⟩ := hν
  have hreg (a : Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a D.positiveElement).re = 0) : a = 0 := by
    by_contra hz
    let α : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hh ↦ hz (DFunLike.coe_injective hh)
    exact D.regular ⟨α, by simpa [LieSubalgebra.root] using hα⟩ he
  have hb : ∀ Y ∈ b, ∃ c : ℂ, lieAction V₁ Y v = c • v ∧ lieAction V₂ Y w = c • w := by
    intro Y hY
    have hy : ι Y ∈ (nonnegativeRootSubalgebra D.h D.positiveElement).toSubmodule := hY
    rw [nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h D.positiveElement hreg] at hy
    obtain ⟨Z, hZ, W, hW, he⟩ := Submodule.mem_sup.mp hy
    have he' : Y = t Z + t W := by
      rw [← map_add,he]
      exact (t.apply_symm_apply Y).symm
    let T : D.h := ⟨Z,hZ⟩
    have hv₁ : lieAction V₁ (t Z) v = χ T • v := hvc T
    have hw₁ : lieAction V₂ (t Z) w = χ T • w := hwc T
    have hv₂ : lieAction V₁ (t W) v = 0 := hvp ⟨W,hW⟩
    have hw₂ : lieAction V₂ (t W) w = 0 := hwp ⟨W,hW⟩
    refine ⟨χ T,?_,?_⟩
    · rw [he',map_add,LinearMap.add_apply,hv₁,hv₂,add_zero]
    rw [he',map_add,LinearMap.add_apply,hw₁,hw₂,add_zero]
  obtain ⟨e,_,he⟩ := exists_rationalEquiv_of_same_highestWeight hA hK
    μ.simple ν.simple n b hspan (t D.positiveElement)
    (fun a : {a : Dual ℂ D.h // 0 < (a D.positiveElement).re} ↦ a.1 D.positiveElement)
    (fun a ↦ a.property) hn (χ D.positiveElement) v w hv hw
    (hvc D.positiveElement) (hwc D.positiveElement) hb
  exact ⟨⟨e.toLinearMap,he⟩,e.bijective⟩

include hA hK hact in
theorem same_highest_isotypic [AddCommGroup V] [Module ℂ V]
    (hμ : D.IsHighestWeight μ χ) (hν : D.IsHighestWeight ν χ) (c : RationalRepresentation A₀ V) :
    μ.isotypic c ≤ ν.isotypic c := by
  let _ := μ.action
  let _ := ν.action
  let _ := c
  obtain ⟨f,hf⟩ := D.same_highest_equiv hA hK hact hν hμ
  refine iSup_le fun g z hz ↦ ?_
  obtain ⟨x,rfl⟩ := hz
  obtain ⟨y,rfl⟩ := hf.2 x
  exact le_iSup (fun u : TauCeti.Comodule.Hom ℂ (A) (Fin ν.dim → ℂ) V ↦
    LinearMap.range u.toLinearMap) (g.comp f) (show g (f y) ∈ LinearMap.range (g.comp f).toLinearMap
      from ⟨y,rfl⟩)

end ClassicalFPP.CompactWeightData
