import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenCoefficient
import ClassicalFPP.SectionFiveDualIrreducible
import AlgebraicFPP.PlaneCompactEigenline
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.RationalCompactGKModule

/-! The functional dual to the compact highest line generates the dual under the positive roots. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open Module ClassicalFPP.SectionSeven
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing


namespace SectionSeven

structure TopFunctional {L V : Type} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] (d : L →ₗ⁅ℂ⁆ End ℂ V)
    (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H : h) (μ : Dual ℂ h) (φ : Dual ℂ V) : Prop where
  weight : ∀ Y : h, ∀ x, φ (d Y x) = μ Y * φ x
  lower : ∀ Y : positiveRootSubalgebra h (-H), ∀ x, φ (d Y x) = 0
  generate : ∀ U : Submodule ℂ (Dual ℂ V), φ ∈ U →
    (∀ Y : positiveRootSubalgebra h H, ∀ f ∈ U, f.comp (d Y) ∈ U) → U = ⊤

end SectionSeven

namespace BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
set_option maxHeartbeats 590000

theorem compact_top_functional (δ : CompactType A₀) {μ : C.Weight}
    (hw : D.IsHighestWeight δ μ) :
    ∃ φ, φ ≠ 0 ∧ TopFunctional (P.compactRationalAction δ.action) D.h D.positiveElement μ φ := by
  obtain ⟨v,hv,hvH,hvN⟩ := hw
  let d := P.compactRationalAction δ.action
  let _ : LieRingModule P.k (Fin δ.dim → ℂ) := LieRingModule.compLieHom _ d
  let _ : LieModule ℂ P.k (Fin δ.dim → ℂ) := LieModule.compLieHom _ d
  let _ : LieModule.IsIrreducible ℂ P.k (Fin δ.dim → ℂ) :=
    P.compactType_lieIrreducible_of_connected C.ambientPoints (P.compactTypeGKModule C.ambientPoints δ)
      C.ambientConnected (P.compactTypeGKModule_irreducible C.ambientPoints δ)
  let H := D.positiveElement
  let n := positiveRootSubalgebra D.h (-H)
  let b := nonnegativeRootSubalgebra D.h H
  let α : {a : ℂ // 0 < a.re} → ℂ := Subtype.val
  have hα (i : {a : ℂ // 0 < a.re}) : 0 < (α i).re := i.property
  have hn : n.toSubmodule ≤
      ⨆ i : {a : ℂ // 0 < a.re}, (LieModule.toEnd ℂ P.k P.k (H : P.k)).eigenspace (-α i) := by
    change (positiveRootSubalgebra D.h (-H)).toSubmodule ≤ _
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup₂_le fun a ha x hx ↦ ?_
    let i : {a : ℂ // 0 < a.re} := ⟨-a H, by simpa only [map_neg] using ha⟩
    apply Submodule.mem_iSup_of_mem i
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : P.k), x⁆ = -(-a H) • x
    rw [neg_neg]
    exact C.compactRootSpace_lie_eq_smul a hx H
  have hreg (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hz
    let aw : LieModule.Weight ℂ D.h P.k := ⟨a, ha⟩
    have hanz : aw.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    exact D.regular ⟨aw, by simpa [LieSubalgebra.root] using hanz⟩ he
  have hb {z : Fin δ.dim → ℂ} {η : C.Weight}
      (hz : ∀ U : D.h, d (U : P.k) z = η U • z)
      (hzN : ∀ U : positiveRootSubalgebra D.h H, d (U : P.k) z = 0)
      (Y : P.k) (hY : Y ∈ b) : ∃ c : ℂ, ⁅Y, z⁆ = c • z := by
    have hs := nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h H hreg
    have hY' : Y ∈ b.toSubmodule := hY
    obtain ⟨X, hX, Z, hZ, hXZ⟩ := Submodule.mem_sup.mp (hs ▸ hY')
    refine ⟨η ⟨X, hX⟩, ?_⟩
    change d Y z = _
    rw [← hXZ, map_add, LinearMap.add_apply, hzN ⟨Z, hZ⟩, add_zero]
    exact hz ⟨X, hX⟩
  have hspan := negative_sup_nonnegative_rootSubalgebra_eq_top D.h H
  have hve : ⁅(H : P.k), v⁆ = μ H • v := hvH H
  have hnH (Y : D.h) (X : P.k) (hX : X ∈ n) : ⁅(Y : P.k),X⁆ ∈ n := by
    let N := ⨆ a : Module.Dual ℂ D.h, ⨆ (_ : 0 < (a (-H)).re),
      rootSpace D.h (a : D.h → ℂ)
    exact N.lie_mem (x := Y) hX
  have ht : TopVector b (H : P.k) (μ H) v := ⟨hv,hve,hb hvH hvN⟩
  have gr : Grading n b (H : P.k) := ⟨hspan,hn,hnH H⟩
  obtain ⟨f,hf,hf₀,_⟩ := gr.dual_vector ht
  have hnz : f ≠ 0 := by intro h; rw [h,LinearMap.zero_apply] at hf;exact zero_ne_one hf
  have hfg (Z : D.h) : f.comp (d Z) = (μ Z) • f := by
    apply annihilatingLinearMap_eq_of_complementary_eigenvector n b hspan v hv ht.line
    · intro X hX u
      change f ⁅(Z : P.k), ⁅X,u⁆⁆ = 0
      rw [leibniz_lie, map_add, hf₀ _ (hnH Z X hX), hf₀ _ hX, add_zero]
    · intro X hX u
      rw [LinearMap.smul_apply, hf₀ _ hX, smul_zero]
    change f (d Z v) = μ Z • f v
    rw [show d Z v = μ Z • v from hvH Z,map_smul]
  refine ⟨f,hnz,fun Y x ↦ LinearMap.congr_fun (hfg Y) x,fun Y ↦ hf₀ Y Y.property,?_⟩
  let := SectionFive.dual_lie_irreducible (k := ℂ) (g := P.k) (V := (Fin δ.dim → ℂ))
  let u := positiveRootSubalgebra D.h H
  let bm := nonnegativeRootSubalgebra D.h (-H)
  have hspan' : u.toSubmodule ⊔ bm.toSubmodule = ⊤ := by
    simpa only [neg_neg] using negative_sup_nonnegative_rootSubalgebra_eq_top D.h (-H)
  have hbm (Y : P.k) (hy : Y ∈ bm) : ∃ c : ℂ, ⁅Y, f⁆ = c • f := by
    have hr' (a : Module.Dual ℂ D.h) (ha : rootSpace D.h (a : D.h → ℂ) ≠ ⊥)
        (he : (a (-H)).re = 0) : a = 0 := hreg a ha (by simpa using he)
    have hy' : Y ∈ bm.toSubmodule := hy
    obtain ⟨Z,hZ,X,hX,rfl⟩ := Submodule.mem_sup.mp
      (nonnegative_rootSubalgebra_eq_cartan_sup_positive D.h (-H) hr' ▸ hy')
    refine ⟨-μ ⟨Z,hZ⟩,?_⟩
    apply LinearMap.ext
    intro v
    rw [Module.Dual.lie_apply,add_lie,map_add,hf₀ X hX,add_zero,LinearMap.smul_apply,neg_smul]
    exact congrArg Neg.neg (LinearMap.congr_fun (hfg ⟨Z,hZ⟩) v)
  intro U hu hU
  let W : LieSubmodule ℂ u (Dual ℂ (Fin δ.dim → ℂ)) :=
    { U with
      lie_mem := by
        intro Y x hx
        have he : ⁅Y,x⁆ = -(x.comp (d Y.val)) := by apply LinearMap.ext; intro v; rfl
        rw [he]
        exact U.neg_mem (hU Y _ hx) }
  have hle : (LieSubmodule.lieSpan ℂ u {f}).toSubmodule ≤ U :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (show f ∈ W from hu))
  rw [lieSpan_eq_top_of_complementary_eigenvector u bm hspan' f hnz hbm] at hle
  exact top_unique hle

#print axioms compact_top_functional
end BottomLayerCartan
end ClassicalFPP
