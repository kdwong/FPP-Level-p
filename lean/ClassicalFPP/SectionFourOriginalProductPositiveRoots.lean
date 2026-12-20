import ClassicalFPP.SectionFourOriginalProductCartanLie
import ClassicalFPP.SectionFourParabolicPositiveFactorProjection
import ClassicalFPP.SectionFourParabolicProductCartanProjection
import ClassicalFPP.SectionFourCoarseContentParabolic

/-! Positive-root and Cartan-projection compatibility for the actual original Levi product. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n p q : ℕ} (s : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "s₁" => s ∘ e.symm ∘ Sum.inl
local notation "s₂" => s ∘ e.symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie n s
local notation "L₁" => originalRotationLeviLie p (s₁)
local notation "L₂" => originalRotationLeviLie q (s₂)
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n s)
local notation "j₁" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi p (s₁))
local notation "r₁" => originalFullCartanRestrictionLie (fun i : Fin p ↦ e.symm (.inl i))
variable (habs : ∀ (i : Fin p) (k : Fin q),
  |s (e.symm (.inl i))| ≠ |s (e.symm (.inr k))|)
local notation "f₁" => (contentLeviProductLieEquiv s e habs).toLieHom.comp (LieHom.inl ℂ (L₁) (L₂))
local notation "pr₁" => (LieHom.fst ℂ (L₁) (L₂)).comp (contentLeviProductLieEquiv s e habs).symm.toLieHom

/-- Projection to the first actual Levi factor commutes with the original full Cartan. -/
theorem originalLeviProductFirstProjection_cartan
    (H : originalNativeFullCartan n) (x : L) :
    ((f₁).comp (pr₁)) ⁅(j) H, x⁆ = ⁅(j) H, ((f₁).comp (pr₁)) x⁆ := by
  apply (contentLeviProductLieEquiv s e habs).symm.injective
  change (contentLeviProductLieEquiv s e habs).symm ((contentLeviProductLieEquiv s e habs) (((contentLeviProductLieEquiv s e habs).symm ⁅(j) H, x⁆).1, 0)) =
    (contentLeviProductLieEquiv s e habs).symm ⁅(j) H, (contentLeviProductLieEquiv s e habs) (((contentLeviProductLieEquiv s e habs).symm x).1, 0)⁆
  rw [LieEquiv.symm_apply_apply, LieEquiv.map_lie,
    LieEquiv.map_lie, contentLeviProductLieEquiv_cartan,
    LieEquiv.symm_apply_apply]
  change (⁅_, _⁆, 0) = (⁅_, _⁆, ⁅_, (0 : L₂)⁆)
  rw [lie_zero]

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hs : s ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n s)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ s hs hadapt

/-- The positive system on the first actual factor is the restriction
of the original positive system. -/
def originalProductFirstPositiveRootSubalgebra : LieSubalgebra ℂ (L₁) :=
  (positiveRootSubalgebra (originalNativeFullCartan n)
    (originalLowestPositiveCartan n μ hμ).positiveElement).comap
      ((originalRotationLeviLie n s).incl.comp (f₁))

/-- The first actual factor inclusion preserves its restricted positive system. -/
theorem originalProductFirstPositive_inclusion
    (x : originalProductFirstPositiveRootSubalgebra s e habs μ hμ) :
    (f₁) x.val ∈ (Q).leviPositiveRootSubalgebra := x.property

/-- The first actual factor projection preserves the original positive system. -/
theorem originalProductFirstPositive_projection (x : (Q).leviPositiveRootSubalgebra) :
    (pr₁) x.val ∈ originalProductFirstPositiveRootSubalgebra s e habs μ hμ := by
  exact leviPositiveRootSubalgebra_preserved_by_cartan_map (Q)
    (((f₁).comp (pr₁)).toLinearMap)
    (originalLeviProductFirstProjection_cartan s e habs) x

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "J" => Submodule.span ℂ {u : U (Q).l |
  ∃ (x : (Q).leviPositiveRootSubalgebra) (v : U (Q).l), u = ι ℂ (x : (Q).l) * v}
local notation "h₁" => (originalNativeFullCartan p).ofLe
  (originalFullCartan_le_gradedLevi p (s₁))
local notation "θ₁" => LieSubalgebra.equivOfLe
  (originalFullCartan_le_gradedLevi p (s₁))

/-- The actual original Cartan projection commutes with restriction
to the first actual factor center, without a root-containment assumption. -/
theorem originalProductFirstCartanProjection_natural
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (Q).C.h)
    (hπ : ∀ z, z.val - Umap (LieSubalgebra.inclusion (Q).cartan_le_levi) (π z) ∈ (J)) :
    π.comp (parabolicProductFirstCenter (Q) (contentLeviProductLieEquiv s e habs)) =
      (Umap ((originalProductFirstCartanInclusion e).comp (θ₁).symm.toLieHom)).comp
        (parabolicProductFactorCartanProjection (Q) (contentLeviProductLieEquiv s e habs)
          (h₁) ((θ₁).toLieHom.comp (r₁)) π) := by
  exact parabolicProductFactorCartanProjection_natural (Q) (contentLeviProductLieEquiv s e habs)
    (h₁)
    (originalProductFirstPositiveRootSubalgebra s e habs μ hμ)
    ((originalProductFirstCartanInclusion e).comp (θ₁).symm.toLieHom)
    ((θ₁).toLieHom.comp (r₁))
    (by
      apply LieHom.ext
      intro H
      have hbase := DFunLike.congr_fun (originalProductFirstCartanInclusion_square s e habs)
        ((θ₁).symm H)
      have he : (j₁) ((θ₁).symm H) = H.val :=
        congrArg Subtype.val ((θ₁).apply_symm_apply H)
      change (j) (originalProductFirstCartanInclusion e ((θ₁).symm H)) =
        (contentLeviProductLieEquiv s e habs) (H.val, 0)
      change (j) (originalProductFirstCartanInclusion e ((θ₁).symm H)) =
        (contentLeviProductLieEquiv s e habs) ((j₁) ((θ₁).symm H), 0) at hbase
      rwa [he] at hbase)
    (by
      apply LieHom.ext
      intro H
      change (j₁) ((r₁) H) = ((contentLeviProductLieEquiv s e habs).symm ((j) H)).1
      exact DFunLike.congr_fun (originalProductFirstCartanProjection_square s e habs) H)
    (originalProductFirstPositive_inclusion s e habs μ hμ hs hadapt)
    (originalProductFirstPositive_projection s e habs μ hμ hs hadapt) π hπ

#check originalLeviProductFirstProjection_cartan
#check originalProductFirstPositiveRootSubalgebra
#check originalProductFirstPositive_inclusion
#check originalProductFirstPositive_projection
#check originalProductFirstCartanProjection_natural

end ClassicalFPP.SectionFour
