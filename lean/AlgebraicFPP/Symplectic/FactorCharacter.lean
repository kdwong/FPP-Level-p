import AlgebraicFPP.Symplectic.FactorTrace
import AlgebraicFPP.Symplectic.FibreTransposition
import ClassicalFPP.SectionFourParabolicProductCartanProjection
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner

/-! A change of the order of the roots in the first factor need
only fix the centre. The compact group need not preserve this order. -/

noncomputable section
open UniversalEnvelopingAlgebra Matrix LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
variable {A₁ B₁ : Type} {g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (Q₁ : ProperThetaStableParabolic P₁ B₁) [Q₁.ambientPair.Presentation]
variable {S : Type} [LieRing S] [LieAlgebra ℂ S]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- Restriction along an equivariant projection onto a module for the first
factor. The map on the Cartan may be computed after any automorphism
of that factor fixing the enveloping centre. -/
theorem factor_character
    (E : (Q₁.l × S) ≃ₗ⁅ℂ⁆ Q.l)
    (i : Q₁.C.h →ₗ⁅ℂ⁆ Q.C.h) (r : Q.C.h →ₗ⁅ℂ⁆ Q₁.C.h)
    (hi : (j).comp i = (E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)).comp
      (LieSubalgebra.inclusion Q₁.cartan_le_levi))
    (hr : (LieSubalgebra.inclusion Q₁.cartan_le_levi).comp r =
      ((LieHom.fst ℂ Q₁.l S).comp E.symm.toLieHom).comp (j))
    (hNi : ∀ x : Q₁.leviPositiveRootSubalgebra,
      E (x.val, 0) ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra,
      (E.symm x.val).1 ∈ Q₁.leviPositiveRootSubalgebra)
    (Z : Representations.{0} Q.leviPair) (ψ : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ)
    (M : Representations.{0} Q₁.leviPair) (T : Z.V →ₗ[ℂ] M.V) (hT : Function.Surjective T)
    (l : Q₁.l →ₗ⁅ℂ⁆ Q.l)
    (hLie : ∀ (x : Q₁.l) (v : Z.V), T (Z.action (l x) v) = M.action x (T v))
    (θ : Q₁.l ≃ₗ⁅ℂ⁆ Q₁.l) (hθ : Fibre.FixesCenter θ)
    (hE : E.toLieHom.comp (LieHom.inl ℂ Q₁.l S) = l.comp θ.toLieHom) :
    Q₁.HasLeviInfinitesimalCharacter M (ψ.comp i.toLinearMap) := by
  have hρ := rho_factor Q Q₁ E i hi hNi hNr
  obtain ⟨p, hp, hχ⟩ := hZ
  let j₁ := LieSubalgebra.inclusion Q₁.cartan_le_levi
  let F := parabolicProductFirstCenter Q E
  let q := (Umap r).comp (p.comp F)
  have hq := parabolicProductFactorCartanProjection_congruence_of_maps Q E j₁
    Q₁.leviPositiveRootSubalgebra r hr hNr p hp
  have hn : p.comp F = (Umap i).comp q :=
    leviCartanProjection_natural_of_maps Q j₁ Q₁.leviPositiveRootSubalgebra
      (E.toLieHom.comp (LieHom.inl ℂ Q₁.l S)) i hi hNi F
      (parabolicProductFirstCenter_coe Q E) q hq p hp
  have heval : (cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp (Umap i) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change cartanEnvelopingEvaluation (ψ + Q.rhoL) (Umap i (ι ℂ x)) =
      cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL) (ι ℂ x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
      cartanEnvelopingEvaluation_ι]
    change ψ (i x) + Q.rhoL (i x) = ψ (i x) + Q₁.rhoL x
    rw [hρ]
  have hmap : lift ℂ (Z.action.comp l) = (lift ℂ Z.action).comp (Umap l) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, lift_ι_apply]
  refine ⟨q, hq, ?_⟩
  intro z w
  obtain ⟨v,rfl⟩ := hT w
  have hz := hχ (F z) v
  change lift ℂ Z.action (F z).val v =
    (((cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp p).comp F) z • v at hz
  rw [parabolicProductFirstCenter_coe,hE,TauCeti.UniversalEnvelopingAlgebra.map_comp,
    AlgHom.comp_apply,hθ z] at hz
  have hχeq : ((cartanEnvelopingEvaluation (ψ + Q.rhoL)).comp p).comp F =
      (cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL)).comp q := by
    rw [AlgHom.comp_assoc, hn, ← AlgHom.comp_assoc, heval]
  change lift ℂ M.action z.val (T v) =
    ((cartanEnvelopingEvaluation (ψ.comp i.toLinearMap + Q₁.rhoL)).comp q) z • T v
  rw [← SectionThree.intertwines_enveloping_lift (Z.action.comp l) M.action T hLie,
    hmap,AlgHom.comp_apply,hz,map_smul,DFunLike.congr_fun hχeq z]

end ClassicalFPP.PolarRestriction
