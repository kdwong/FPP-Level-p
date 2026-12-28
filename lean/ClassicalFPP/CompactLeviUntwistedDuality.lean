import ClassicalFPP.CompactLeviRelativeHomologyDuality
import ClassicalFPP.CompactLeviDeterminantUntwist
import ClassicalFPP.CompactRelativeCoefficientFunctor
import ClassicalFPP.CompactRelativeDualityNaturality

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

local notation "H" => Q.compactLeviTangent hC
local notation "Pm" => Q.compactLieAtLeviGroup hC
local notation "Qm" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hQ" => Q.compactLeviTangentPair_full hC hB
local notation "tr" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral (H) (Pm) (Qm)
  hP hi hB hinc hder hQ (CompactHecke.localUnit D hD (Singleton.singleton i₀))
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) P.trace_ad_k

local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)
local notation "topDegree" => Module.finrank ℂ (W)
local notation "C" => compactPairRelativeCoefficientFunctor (H) (Pm) (Qm) hP hi hB

/-- The dual determinant line admits a linear identification with the scalar field. -/
theorem compactLeviDeterminantLine_nonempty_scalarEquiv :
    Nonempty (Module.Dual ℂ (⋀[ℂ]^(topDegree) (W)) ≃ₗ[ℂ] ℂ) := by
  let _ : FiniteDimensional ℂ (⋀[ℂ]^(topDegree) (W)) :=
    Module.Finite.of_basis ((Module.finBasis ℂ (W)).exteriorPower (topDegree))
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]

set_option maxHeartbeats 600000 in
/-- Middle-degree compact relative duality without a determinant coefficient,
using a scalar identification of the dual determinant line. -/
def compactLeviRelativeHomologyIsoCohomologyUntwisted
    (Y : Representations.{u} (Pm))
    (ε : Module.Dual ℂ (⋀[ℂ]^(topDegree) (W)) ≃ₗ[ℂ] ℂ) :
    (compactPairRelativeChainComplex (H) (Pm) (Qm) hP hi hB Y).homology Q.degree ≅
      (relativePairCochainComplex (H) (Pm) (Qm) hP hi hB hinc hder Y hQ).homology Q.degree :=
  HomologicalComplex.homologyMapIso
    ((C).mapIso (Q.compactLeviDeterminantUntwist hC hB (tr) Y ε)).symm Q.degree ≪≫
      Q.compactLeviRelativeHomologyIsoCohomology hC hB D hD i₀ h₀ Y

set_option maxHeartbeats 750000 in
/-- Untwisting the compact dual determinant commutes with morphisms of coefficients. -/
theorem compactLeviDeterminantUntwist_hom_naturality
    (htrace : ∀ x : (H), LinearMap.trace ℂ (W) (quotientAdjointLieHom (H) x) = 0)
    {X Y : Representations.{u} (Pm)} (f : X ⟶ Y)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ) :
    compactRelativeDeterminantMap (H) (Pm) (Qm) hP hi hB hinc hder htrace f ≫
      (Q.compactLeviDeterminantUntwist hC hB htrace Y ε).hom =
        (Q.compactLeviDeterminantUntwist hC hB htrace X ε).hom ≫ f := by
  apply Representations.hom_ext
  apply TensorProduct.ext'
  intro ω v
  rw [Representations.linearMap_comp, Representations.linearMap_comp]
  change
    Representations.linearMap (Q.compactLeviDeterminantUntwist hC hB htrace Y ε).hom
      (ω ⊗ₜ[ℂ] Representations.linearMap f v) =
    Representations.linearMap f
      (Representations.linearMap (Q.compactLeviDeterminantUntwist hC hB htrace X ε).hom (ω ⊗ₜ[ℂ] v))
  have hu := Q.compactLeviDeterminantUntwist_hom_tmul hC hB htrace X ε ω v
  exact (Q.compactLeviDeterminantUntwist_hom_tmul hC hB htrace Y ε ω
    (Representations.linearMap f v)).trans
      ((congrArg (Representations.linearMap f) hu).trans
        ((Representations.linearMap f).map_smul (ε ω) v)).symm

local notation "J" => Q.compactLeviRelativeHomologyIsoCohomology hC hB D hD i₀ h₀
local notation "I" => Q.compactLeviRelativeHomologyIsoCohomologyUntwisted hC hB D hD i₀ h₀
local notation "F" => relativePairCoefficientCochainMap (H) (Pm) (Qm) hP hi hB hinc hder hQ
local notation "G" =>
  (C) ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) Q.degree

set_option maxHeartbeats 1400000 in
/-- The inverse untwisted compact relative duality is natural in the coefficient
module for a fixed scalar identification of the determinant line. -/
theorem compactLeviUntwistedDuality_inv_naturality {X Y : Representations.{u} (Pm)} (f : X ⟶ Y)
    (ε : Module.Dual ℂ (⋀[ℂ]^(topDegree) (W)) ≃ₗ[ℂ] ℂ) :
    (I X ε).inv ≫ (G).map f =
      HomologicalComplex.homologyMap ((F) f) Q.degree ≫ (I Y ε).inv := by
  let t := compactRelativeDeterminantMap (H) (Pm) (Qm) hP hi hB hinc hder (tr) f
  let uX := (Q.compactLeviDeterminantUntwist hC hB (tr) X ε).hom
  let uY := (Q.compactLeviDeterminantUntwist hC hB (tr) Y ε).hom
  have hdeg : Q.degree + Q.degree = topDegree := by
    rw [Q.finrank_compactLeviTangentQuotient hC, two_mul]
  have hJ : (J X).inv ≫ (G).map t =
      HomologicalComplex.homologyMap ((F) f) Q.degree ≫ (J Y).inv :=
    compactRelativeHomologyIsoCohomology_inv_naturality (H) (Pm) (Qm)
      hP hi hB hinc hder hQ D hD i₀ h₀ f P.trace_ad_k hdeg
  have hU : (G).map t ≫ (G).map uY = (G).map uX ≫ (G).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (G).map (Q.compactLeviDeterminantUntwist_hom_naturality hC hB (tr) f ε)
  change ((J X).inv ≫ (G).map uX) ≫ (G).map f =
    HomologicalComplex.homologyMap ((F) f) Q.degree ≫ (J Y).inv ≫ (G).map uY
  calc
    _ = (J X).inv ≫ ((G).map uX ≫ (G).map f) := Category.assoc _ _ _
    _ = (J X).inv ≫ ((G).map t ≫ (G).map uY) := congrArg ((J X).inv ≫ ·) hU.symm
    _ = ((J X).inv ≫ (G).map t) ≫ (G).map uY := (Category.assoc _ _ _).symm
    _ = (HomologicalComplex.homologyMap ((F) f) Q.degree ≫ (J Y).inv) ≫ (G).map uY :=
      congrArg (· ≫ (G).map uY) hJ
    _ = _ := Category.assoc _ _ _

end ClassicalFPP.ProperThetaStableParabolic
