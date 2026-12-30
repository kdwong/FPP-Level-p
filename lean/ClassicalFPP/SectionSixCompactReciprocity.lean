import ClassicalFPP.SectionSixOrientedFibre
import ClassicalFPP.SectionSixOrdinaryAction
import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.InjectiveCorestriction

/-! The harmonic multiplicity calculation on normalized ordinary induction. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic

variable (χ : PairCharacter N.parabolicData.parabolicPair) (δ : CompactType A)
local notation "S" => ((N.parameterFunctor χ P.preservesBracket).obj Z)
local notation "ε" => N.parameterEvaluation P.preservesBracket χ Z
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "HomU" => (typeAt κ δ).IntertwiningMap (compactAt κ (S))

/-- Restriction of a compact type to the inducing compact subgroup. -/
abbrev inducingType : Representation ℂ (WithConv (B →ₐ[ℂ] ℂ)) (Fin δ.dim → ℂ) :=
  pointRepresentation (corestrictRationalComodule (r₀).toCoalgHom δ.action)

/-- Compact Frobenius reciprocity on the original intertwining space. -/
def compactCoefficient : (HomU) →ₗ[ℂ] (Fin δ.dim → ℂ) →ₗ[ℂ] Z.V where
  toFun m := (ε).comp m.toLinearMap
  map_add' m n := LinearMap.ext fun v ↦ (ε).map_add (m v) (n v)
  map_smul' c m := LinearMap.ext fun v ↦ (ε).map_smul c (m v)

theorem compactCoefficient_injective (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤) :
    Function.Injective (compactCoefficient N Z κ χ δ) := by
  have hr : P.pairCoordinates.inclusion.range = P.k := P.range_eq_fixed
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  change m v = 0
  apply N.parameterEvaluation_separating_compact_translates P.preservesBracket Z
    (by rw [hr]; exact hspan) κ hsep χ
  intro k
  change (ε) (compactAt κ (S) k (m v)) = 0
  rw [← m.isIntertwining]
  exact LinearMap.congr_fun hm (typeAt κ δ k v)

theorem compactCoefficient_equivariant (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hc : (χ.value : B) = 1)
    (m : HomU) (k : WithConv (B →ₐ[ℂ] ℂ)) (v : Fin δ.dim → ℂ) :
    compactCoefficient N Z κ χ δ m (inducingType N δ k v) =
      pointRepresentation Z.coaction k (compactCoefficient N Z κ χ δ m v) := by
  have h := colinear_of_separatingPoints _ hsep (c := δ.action) (d := (S).coaction)
    m.toLinearMap (fun a x ↦ m.isIntertwining _ _ a x)
  have hr : inducingType N δ k v =
      atPoint (k.ofConv.comp (r₀).toAlgHom) δ.action v :=
    LinearMap.tensorComponent_map k.ofConv.toLinearMap LinearMap.id
      (r₀).toCoalgHom.toLinearMap (δ.action.coact v)
  rw [hr]
  change (ε) (m.toLinearMap _) = atPoint k.ofConv Z.coaction ((ε) (m.toLinearMap v))
  rw [N.parameterEvaluation_atPoint P.preservesBracket χ Z hc,
    atPoint_natural _ m.toLinearMap h]

variable {R : IntegralDatum} {z : ℂ}

/-- The compact multiplicity in Lemma 6.3 is one on the actual
normalized induction as soon as the lowest type occurs. -/
theorem lemma63_multiplicity (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤) (hc : (χ.value : B) = 1)
    (F : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction))
    (W : IntegralDatum.HarmonicColumns F (inducingType N δ) z)
    (hf : 0 < R.f) [Nontrivial (HomU)] :
    Module.finrank ℂ (HomU) = 1 :=
  (IntegralDatum.HarmonicColumns.restriction F W (compactCoefficient N Z κ χ δ)
    (compactCoefficient_injective N Z κ χ δ hsep hspan)
    (compactCoefficient_equivariant N Z κ χ δ hsep hc)).multiplicity_one hf

end ClassicalFPP.SectionSix
