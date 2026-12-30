import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import AlgebraicFPP.Symplectic.QuaternionicCompactPermutationHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryOccurrence
import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule

/-! The compact spectrum in (12) is independent of the real exponents and of the order
of the inducing factors. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "d" => quaternionicResidualRegularParameters s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : (M).Presentation := quaternionicResidualOrdinaryLeviPresentation s m d

private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
attribute [local irreducible] quaternionicResidualOrdinarySymmetricCoefficient

local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom

local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
local notation "S" => quaternionicResidualOrdinaryStandardModule s m

open RationalComodule

private theorem exists_ne_zero_iff {V W : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) :
    (∃ v : V, v ≠ 0) ↔ ∃ w : W, w ≠ 0 :=
  ⟨fun ⟨v,hv⟩ ↦ ⟨e v, fun h ↦ hv (e.injective (h.trans e.map_zero.symm))⟩,
   fun ⟨w,hw⟩ ↦ ⟨e.symm w, fun h ↦ hw (e.symm.injective (h.trans e.symm.map_zero.symm))⟩⟩

private theorem occurrence_of_equiv {V W : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] {p q : Prop} (e : Nonempty (V ≃ₗ[ℂ] W))
    (hp : p ↔ ∃ v : V, v ≠ 0) (hq : q ↔ ∃ w : W, w ≠ 0) : p ↔ q :=
  hp.trans ((exists_ne_zero_iff e.some).trans hq.symm)

abbrev permuted_compact_occurrence (π : Equiv.Perm (Fin s)) (lam : Weight s)
    (x y : Fin s → ℝ) (δ : CompactType A) :=
  occurrence_of_equiv (compact_permutation_hom s m π lam δ)
    (quaternionicResidualOrdinaryStandardModule_occurs_iff s m δ lam x)
    (quaternionicResidualOrdinaryStandardModule_occurs_iff s m δ (lam ∘ π.symm) y)

end ClassicalFPP.SectionFive
