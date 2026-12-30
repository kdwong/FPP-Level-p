import AlgebraicFPP.Symplectic.QuaternionicCompactPermutationHom
import ClassicalFPP.SectionFiveQuaternionicOrdinaryMultiplicityOne

/-! Multiplicity one of the prescribed lowest type for any ordered minimal parabolic. -/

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

private theorem finrank_one_of_equiv {V W : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (e : Nonempty (V ≃ₗ[ℂ] W)) (h : Module.finrank ℂ V = 1) :
    Module.finrank ℂ W = 1 :=
  e.some.symm.finrank_eq.trans h

private theorem permuted_hom_one (π : Equiv.Perm (Fin s)) (δ : CompactType A)
    (lam : Weight s)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    letI := corestrictRationalComodule (r).toCoalgHom δ.action
    letI := (Z (lam ∘ π.symm)).coaction
    Module.finrank ℂ (Hom ℂ B (Fin δ.dim → ℂ) (Z (lam ∘ π.symm)).V) = 1 :=
  finrank_one_of_equiv (compact_permutation_hom s m π lam δ)
    (quaternionicResidualOrdinaryHom_finrank_eq_one s m δ lam hδ)

abbrev permuted_compact_multiplicity (π : Equiv.Perm (Fin s)) :=
  (P).multiplicity_law (M) (N) (r)
    (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m d)
    (T := CompactType A) (I := Weight s) (J := Fin s → ℝ)
    (fun δ ↦ δ.dim) (fun δ ↦ δ.action)
    (fun δ lam ↦ (D).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam))
    (fun lam ↦ quaternionicResidualOrdinaryStandardParameters s m (lam ∘ π.symm))
    (fun lam ↦ quaternionicResidualOrdinaryStandardParameters_multiplicities s m (lam ∘ π.symm))
    (fun lam ↦ quaternionicResidualOrdinarySymmetricCoefficient s m (lam ∘ π.symm))
    (fun n ↦ n = 1) (permuted_hom_one s m π)

end ClassicalFPP.SectionFive
