import ClassicalFPP.SectionFourLemma47Normalization
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.RationalComoduleCorestrictionSubmodule

noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K" => originalSymplecticCartanPair n
local notation "I" => Fin n ⊕ Fin n
local notation:max "wt" x:arg => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "q" x:arg => lemma47OriginalSplitLeviProjection n x
local notation:max "B" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "P₀" x:arg => lemma47SplitAmbientPair x
local notation:max "P" x:arg => lemma47SplitParabolicPair x
local notation:max "L" x:arg => lemma47SplitLeviPair x

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

variable (x y : Fin n → ℝ) (φ : (B y) →ₐc[ℂ] (B x))
  (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (B x))
  (hxy : ∀ i j : I, wt y i < wt y j → wt x i < wt x j)

local notation "O" => coordinateRestrictedPair (L y) φ
local notation "D" => (p x).comap (l y).incl
local notation "wallIncl" => (l y).incl

/-- The inclusion of the fine parabolic inside the wall Levi into
the fine parabolic of the original Lie algebra. -/
def lemma47SplitWallParabolicInclusion : D →ₗ⁅ℂ⁆ p x :=
  { toLinearMap := ((wallIncl).comp (D).incl).toLinearMap.codRestrict (p x).toSubmodule Subtype.property
    map_lie' := fun {X Y} ↦ Subtype.ext (((wallIncl).comp (D).incl).map_lie X Y) }

local notation "inc" => lemma47SplitWallParabolicInclusion x y

include hφ in
theorem splitWallLevi_atPoint (f : B x →ₐ[ℂ] ℂ) (X : l y) :
    (atPoint f (O).adjoint X).val = atPoint f (P₀ x).adjoint X.val := by
  have h := (atPoint_natural (f.comp φ.toAlgHom) (wallIncl).toLinearMap
    (lemma47SplitLeviPair_adjoint y) X).symm
  change (atPoint (f.comp φ.toAlgHom) (L y).adjoint X).val =
    atPoint (f.comp φ.toAlgHom) (P₀ y).adjoint X.val at h
  change (atPoint f (corestrictRationalComodule φ.toCoalgHom (L y).adjoint) X).val = _
  rw [pairCoordinate_corestrict_atPoint φ (L y).adjoint, h]
  have hcorestrict :
      corestrictRationalComodule φ.toCoalgHom (P₀ y).adjoint = (P₀ x).adjoint := by
    change corestrictRationalComodule φ.toCoalgHom
        (corestrictRationalComodule (r y).toCoalgHom (K).pairCoordinates.adjoint) =
      corestrictRationalComodule (r x).toCoalgHom (K).pairCoordinates.adjoint
    rw [corestrictRationalComodule_comp, hφ]
  exact (pairCoordinate_corestrict_atPoint φ (P₀ y).adjoint f X.val).symm.trans
    (congrArg (fun c : TauCeti.Comodule ℂ (B x) g ↦ atPoint f c X.val) hcorestrict)

include hφ hBx in
private def splitWallParabolicSubcomodule :
    letI := (O).adjoint
    TauCeti.Subcomodule ℂ (B x) (l y) :=
  subcomoduleOfAlgebraicPoints hBx (O).adjoint (D).toSubmodule (fun f V hV ↦ by
    change (atPoint f (O).adjoint V).val ∈ p x
    rw [splitWallLevi_atPoint x y φ hφ]
    have h := atPoint_natural f (p x).incl.toLinearMap (lemma47SplitParabolicPair_adjoint x)
      (⟨V.val, hV⟩ : p x)
    change atPoint f (P₀ x).adjoint V.val = (atPoint f (P x).adjoint ⟨V.val, hV⟩).val at h
    rw [h]
    exact Subtype.property _)

include hφ in
theorem splitWallLevi_tangent (T : AlgebraicGroupLieAlgebra ℂ (B x)) :
    ((O).inclusion T : g) = (P₀ x).inclusion T := by
  change ((L y).inclusion (coordinateTangentMap φ T) : g) = _
  change (K).pairCoordinates.inclusion (coordinateTangentMap (r y) (coordinateTangentMap φ T)) =
    (K).pairCoordinates.inclusion (coordinateTangentMap (r x) T)
  rw [← show coordinateTangentMap (φ.comp (r y)) T =
    coordinateTangentMap (r y) (coordinateTangentMap φ T) from
      DFunLike.congr_fun (coordinateTangentMap_comp (r y) φ) T, hφ]

include hφ hBx in
/-- The actual relative parabolic in the wall Levi, with its inherited
fine rational compact group and tangent inclusion. -/
def lemma47SplitWallParabolicPair : PairCoordinates (B x) D where
  inclusion :=
    { toLinearMap := (O).inclusion.toLinearMap.codRestrict (D).toSubmodule (fun T ↦ by
        change ((O).inclusion T : g) ∈ p x
        rw [splitWallLevi_tangent x y φ hφ]
        exact lemma47OriginalSplitLevi_le_parabolic n x ((L x).inclusion T).property)
      map_lie' := fun {T U} ↦ Subtype.ext ((O).inclusion.map_lie T U) }
  adjoint :=
    letI := (O).adjoint
    (splitWallParabolicSubcomodule x y φ hφ hBx).instComodule

local notation "Pᵣ" => lemma47SplitWallParabolicPair x y φ hφ hBx

include hφ hBx in
theorem lemma47SplitWallParabolicPair_adjoint :
    ((D).incl.toLinearMap.rTensor (B x)).comp (Pᵣ).adjoint.coact =
      (O).adjoint.coact.comp (D).incl.toLinearMap :=
  letI := (O).adjoint
  (splitWallParabolicSubcomodule x y φ hφ hBx).subtype.map_coact

include hφ hBx in
/-- The inclusion of the relative parabolic into the fine parabolic
is a morphism for the fine compact adjoint actions. -/
theorem lemma47SplitWallParabolicInclusion_adjoint :
    ((inc).toLinearMap.rTensor (B x)).comp (Pᵣ).adjoint.coact =
      (P x).adjoint.coact.comp (inc).toLinearMap := by
  apply colinear_of_algebraicPoints hBx
  intro f V
  apply Subtype.ext
  have h₁ := atPoint_natural f (D).incl.toLinearMap
    (lemma47SplitWallParabolicPair_adjoint x y φ hφ hBx) V
  have h₂ := atPoint_natural f (p x).incl.toLinearMap
    (lemma47SplitParabolicPair_adjoint x) (inc V)
  symm
  change (atPoint f (P x).adjoint (inc V)).val =
    ((atPoint f (Pᵣ).adjoint V).val : g)
  calc
    _ = atPoint f (P₀ x).adjoint (inc V).val := h₂.symm
    _ = atPoint f (P₀ x).adjoint V.val.val := rfl
    _ = (atPoint f (O).adjoint V.val).val := (splitWallLevi_atPoint x y φ hφ f V.val).symm
    _ = _ := congrArg (fun z : l y ↦ z.val) h₁

end ClassicalFPP.SectionFour
