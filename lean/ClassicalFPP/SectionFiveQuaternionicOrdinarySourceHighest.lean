import ClassicalFPP.SectionFiveQuaternionicZeroLeftFactor
import ClassicalFPP.SectionFiveQuaternionicOrdinarySourceWeightSpace

/-! The actual source character space of U=(0^a | lambda) is one-dimensional. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

section Factor
variable (a b : ℕ)
local notation "ε" => signaturePlaneSign (Fin a) (Fin b)
local notation "P" => originalQuaternionicSymplecticCartanPair a b
local notation "D" => originalQuaternionicCompactWeightData a b
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

private theorem zero_left_factor_dimension (ha : 0 < a) (hb : 0 < b)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a b)) (lam : Weight b)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight a b (fun _ ↦ 0) lam)) :
    ∃ η : CompactType (quaternionicCompactCoordinateAlgebra b),
      Module.finrank ℂ (quaternionicCompactDiagonalWeightSpace b (V := Fin η.dim → ℂ)
        η.action (fun i ↦ (lam i : ℤ))) = 1 ∧
        ∃ E : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin η.dim → ℂ),
          ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a b) →ₐ[ℂ] ℂ)
            (w : Fin δ.dim → ℂ), E (atPoint k δ.action w) =
              atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra a)
                (quaternionicCompactCoordinateAlgebra b)).toAlgHom) η.action (E w) := by
  cases a with
  | zero => omega
  | succ p =>
    cases b with
    | zero => omega
    | succ q =>
      obtain ⟨η, hη, E, hE⟩ := originalQuaternionic_zero_left_factor p q δ lam hδ
      refine ⟨η, ?_, E, hE⟩
      letI := η.action
      let d := (lieAction (Fin η.dim → ℂ)).comp
        (quaternionicCompactDefiningLieEquiv (q + 1)).symm.toLieHom
      letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
        (Fin η.dim → ℂ) := LieRingModule.compLieHom _ d
      letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (q + 1)) ℂ)
        (Fin η.dim → ℂ) := LieModule.compLieHom _ d
      obtain ⟨v, hv⟩ := hη
      have hv' : IsHighestWeightVector (minusculeCartan (I := Fin (q + 1)))
          (minusculePositiveAlgebra q)
          (minusculeRowWeight (fun i ↦ ((lam i : ℤ) : ℂ))) v := by
        simpa only [Int.cast_natCast] using hv
      rw [originalCompactType_highest_torusSpace_eq_span q η (fun i ↦ (lam i : ℤ)) v hv']
      exact finrank_span_singleton hv.1
end Factor

section Ordinary
variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance

/-- For the ORIGINAL compact type U=(0^(s+m)|lambda), its character space
for the ACTUAL inducing torus has dimension one whenever s is positive. -/
theorem quaternionicResidualOrdinarySourceHighestSpace_finrank (hs : 0 < s)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)) (lam : Weight s)
    (hδ : (D).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) lam)) :
    Module.finrank ℂ (quaternionicResidualOrdinarySourceWeightSpace s m δ (fun i ↦ (lam i : ℤ))) = 1 := by
  obtain ⟨η, hη, E, hE⟩ := zero_left_factor_dimension (s + m) s (by omega) hs δ lam hδ
  exact (quaternionicResidualOrdinarySourceWeightSpace_finrank s m δ η E hE _).trans hη
end Ordinary

end ClassicalFPP.SectionFive
