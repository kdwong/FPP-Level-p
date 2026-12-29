import SharedGK.Subquotients.Subquotients
import ClassicalFPP.PrescribedLeviNilradicalSubquotient
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.InvariantEnvelopingMultiplicity

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local instance {U V : Type*} [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] [TauCeti.Comodule ℂ A U] [TauCeti.Comodule ℂ A V] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ A U V) := Module.addCommMonoidToAddCommGroup ℂ

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplicity one passes to any subquotient in which the compact type
still occurs. -/
theorem finrank_compactHom_eq_one_of_occurring_subquotient
    (hred : IsLinearlyReductive.{u} A) {L M : Representations.{u} P}
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T) (hsub : Representations.IsSubquotient L M)
    (hocc : letI := c; letI := L.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T L.V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := M.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T M.V) = 1) :
    letI := c; letI := L.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T L.V) = 1 := by
  obtain ⟨S, i, q, hi, hq⟩ := hsub
  letI := c
  letI := L.coaction
  letI := M.coaction
  letI := S.coaction
  let i₀ := toComoduleHom (morphism_intertwines i)
  let q₀ := toComoduleHom (morphism_intertwines q)
  let I := RationalComodule.postcompose (U := T) i₀
  let F := RationalComodule.postcompose (U := T) q₀
  have hI : Function.Injective I := RationalComodule.postcompose_injective i₀ hi
  have hF : Function.Surjective F := RationalComodule.postcompose_surjective hred q₀ hq
  have hposM : 0 < Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T M.V) := by
    rw [hm]
    exact Nat.zero_lt_one
  letI : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ A T M.V) :=
    FiniteDimensional.of_finrank_pos hposM
  letI : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ A T S.V) :=
    FiniteDimensional.of_injective I hI
  letI : FiniteDimensional ℂ (TauCeti.Comodule.Hom ℂ A T L.V) :=
    Module.Finite.of_surjective F hF
  obtain ⟨f, hf⟩ := hocc
  have hpos : 0 < Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T L.V) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨f, fun h ↦ hf (congrArg TauCeti.Comodule.Hom.toLinearMap h)⟩
  have hle : Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T L.V) ≤ 1 := by
    rw [← hm]
    exact (LinearMap.finrank_le_finrank_of_surjective hF).trans
      (LinearMap.finrank_le_finrank_of_injective hI)
  omega

end ClassicalFPP.Representations

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

/-- Occurrence of a simple compact Levi representation depends only on its
highest weight for the given compact Levi Cartan. -/
theorem leviType_occurs_of_same_highestWeight
    (L : Representations.{u} Q.leviPair) (τ σ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hσ : C.IsLeviHighestWeight σ ξ)
    (hσL : σ.Occurs L.coaction) : τ.Occurs L.coaction := by
  letI := τ.action
  letI := σ.action
  letI := L.coaction
  obtain ⟨e, he⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight τ.simple σ.simple ξ hτ hσ
  let f : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e.toLinearMap, he⟩
  obtain ⟨b, hb⟩ := hσL
  refine ⟨b.comp f, ?_⟩
  intro hz
  apply hb
  apply LinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := e.surjective v
  have hfw : f.toLinearMap w = v := hw
  have hzero := LinearMap.congr_fun hz w
  change b.toLinearMap (f.toLinearMap w) = 0 at hzero
  simpa only [hfw, LinearMap.zero_apply] using hzero

end ClassicalFPP.BottomLayerCartan
