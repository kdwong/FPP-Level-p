import ClassicalFPP.CompactNilradicalHighestWeightOrbit

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [HasCentralRadical ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "S" => derivedSeries ℂ g 1
local notation "Z" => center ℂ g
local notation "hₛ" => h.comap (S).incl
local notation "ι" => derivedCartanIncl h

local instance derivedCartanForFiniteWeightSupport : (hₛ).IsCartanSubalgebra :=
  isCartanSubalgebra_comap_derivedSeries h
local instance derivedKillingForFiniteWeightSupport : IsKilling ℂ S := isKilling_derivedSeries

private theorem weight_eq_of_derived_and_central_eq
    {μ μ' : Module.Dual ℂ h} (hder : μ.comp (ι) = μ'.comp (ι))
    (hcen : ∀ x : h, (x : g) ∈ Z → μ x = μ' x) : μ = μ' := by
  ext x
  have hsup : (Z).toSubmodule ⊔ (S).toSubmodule = ⊤ :=
    congrArg LieSubmodule.toSubmodule (TauCeti.sup_center_derivedSeries_eq_top ℂ g)
  have hx : (x : g) ∈ (Z).toSubmodule ⊔ (S).toSubmodule :=
    hsup.symm ▸ Submodule.mem_top
  obtain ⟨z, hz, y, hy, hyz⟩ := Submodule.mem_sup.mp hx
  have hzh : z ∈ h := center_le_of_isCartanSubalgebra h hz
  have hyh : y ∈ h := by
    have he : y = (x : g) - z := by
      apply eq_sub_iff_add_eq.mpr
      exact (add_comm y z).trans hyz
    rw [he]
    exact h.sub_mem x.property hzh
  let a : h := ⟨z, hzh⟩
  let b : hₛ := ⟨⟨y, hy⟩, hyh⟩
  have he : a + (ι) b = x := Subtype.ext hyz
  rw [← he, map_add, map_add, hcen a hz]
  exact congrArg (μ' a + ·) (LinearMap.congr_fun hder b)

/-- Fixing the central component and the shifted derived Weyl orbit
allows only finitely many highest weights of the compact coefficient. -/
theorem finite_weights_of_shiftedDerivedWeylOrbit
    (ρ ν : Module.Dual ℂ h) :
    let R := IsKilling.rootSystem (hₛ)
    Set.Finite {μ : Module.Dual ℂ h |
      (∃ s : R.weylGroup, (ν + ρ).comp (ι) =
        s.val.weightEquiv R R ((μ + ρ).comp (ι))) ∧
        ∀ x : h, (x : g) ∈ Z → ν x = μ x} := by
  let R := IsKilling.rootSystem (hₛ)
  letI : Finite R.weylGroup := RootPairing.finite_weylGroup R
  let f (s : R.weylGroup) := (s.val.weightEquiv R R).symm ((ν + ρ).comp (ι))
  let T := {μ : Module.Dual ℂ h |
    (∃ s : R.weylGroup, (ν + ρ).comp (ι) =
      s.val.weightEquiv R R ((μ + ρ).comp (ι))) ∧
      ∀ x : h, (x : g) ∈ Z → ν x = μ x}
  let F : T → Set.range f := fun μ ↦ ⟨(μ.val + ρ).comp (ι), by
    obtain ⟨s, hs⟩ := μ.property.1
    exact ⟨s, (congrArg (s.val.weightEquiv R R).symm hs).trans
      ((s.val.weightEquiv R R).symm_apply_apply _)⟩⟩
  have hF : Function.Injective F := by
    intro μ μ' he
    apply Subtype.ext
    apply weight_eq_of_derived_and_central_eq h
    · apply LinearMap.ext
      intro t
      have ht := LinearMap.congr_fun (congrArg Subtype.val he) t
      exact add_right_cancel ht
    · intro x hx
      exact (μ.property.2 x hx).symm.trans (μ'.property.2 x hx)
  letI : Finite T := Finite.of_injective F hF
  exact Set.toFinite T

end ClassicalFPP.PositiveCartan

namespace ClassicalFPP.BottomLayerCartan

open ClassicalFPP.RationalComodule

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local instance centralRadicalForFiniteWeightSupport : HasCentralRadical ℂ P.k :=
  P.compact_hasCentralRadical
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.k)
local notation "H" => Q.compactLeviTangentLieEquiv C.ambientPoints
local notation "n₊" => positiveRootSubalgebra D.h D.positiveElement
local notation "L" => Q.l.comap P.k.incl

/-- The original compact highest weights of coefficients with scalar
compact central action whose compact nilradical cohomology contains a
highest vector of the specified compact Levi weight. -/
def compactNilradicalCoefficientWeights (ν : C.Weight) : Set C.Weight :=
    {μ : C.Weight |
      ∃ (Y : Representations.{u} (Q.compactLieAtLeviGroup C.ambientPoints))
        (χ : Z →ₐ[ℂ] ℂ) (n : ℕ),
        let J := Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints Y
        (∀ z : Z, ∀ v : Y.V,
          (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v) ∧
        (∃ v : Y.V, v ≠ 0 ∧
          (∀ t : D.h, Y.action (t : P.k) v = μ t • v) ∧
          ∀ x : n₊, Y.action (x : P.k) v = 0) ∧
        ∃ w : (J.cohomology n).V, w ≠ 0 ∧
          (∀ t : D.h,
            (J.cohomology n).action ((H).symm (C.compactCartanIntoLevi t)) w = ν t • w) ∧
          ∀ x : L, (x : P.k) ∈ n₊ → (J.cohomology n).action ((H).symm x) w = 0}

/-- Only finitely many original compact highest weights can contribute
to a fixed compact Levi highest weight in compact nilradical cohomology. -/
theorem finite_compactNilradicalCoefficient_highestWeights (ν : C.Weight) :
    (C.compactNilradicalCoefficientWeights ν).Finite := by
  apply (PositiveCartan.finite_weights_of_shiftedDerivedWeylOrbit D.h D.rho ν).subset
  rintro μ ⟨Y, χ, n, hχ, ⟨v, hv, hμ, hvpos⟩, w, hw, hν, hwpos⟩
  exact C.compactNilradicalCohomology_highestWeight_orbit
    Y χ hχ n μ ν hv hw hμ hvpos hν hwpos

end ClassicalFPP.BottomLayerCartan
