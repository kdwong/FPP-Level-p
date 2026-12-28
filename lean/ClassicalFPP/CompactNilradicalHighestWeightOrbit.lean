import ClassicalFPP.CompactLieReductive
import ClassicalFPP.CompactNilradicalCohomologyCharacter
import ClassicalFPP.CompactParabolicHighestWeight
import ClassicalFPP.ReductiveHighestWeightOrbit

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "A" => Q.q.comap P.k.incl
local notation "H" => Q.compactLeviTangent C.ambientPoints
local notation "e" => Q.compactLeviTangentLieEquiv C.ambientPoints
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement
local notation "S" => derivedSeries ℂ K 1
local notation "b" => D.h.comap (S).incl
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Z" => Subalgebra.center ℂ (U K)
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

local instance : HasCentralRadical ℂ K := P.compact_hasCentralRadical

local instance : IsKilling ℂ S := isKilling_derivedSeries

local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h

variable (Y : Representations.{u} (Q.compactLieAtLeviGroup C.ambientPoints))

local notation "J" => Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints Y

set_option maxHeartbeats 1800000 in
private theorem highestWeight_orbit_of_projectedCenter
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (τ : H →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hproj : ∀ (z : Z) (y : V), (UniversalEnvelopingAlgebra.lift ℂ τ)
      (Q.compactTangentCentralProjection C.ambientPoints z) y = χ z • y)
    (μ ν : C.Weight) {v : Y.V} {w : V}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hμ : ∀ t : D.h, Y.action (t : K) v = μ t • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (hν : ∀ t : D.h,
      τ ((e).symm (C.compactCartanIntoLevi t)) w = ν t • w)
    (hwpos : ∀ x : L, (x : K) ∈ N₊ → τ ((e).symm x) w = 0) :
    let R := IsKilling.rootSystem (b)
    let i := PositiveCartan.derivedCartanIncl D.h
    (∃ s : R.weylGroup,
      (ν + D.rho).comp i = s.val.weightEquiv R R ((μ + D.rho).comp i)) ∧
      ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = μ x := by
  letI : Module (U K) Y.V := Y.envelopingModule
  
  letI : IsScalarTower ℂ (U K) Y.V :=
    IsScalarTower.of_algebraMap_smul (by
      intro c v
      change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (algebraMap ℂ (U K) c) v = c • v
      rw [(UniversalEnvelopingAlgebra.lift ℂ Y.action).commutes]
      rfl)
  
  letI : SMulCommClass (U K) ℂ Y.V :=
    ⟨fun a c v ↦ ((UniversalEnvelopingAlgebra.lift ℂ Y.action) a).map_smul c v⟩
  let d := τ.comp (e).symm.toLieHom
  let j := compactLieInducedGenerator (A) (d.comp Q.compactParabolicProjection)
  have hθ : UniversalEnvelopingAlgebra.lift ℂ d =
      (UniversalEnvelopingAlgebra.lift ℂ τ).comp (inc (e).symm.toLieHom) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change UniversalEnvelopingAlgebra.lift ℂ d (ι x) =
      UniversalEnvelopingAlgebra.lift ℂ τ (inc (e).symm.toLieHom (ι x))
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  obtain ⟨hw₀, hw₁, hw₂⟩ := C.compactParabolicInducedGenerator_highest d ν hw hν hwpos
  have hi (x : K) (w : Y.V) : ι x • w = Y.action x w := by
    change (UniversalEnvelopingAlgebra.lift ℂ Y.action) (ι x) w = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  apply PositiveCartan.highestWeights_sameDerivedWeylOrbit D.h D.positiveElement D.regular
    μ ν v (j w) hv hw₀ (fun x ↦ (hi _ v).trans (hμ x)) hw₁
    (fun x ↦ (hi _ v).trans (hvpos x)) hw₂
  intro z
  refine ⟨χ z, hχ z v, ?_⟩
  have hz := Q.compactParabolicInducedGenerator_center d z w
  change z.val • j w = j ((UniversalEnvelopingAlgebra.lift ℂ d)
    (Q.compactInvariantCentralProjection z).val w) at hz
  rw [hz, hθ]
  change j ((UniversalEnvelopingAlgebra.lift ℂ τ)
    (Q.compactTangentCentralProjection C.ambientPoints z) w) = _
  exact (congrArg j (hproj z w)).trans (j.map_smul (χ z) w)

set_option maxHeartbeats 1200000 in
/-- A highest weight occurring in compact nilradical cohomology and the
highest weight of its coefficient have Weyl-conjugate shifted restrictions
to the derived compact Cartan, and agree on the compact Lie algebra centre. -/
theorem compactNilradicalCohomology_highestWeight_orbit
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n : ℕ) (μ ν : C.Weight) {v : Y.V} {w : ((J).cohomology n).V}
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hμ : ∀ t : D.h, Y.action (t : K) v = μ t • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (hν : ∀ t : D.h,
      ((J).cohomology n).action ((e).symm (C.compactCartanIntoLevi t)) w = ν t • w)
    (hwpos : ∀ x : L, (x : K) ∈ N₊ → ((J).cohomology n).action ((e).symm x) w = 0) :
    let R := IsKilling.rootSystem (b)
    let i := PositiveCartan.derivedCartanIncl D.h
    (∃ s : R.weylGroup,
      (ν + D.rho).comp i = s.val.weightEquiv R R ((μ + D.rho).comp i)) ∧
      ∀ x : D.h, (x : K) ∈ center ℂ K → ν x = μ x := by
  exact highestWeight_orbit_of_projectedCenter C Y χ hχ ((J).cohomology n).action
    (fun z ↦ Q.compactNilradicalCohomology_projectedCentral_smul C.ambientPoints C.leviPoints
      Y z (χ z) (hχ z) n) μ ν hv hw hμ hvpos hν hwpos

end ClassicalFPP.BottomLayerCartan
