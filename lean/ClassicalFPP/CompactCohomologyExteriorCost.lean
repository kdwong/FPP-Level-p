import ClassicalFPP.CompactNilradicalHighestWeightOrbit
import ClassicalFPP.CompactHighestCoroot
import ClassicalFPP.CompactWeylInversionNorm
import ClassicalFPP.LowerExteriorWeightNorm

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
  (Y : Representations.{u} (Q.compactLieAtLeviGroup C.ambientPoints))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.k
local notation "L" => Q.l.comap P.k.incl
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement
local notation "T" => Q.noncompactRadicalSubspace
local notation "e" => Q.compactLeviTangentLieEquiv C.ambientPoints
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ K)
local notation "J₀" => Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints Y

set_option maxHeartbeats 1700000 in
/-- If a compact nilradical cohomology weight produces the prescribed
Levi weight by subtraction of a proper subset of transverse basis
weights, its ambient compact coefficient has strictly smaller cost. -/
theorem compactNilradicalCohomology_exterior_cost_lt_of_distinct
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n : ℕ) (μ γ ν lambdaA : C.Weight)
    {v : Y.V} {w : ((J₀).cohomology n).V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (hν : ∀ H : D.h,
      ((J₀).cohomology n).action ((e).symm (C.compactCartanIntoLevi H)) w = ν H • w)
    (hwpos : ∀ x : L, (x : K) ∈ N₊ → ((J₀).cohomology n).action ((e).symm x) w = 0)
    [FiniteDimensional ℂ Y.V]
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ T) (η : J → C.Weight)
    (hb : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((b j : T) : Q.u) : 𝔤)⁆ =
        η j H • (((b j : T) : Q.u) : 𝔤))
    (t : Finset J) (ht : (Finset.univ \ t).Nonempty ∨ γ ≠ ν)
    (hμ : μ = ν - (∑ j ∈ t, η j) + C.noncompactShift) :
    D.cost γ < D.cost μ := by
  classical
  let N := Q.u.comap P.k.incl
  letI : FiniteDimensional ℂ (⋀[ℂ]^n N) :=
    Module.Finite.of_basis ((Module.finBasis ℂ N).exteriorPower n)
  let f : ((J₀).term n).V ≃ₗ[ℂ] ((⋀[ℂ]^n N) →ₗ[ℂ] Y.V) :=
    (Q.compactNilradicalCochainEval C.ambientPoints C.leviPoints Y n).trans
      exteriorPower.alternatingMapLinearEquiv
  letI : FiniteDimensional ℂ ((J₀).term n).V := FiniteDimensional.of_injective f.toLinearMap f.injective
  let Cy := (J₀).cycles n
  let Bd := (J₀).boundariesInCycles n
  letI : FiniteDimensional ℂ Cy.asGK.V :=
    FiniteDimensional.of_injective Cy.inclusion Subtype.val_injective
  letI := Cy.asGK.coaction
  letI : FiniteDimensional ℂ ((J₀).cohomology n).V :=
    FiniteDimensional.of_surjective Bd.projection Bd.carrier.carrier.mkQ_surjective
  obtain ⟨⟨s, hs⟩, hZ⟩ := C.compactNilradicalCohomology_highestWeight_orbit
    Y χ hχ n γ ν hv hw hγ hvpos hν hwpos
  let d := ((J₀).cohomology n).action.comp (e).symm.toLieHom
  obtain ⟨r, hr, heq, hempty⟩ := C.exists_compactInversionSet_norm_eq_and_empty γ ν s hs hZ
    (C.compactHighest_coroot_nonneg Y.action γ hv hγ hvpos)
    (C.compactLeviHighest_coroot_nonneg d ν hw hν hwpos)
  let B := Finset.univ.filter (fun α : D.h.root ↦ 0 < (α.1 C.compactGrading).re)
  have hrB : r ⊆ B := fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr α hα⟩
  let f : ↥r ↪ ↥B := ⟨fun a ↦ ⟨a.val, hrB a.property⟩,
    fun a b h ↦ Subtype.ext (congrArg (fun x : ↥B ↦ x.val) h)⟩
  let r' : Finset (↥B) := Finset.univ.map f
  have hsum : (∑ α ∈ r', α.val.1.toLinear) = ∑ α ∈ r, α.1.toLinear := by
    rw [Finset.sum_map, ← Finset.sum_attach r]
    rfl
  obtain ⟨bK, hbK⟩ := C.exists_compactRadicalRootBasis
  have hn : r'.Nonempty ∨ (Finset.univ \ t).Nonempty := by
    rcases ht with hout | hne
    · exact Or.inr hout
    · left
      have hrne := Finset.nonempty_iff_ne_empty.mpr (fun hz ↦ hne (hempty hz))
      obtain ⟨a, ha⟩ := hrne
      exact ⟨f ⟨a, ha⟩, Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩⟩
  have hlt := C.sub_compactRadicalSum_exterior_norm_lt bK b
    (fun α : ↥B ↦ α.val.1.toLinear) η hbK hb μ ν lambdaA hlambda hq r' t hn hμ
  dsimp only at heq hlt
  rw [hsum, heq] at hlt
  exact hlt

theorem compactNilradicalCohomology_lowerExterior_cost_lt
    (χ : Z →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : Z) (v : Y.V),
      (UniversalEnvelopingAlgebra.lift ℂ Y.action) z.val v = χ z • v)
    (n : ℕ) (μ γ ν lambdaA : C.Weight)
    {v : Y.V} {w : ((J₀).cohomology n).V} (hv : v ≠ 0) (hw : w ≠ 0)
    (hγ : ∀ H : D.h, Y.action (H : K) v = γ H • v)
    (hvpos : ∀ x : N₊, Y.action (x : K) v = 0)
    (hν : ∀ H : D.h,
      ((J₀).cohomology n).action ((e).symm (C.compactCartanIntoLevi H)) w = ν H • w)
    (hwpos : ∀ x : L, (x : K) ∈ N₊ → ((J₀).cohomology n).action ((e).symm x) w = 0)
    [FiniteDimensional ℂ Y.V]
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ T) (η : J → C.Weight)
    (hb : ∀ (j : J) (H : D.h),
      ⁅(C.includeCompact H : 𝔤), (((b j : T) : Q.u) : 𝔤)⁆ =
        η j H • (((b j : T) : Q.u) : 𝔤))
    (t : Finset J) (ht : (Finset.univ \ t).Nonempty)
    (hμ : μ = ν - (∑ j ∈ t, η j) + C.noncompactShift) :
    D.cost γ < D.cost μ := by
  exact C.compactNilradicalCohomology_exterior_cost_lt_of_distinct Y χ hχ n μ γ ν lambdaA
    hv hw hγ hvpos hν hwpos hlambda hq b η hb t (Or.inl ht) hμ

end ClassicalFPP.BottomLayerCartan
