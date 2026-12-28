import ClassicalFPP.ProjectedNestedParabolic
import ClassicalFPP.SectionFourRationalSumDeterminant
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.FiniteSemisimpleCentralizer
import ClassicalFPP.CompactGradingStabilizerPointSeparation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative
local notation "φ" => (R).compact.coordinate
local notation "j" => Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding

/-- The radical of the fine parabolic is the direct sum of the outer
radical and the radical of the relative parabolic in the outer Levi. -/
def radicalSum (h : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    (Q₂.u × (R).radical.V) ≃ₗ[ℂ] Q₁.u := by
  let i : Q₂.u →ₗ[ℂ] Q₁.u := (LieSubalgebra.inclusion h).toLinearMap
  let k : (R).radical.V →ₗ[ℂ] Q₁.u := (j).codRestrict Q₁.u.toSubmodule (fun v ↦ by
    have hv := LinearMap.mem_range_self j v
    rw [N.radical_eq] at hv
    exact hv.1)
  let F := i.coprod k
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨a, b⟩ hab
    have he : (a : 𝔤) + j b = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hab)
    have ha : (a : 𝔤) ∈ Q₂.l := by
      rw [eq_neg_of_add_eq_zero_left he]
      exact Q₂.l.neg_mem ((R).radicalEmbedding b).property
    have ha₀ : a = 0 := Subtype.ext ((parabolic_radical_levi_disjoint Q₂).le_bot ⟨a.property, ha⟩)
    have hb₀ : b = 0 := by
      apply (R).radical_injective
      apply Subtype.ext
      simpa only [ha₀, ZeroMemClass.coe_zero, zero_add, map_zero] using! he
    exact (Submodule.mem_bot ℂ).mpr (Prod.ext ha₀ hb₀)
  · intro x
    have hx : (x : 𝔤) ∈ Q₁.u.toSubmodule := x.property
    rw [hsum] at hx
    obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
    rw [← N.radical_eq] at hb
    obtain ⟨v, rfl⟩ := hb
    exact ⟨(⟨a, ha⟩, v), Subtype.ext he⟩

@[simp] theorem radicalSum_apply (h : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (a : Q₂.u) (v : (R).radical.V) :
    (N.radicalSum h hsum (a, v) : 𝔤) = (a : 𝔤) + j v := rfl

variable (h : Q₂.u ≤ Q₁.u)
  (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))

local notation "E" => N.radicalSum h hsum
local notation "d₂" => corestrictRationalComodule (φ).toCoalgHom Q₂.radicalCoaction

include h hsum in
/-- Both radical summands carry the coactions induced by the fine compact
group. The determinant of the fine radical is their product. -/
theorem determinantCharacter_stages (hp : AlgebraicPointsSeparate B₁) :
    Q₁.determinantCharacter = φ Q₂.determinantCharacter * ((R).determinant.value : B₁) := by
  letI := (R).radical_finite
  let i := (E).toLinearMap.comp (LinearMap.inl ℂ Q₂.u (R).radical.V)
  let k := (E).toLinearMap.comp (LinearMap.inr ℂ Q₂.u (R).radical.V)
  have hi (v : Q₂.u) : (i v : 𝔤) = (v : 𝔤) := by
    change (E (v, 0) : 𝔤) = _
    simp only [radicalSum_apply, map_zero, add_zero]
  have hk (v : (R).radical.V) : (k v : 𝔤) = j v := by
    change (E (0, v) : 𝔤) = _
    simp only [radicalSum_apply, ZeroMemClass.coe_zero, zero_add]
  have hpoint (p : B₁ →ₐ[ℂ] ℂ) (v : 𝔤) :
      atPoint (p.comp (φ).toAlgHom) Q₂.ambientPair.adjoint v = atPoint p Q₁.ambientPair.adjoint v := by
    rw [Q₂.ambient_atPoint_restriction, Q₁.ambient_atPoint_restriction]
    have eq : (p.comp (φ).toAlgHom).comp Q₂.restriction.toAlgHom =
        p.comp Q₁.restriction.toAlgHom :=
      AlgHom.ext fun a ↦ congrArg p (DFunLike.congr_fun N.compact_eq a)
    rw [eq]
  have hi' : i.rTensor B₁ ∘ₗ (d₂).coact = Q₁.radicalCoaction.coact ∘ₗ i := by
    apply colinear_of_algebraicPoints hp
    intro p v
    apply Subtype.ext
    change (i (atPoint p d₂ v) : 𝔤) = (atPoint p Q₁.radicalCoaction (i v) : 𝔤)
    rw [hi, pairCoordinate_corestrict_atPoint]
    exact (atPoint_natural (p.comp (φ).toAlgHom) Q₂.u.incl.toLinearMap Q₂.radical_adjoint v).symm.trans
      ((hpoint p v).trans (by
        rw [← hi v]
        exact atPoint_natural p Q₁.u.incl.toLinearMap Q₁.radical_adjoint (i v)))
  have hk' : k.rTensor B₁ ∘ₗ (R).radical.coact = Q₁.radicalCoaction.coact ∘ₗ k := by
    apply colinear_of_algebraicPoints hp
    intro p v
    apply Subtype.ext
    change (k (atPoint p (R).radical.coaction v) : 𝔤) = (atPoint p Q₁.radicalCoaction (k v) : 𝔤)
    rw [hk]
    have hr := atPoint_natural p (R).radicalEmbedding (R).radical_adjoint v
    rw [LinearMap.comp_apply, ← hr]
    have hj : (Q₂.l.incl.toLinearMap.rTensor B₁).comp (R).ambientPair.adjoint.coact =
        Q₁.ambientPair.adjoint.coact.comp Q₂.l.incl.toLinearMap := by
      apply colinear_of_algebraicPoints hp
      intro a x
      change (atPoint a (R).ambientPair.adjoint x : 𝔤) = atPoint a Q₁.ambientPair.adjoint (x : 𝔤)
      have hc := atPoint_natural (a.comp (φ).toAlgHom) Q₂.l.incl.toLinearMap Q₂.levi_adjoint x
      have hd : atPoint a (R).ambientPair.adjoint x =
          atPoint a (corestrictRationalComodule (φ).toCoalgHom Q₂.leviPair.adjoint) x := by
        change LinearMap.tensorComponent a.toLinearMap ((R).ambientPair.adjoint.coact x) = _
        rw [LinearMap.congr_fun (R).compact.adjoint_eq x]
        rfl
      rw [hd, pairCoordinate_corestrict_atPoint]
      exact hc.symm.trans (hpoint a x)
    exact (atPoint_natural p Q₂.l.incl.toLinearMap hj ((R).radicalEmbedding v)).symm.trans
      ((congrArg (atPoint p Q₁.ambientPair.adjoint) (hk v).symm).trans
        (atPoint_natural p Q₁.u.incl.toLinearMap Q₁.radical_adjoint (k v)))
  have hd := rational_sum_determinant_coefficient d₂ (R).radical.coaction Q₁.radicalCoaction E hi' hk' hp
  have ho : (letI := d₂; (coefficientMatrix (C := B₁) (Module.finBasis ℂ Q₂.u)).det) =
      φ Q₂.determinantCharacter := by
    apply hp
    intro p
    have he : atPoint p d₂ = atPoint (p.comp (φ).toAlgHom) Q₂.radicalCoaction :=
      LinearMap.ext fun v ↦ pairCoordinate_corestrict_atPoint φ Q₂.radicalCoaction p v
    rw [← det_atPoint p d₂, he, det_atPoint (p.comp (φ).toAlgHom) Q₂.radicalCoaction]
    rfl
  change Q₁.determinantCharacter = _ at hd
  rw [ho] at hd
  rw [RelativeNormalizedInductionData.determinant, pairDeterminantCharacter_one_value]
  exact hd

/-- The fine Levi embeds into the parabolic of the relative stage. -/
def relativeLeviInParabolic : Q₁.l →ₗ⁅ℂ⁆ (R).parabolic where
  toFun x := ⟨⟨x.val, N.levi_le x.property⟩, by
    rw [N.parabolic_eq]
    exact Q₁.levi_le_parabolic x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

include h hsum in
/-- The infinitesimal determinant character also adds on the full fine
Levi algebra, including its noncompact directions. -/
theorem determinantTrace_stages (x : Q₁.l) :
    Q₁.determinantTrace x = Q₂.determinantTrace (LieSubalgebra.inclusion N.levi_le x) +
      (R).determinant.differential (N.relativeLeviInParabolic x) := by
  letI := (R).radical_finite
  let a₁ := Q₁.radicalAction (LieSubalgebra.inclusion Q₁.levi_le_parabolic x)
  let a₂ := Q₂.radicalAction (LieSubalgebra.inclusion Q₂.levi_le_parabolic
    (LieSubalgebra.inclusion N.levi_le x))
  let ar := (R).radical.action (N.relativeLeviInParabolic x)
  have h₂ (v : Q₂.u) : a₁ (E (v, 0)) = E (a₂ v, 0) := by
    apply Subtype.ext
    change (a₁ (E (v, 0)) : 𝔤) = (E (a₂ v, 0) : 𝔤)
    dsimp only [a₁]
    rw [Q₁.radical_lie, radicalSum_apply, radicalSum_apply, map_zero, add_zero, add_zero]
    exact (Q₂.radical_lie (LieSubalgebra.inclusion Q₂.levi_le_parabolic
      (LieSubalgebra.inclusion N.levi_le x)) v).symm
  have hr (v : (R).radical.V) : a₁ (E (0, v)) = E (0, ar v) := by
    apply Subtype.ext
    change (a₁ (E (0, v)) : 𝔤) = (E (0, ar v) : 𝔤)
    dsimp only [a₁]
    rw [Q₁.radical_lie, radicalSum_apply, radicalSum_apply, ZeroMemClass.coe_zero, zero_add, zero_add]
    change ⁅(x : 𝔤), ((R).radicalEmbedding v : 𝔤)⁆ = ((R).radicalEmbedding (ar v) : 𝔤)
    exact (congrArg Subtype.val ((R).radical_action (N.relativeLeviInParabolic x) v)).symm
  have htr := (filtered_determinant_trace E a₁ a₂ ar h₂ (fun v ↦ by
    rw [hr, (E).symm_apply_apply])).2
  have hdet : (R).determinant.differential (N.relativeLeviInParabolic x) =
      LinearMap.trace ℂ (R).radical.V ar := by
    exact pairDeterminantCharacter_one_apply (R).radical (N.relativeLeviInParabolic x)
  rw [hdet]
  exact htr

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) (a : C.Weight)
  (ha : C.Dominant (fun _ ↦ True) a) (hne : a ≠ 0) (h : C.ContainsLambdaAParabolic a)

local notation "R" => C.projectedParameterParabolic a ha hne
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "N" => C.projectedNestedParabolic a ha hne h hp hc

/-- Both normalizing characters for the projected stage are determined by
the actual nested radical decomposition. -/
theorem projectedNestedParabolic_determinants :
    (R).determinantCharacter = (N).relative.compact.coordinate Q.determinantCharacter *
        ((N).relative.determinant.value : C.projectedParameterCompactStabilizer a) ∧
    ∀ x : (R).l, (R).determinantTrace x = Q.determinantTrace (LieSubalgebra.inclusion (N).levi_le x) +
      (N).relative.determinant.differential ((N).relativeLeviInParabolic x) := by
  have hsum := C.projectedParameterRadical_split a ha hne h
  have hu : Q.u ≤ (R).u := by
    change Q.u.toSubmodule ≤ (R).u.toSubmodule
    rw [hsum]
    exact le_sup_left
  exact ⟨(N).determinantCharacter_stages hu hsum hp, (N).determinantTrace_stages hu hsum⟩

end ClassicalFPP.BottomLayerCartan
