import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.SectionFourCentralSplitCoordinates
import ClassicalFPP.SectionFourCentralRealSplitCoordinates
import ClassicalFPP.SectionFourSignPieri
import ClassicalFPP.SectionFourDeformation

/-! The moving sign axes in the prescribed central ordinary inducing datum. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.OrdinaryInduction
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- The exterior multiplication value for a set of real line factors.
`P` labels one isotropic vector in each plane, `axis` labels the real lines,
and `S` consists of the sign lines. The complementary lines occur in the
first exterior monomial. Only the line factors with exponent at least `h`
are used in the sum. -/
def movingSignExteriorValue {I L V : Type} [Fintype L] [LinearOrder I]
    [AddCommGroup V] [Module ℂ V] (B : Module.Basis I ℂ V)
    (P : Finset I) (axis : L ↪ I) (S : Finset L) (x : L → ℝ) (h : ℝ) :
    ExteriorAlgebra ℂ V ⊗[ℂ] ExteriorAlgebra ℂ V :=
  ∑ i ∈ (Finset.univ.filter (fun q ↦ h ≤ x q)).map axis,
    exteriorPieriOperator (B.ExteriorAlgebra {i}) (B.ExteriorAlgebra {i})
      (B.ExteriorAlgebra (P ∪ ((Finset.univ \ S).map axis)) ⊗ₜ[ℂ] B.ExteriorAlgebra P)

/-- A sign line that moves gives a nonzero value of the exterior
multiplication map. The plane and line labels may be in any order. -/
theorem movingSignExteriorValue_ne_zero {I L V : Type} [Fintype L] [LinearOrder I]
    [AddCommGroup V] [Module ℂ V] (B : Module.Basis I ℂ V)
    (P : Finset I) (axis : L ↪ I) (S : Finset L) (x : L → ℝ) (h : ℝ)
    (hP : ∀ q, axis q ∉ P) (hmove : ∃ q ∈ S, h ≤ x q) :
    movingSignExteriorValue B P axis S x h ≠ 0 := by
  obtain ⟨q, hqS, hqx⟩ := hmove
  refine signPieriOperator_moving_value_ne_zero B _ _ _
    ⟨axis q, Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩, rfl⟩,
      ?_, hP q⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with hp | ht
  · exact hP q hp
  · obtain ⟨i, hi, he⟩ := Finset.mem_map.mp ht
    have hnot := (Finset.mem_sdiff.mp hi).2
    exact hnot (axis.injective he ▸ hqS)

/-- The plane labels are the first entries of the paired axes. -/
def signPositivePlaneAxes (r s : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun i ↦ i.val < s)

/-- The actual unpaired axes in the real mixed Cartan. -/
def signOrdinaryLineAxis {r : ℕ} (s : ℕ) (hs : 2 * s ≤ r) :
    centralOrdinaryLineIndices (n := r) s ↪ Fin r where
  toFun q := (centralOrdinaryLineAxis s hs q).val
  inj' := by
    intro p q he
    have h := congrArg Fin.val he
    exact Subtype.ext (Fin.ext h)

theorem signOrdinaryLineAxis_not_mem {r : ℕ} (s : ℕ) (hs : 2 * s ≤ r)
    (q : centralOrdinaryLineIndices (n := r) s) :
    signOrdinaryLineAxis s hs q ∉ signPositivePlaneAxes r s := by
  intro h
  exact (not_lt_of_ge q.property) (Finset.mem_filter.mp h).2

section PositivePlaneCount

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "F" => (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "L" => centralOrdinaryLineIndices (n := r) s

/-- Evaluate the ordinary parameter on the split element that is one on
the chosen factor and zero on all the other factors. On a plane this is
the parameter of the positive scalar matrix in that plane. -/
def centralSignSplitCoordinate (ν : Module.Dual ℂ (G).splitSpace) (q : Fin (r - s)) : ℂ :=
  ν (centralOriginalRealSplitElement s hs hpos η hη hlen hform
    ((centralSplitFunctionEquiv s hs).symm (Pi.single q 1)))

/-- The scalar entry of the split matrix on the chosen factor, in the
same mixed Cartan used to define the ordinary inducing datum. -/
def centralSignSplitProjection (q : Fin (r - s)) : Module.Dual ℂ (G).splitSpace where
  toFun X :=
    let i : Fin r ⊕ Fin r := Sum.inl (centralSplitAxisRepresentative s q)
    (centralRealSplitCoordinates s hs X.val.val).val i i
  map_add' X Y := by
    change (centralRealSplitCoordinates s hs (X.val.val + Y.val.val)).val _ _ = _
    rw [map_add]
    rfl
  map_smul' c X := by
    change (centralRealSplitCoordinates s hs (c • X.val.val)).val _ _ = _
    rw [map_smul]
    rfl

theorem centralSignSplitCoordinate_projection (p q : Fin (r - s)) :
    centralSignSplitCoordinate hs hpos η hη hlen hform
      (centralSignSplitProjection hs hpos η hη hlen hform p) q = if p = q then 1 else 0 := by
  let d := (centralSplitFunctionEquiv s hs).symm (Pi.single q (1 : ℝ))
  change (centralRealSplitCoordinates s hs
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val
        (Sum.inl (centralSplitAxisRepresentative s p))
        (Sum.inl (centralSplitAxisRepresentative s p)) = _
  rw [centralRealSplitCoordinates_split]
  have hd : d.val (centralSplitAxisRepresentative s p) =
      (Pi.single q (1 : ℝ) : Fin (r - s) → ℝ) p :=
    congrFun ((centralSplitFunctionEquiv s hs).apply_symm_apply (Pi.single q (1 : ℝ))) p
  rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
  change ((d.val (centralSplitAxisRepresentative s p) : ℝ) : ℂ) = _
  rw [hd]
  by_cases h : p = q <;> simp [h]

/-- The direction of the deformation is the sum of the scalar
evaluations at the selected real lines. -/
def centralMovingLineDirection (E : Finset L) : Module.Dual ℂ (G).splitSpace :=
  ∑ q ∈ E, centralSignSplitProjection hs hpos η hη hlen hform q.val

theorem centralSignSplitCoordinate_add_movingLineDirection
    (ν : Module.Dual ℂ (G).splitSpace) (E : Finset L) (v : ℂ) (q : Fin (r - s)) :
    centralSignSplitCoordinate hs hpos η hη hlen hform
        (ν + v • centralMovingLineDirection hs hpos η hη hlen hform E) q =
      centralSignSplitCoordinate hs hpos η hη hlen hform ν q +
        (if q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ then v else 0) := by
  have he : centralSignSplitCoordinate hs hpos η hη hlen hform
      (centralMovingLineDirection hs hpos η hη hlen hform E) q =
      if q ∈ E.map ⟨Subtype.val, Subtype.val_injective⟩ then 1 else 0 := by
    unfold centralMovingLineDirection
    unfold centralSignSplitCoordinate
    rw [LinearMap.sum_apply]
    change (∑ p ∈ E, centralSignSplitCoordinate hs hpos η hη hlen hform
      (centralSignSplitProjection hs hpos η hη hlen hform p.val) q) = _
    simp_rw [centralSignSplitCoordinate_projection]
    let e : L ↪ Fin (r - s) := ⟨Subtype.val, Subtype.val_injective⟩
    calc
      (∑ p ∈ E, if p.val = q then (1 : ℂ) else 0) = ∑ p ∈ E.map e,
          if p = q then 1 else 0 := by rw [Finset.sum_map]; rfl
      _ = _ := Finset.sum_ite_eq' _ _ _
  unfold centralSignSplitCoordinate at he ⊢
  rw [LinearMap.add_apply, LinearMap.smul_apply, he]
  split_ifs <;> simp

/-- The prescribed quotient of Lemma 4.4 and the exterior nonvanishing
use the same sign subset and the same ordinary continuous parameter. -/
theorem centralPlane_sign_exterior_of_inducingDatum

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (hY : CentralPlaneInducingDatum hs hpos η hη hlen hform Y) :
    ∃ (J : SRV.InductionGeometry (G) (O) (T)) (Z : Representations.{0} J.leviPair)
      (S : Finset L) (ν : Module.Dual ℂ (G).splitSpace),
      (centralOriginalInductionGeometry s hs hpos η hη hlen hform).SameCompactRestrictions J ∧
      S.card = j ∧ J.IsDominant ν ∧
      (∀ q, (centralSignSplitCoordinate hs hpos η hη hlen hform ν q).im = 0) ∧
      Nonempty (DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (LinearLeviCoordinates.plane (F) (P) (centralLinearLeviCoordinates s hs hpos η hη hlen hform))
        (centralLinearLeviCoordinates s hs hpos η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν) ∧
      ∀ (h : ℝ) (B : Module.Basis (Fin r) ℂ (Fin r → ℂ)),
        let x := fun q : L ↦ (centralSignSplitCoordinate hs hpos η hη hlen hform ν q.val).re
        (∃ q ∈ S, h ≤ x q) → 0 < j ∧
          movingSignExteriorValue B (signPositivePlaneAxes r s) (signOrdinaryLineAxis s hs) S x h ≠ 0 := by
  obtain ⟨J, hJ, Z, S, ν, hS, hν, hreal, hplane, hquot⟩ := hY
  refine ⟨J, Z, S, ν, hJ, hS, hν, ?_, hplane, hquot, ?_⟩
  · intro q
    exact hreal _ _ rfl
  · intro h B
    dsimp only
    intro hmove
    obtain ⟨q, hq, hqx⟩ := hmove
    refine ⟨hS ▸ Finset.card_pos.mpr ⟨q, hq⟩, ?_⟩
    exact movingSignExteriorValue_ne_zero B _ _ S _ h
      (signOrdinaryLineAxis_not_mem s hs) ⟨q, hq, hqx⟩

end PositivePlaneCount

/-- The spectral gap keeps all moving–fixed line parameters above one,
keeps both moving–fixed plane parameters above three halves, and keeps
the odd end parameter positive. For a plane, `t` is the parameter per
diagonal entry, with infinitesimal coordinates `t ± 1/2`. -/
theorem moving_sign_line_parameter_bounds {ℓ h x y t v : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hx : h ≤ x) (hv : 0 ≤ v)
    (hy : |y| ≤ ℓ) (ht : |t| + 1 / 2 ≤ ℓ) :
    0 < x + v ∧ 1 < x + v - y ∧ 1 < x + v + y ∧
      3 / 2 < x + v - t ∧ 3 / 2 < x + v + t := by
  obtain ⟨_, ht₁, ht₂, hy₁, hy₂, hp⟩ :=
    moving_trivial_line_bounds (m := 0) (k := 2) hℓ hgap hx hv
      (by simpa using hℓ) (by norm_num; exact ht) hy
  norm_num at ht₁ ht₂
  exact ⟨hp, hy₁, hy₂, ht₁, ht₂⟩

/-- Simultaneous movement fixes differences within the moving set. -/
theorem moving_sign_line_difference (x y v : ℝ) :
    (x + v) - (y + v) = x - y := by ring

/-- In the zero-plane case, the deformation direction is the sum of the
coordinate functionals at the moving lines of the actual minimal parabolic. -/
def zeroMovingLineDirection {r : ℕ} (E : Finset (Fin r)) : Module.Dual ℂ (Fin r → ℂ) :=
  ∑ q ∈ E, LinearMap.proj q

theorem zeroSplitCoordinate_add_movingLineDirection {r : ℕ}
    (ν : Module.Dual ℂ (Fin r → ℂ)) (E : Finset (Fin r)) (v : ℂ) (q : Fin r) :
    ZeroFinePrincipalData.splitCoordinate (ν + v • zeroMovingLineDirection E) q =
      ZeroFinePrincipalData.splitCoordinate ν q + (if q ∈ E then v else 0) := by
  have he : zeroMovingLineDirection E (Pi.single q 1) = if q ∈ E then 1 else 0 := by
    rw [zeroMovingLineDirection, LinearMap.sum_apply]
    simp only [LinearMap.proj_apply, Pi.single_apply, Finset.sum_ite_eq']
  unfold ZeroFinePrincipalData.splitCoordinate
  rw [LinearMap.add_apply, LinearMap.smul_apply, he]
  split_ifs <;> simp

/-- For the purely minimal real parabolic the paired exterior monomial
has degree zero. The set of active sign lines is computed directly from
the split coordinates of the prescribed quotient parameter. -/
theorem zeroPlane_sign_exterior_of_inducingDatum {r j b : ℕ}
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * 0 + j + b = r)
    (hform : ∀ i, η i = if i.val < 0 + j then 1 else if i.val < 0 + j + b then 0 else -1)
    (hInd : CentralNormalInductionStatement η hη hlen hform)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible) (hδlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0) :
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal
          (zeroFineSignModule (zeroSignCartanPair r)
            (∏ i ∈ S.val, Multiplicative.ofAdd (Pi.single i 1))) ν) ∧
      ∀ (h : ℝ) (B : Module.Basis (Fin r) ℂ (Fin r → ℂ)),
        let x := fun i ↦ (ZeroFinePrincipalData.splitCoordinate ν i).re
        (∃ q ∈ S.val, h ≤ x q) → 0 < j ∧
          movingSignExteriorValue B ∅ (Function.Embedding.refl (Fin r)) S.val x h ≠ 0 := by
  have hdata := hInd Y δ hY hδlow hδ ψ hψ hreal
  simp only [Nat.lt_irrefl, dite_false] at hdata
  obtain ⟨S, ν, hν, hνreal, hquot⟩ := hdata
  refine ⟨S, ν, hν, hνreal, hquot, ?_⟩
  intro h B
  dsimp only
  intro hmove
  obtain ⟨q, hq, hqx⟩ := hmove
  refine ⟨S.property ▸ Finset.card_pos.mpr ⟨q, hq⟩, ?_⟩
  exact movingSignExteriorValue_ne_zero B _ _ _ _ h (fun _ ↦ Finset.notMem_empty _) ⟨q, hq, hqx⟩

end ClassicalFPP.SectionFour
