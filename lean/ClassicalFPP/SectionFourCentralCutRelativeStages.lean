import AlgebraicFPP.Symplectic.CentralRadicalEquiv
import AlgebraicFPP.Symplectic.CentralStageGeometry
import AlgebraicFPP.Symplectic.RelativeRadicalImage
import AlgebraicFPP.Symplectic.RelativeInflationPoint

/-! The actual nilradical and normalized inflation at the central stage. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Matrix WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option autoImplicit false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)

local notation "d" => signedContent μ
local notation "c" => centralContentValue ∘ d
local notation "m" => centralContentIntermediateValue ∘ d
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => centralContentFactorWeight μ
local notation "e" => zeroFirstProductAxes c
local notation "k" => (nonzeroContentIndexSet c).card
local notation "S" => originalGradedLevi k (c ∘ (e).symm ∘ Sum.inr)
local notation "L" => originalGradedLevi n c
local notation "G" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G₀" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "E" => zeroFactorProductLieEquiv c
local notation "ιCartan" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
local notation "Hs" => originalNativeFullCartanParameter n m
local notation "H₀" => originalNativeFullCartanParameter r (signedContent ν)
local notation "T" => (LieAlgebra.ad ℂ L ((ιCartan) (Hs)))
local notation "T₀" => originalCompactGradingAction r (signedContent ν)
local notation "Tm" => originalCompactGradingAction n m
local notation "P₀" => originalGradedParabolic r (signedContent ν)
local notation "N₀" => originalGradedRadical r (signedContent ν)
local notation "P" => (originalGradedParabolic n m).comap (L).incl
local notation "relativeRadical" => (originalGradedRadical n m).comap (L).incl
local notation "A₀" => compactLeviCoordinateAlgebra r (c ∘ (e).symm ∘ Sum.inl)
local notation "Aₑ" => compactLeviCoordinateAlgebra k (c ∘ (e).symm ∘ Sum.inr)
local notation "Bc" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Bprod" => ℂ ⊗[ℝ] (A₀ ⊗[ℝ] Aₑ)
local notation "P₀K" => originalGradedLeviPair r (c ∘ (e).symm ∘ Sum.inl)
local notation "PₑK" => originalGradedLeviPair k (c ∘ (e).symm ∘ Sum.inr)
local notation "Z" => zeroGradeLieEquiv (c ∘ (e).symm ∘ Sum.inl)
  (zeroFirstProductAxes_zero_grading c)
local notation "coarseCoordinates" => compactLeviProductComplexHopfEquiv c (e)
  (fun i j hij ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs hij))
section ActualStage
variable (hc : centralContentValue ∘ signedContent μ ≠ (0 : Fin n → ℝ))
local notation "R" => (centralContentIntermediateNestedData μ hμ hc).relative
local notation "Bm" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n m
local notation "c₀" => c ∘ (e).symm ∘ Sum.inl
local notation "m₀" => m ∘ (e).symm ∘ Sum.inl
local notation "K₀" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r
local notation "Cmid" => compactLeviProductComplexHopfEquiv m (e)
  (centralIntermediateCompact_separation μ)
local notation "Ic" => originalCompactProductLeftCoordinate n c (e) (coarseCoordinates)
local notation "Im" => originalCompactProductLeftCoordinate n m (e) (Cmid)
local notation "Zc" => zeroGradeCoordinateEquiv c₀ (zeroFirstProductAxes_zero_grading c)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- At every point of the actual relative compact group, the action
on the nilradical is obtained from the central adjoint action. The
point in the central compact group is the first entry of the image
of the original point in the coarse compact group. -/
theorem centralContentIntermediate_actualRadical_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    let q := (p.comp (R).compact.coordinate.toAlgHom).comp (coarseCoordinates).symm.toAlgEquiv.toAlgHom
    let q₀ := q.comp (productCoordinateInl A₀ Aₑ).toAlgHom
    let x := (centralContentIntermediate_actualRadicalEquiv μ hμ hc v).val
    (R).radicalEmbedding (atPoint p (R).radical.coaction v) =
      (E) ((Z).symm (atPoint q₀ (P₀K).adjoint ((Z) x)), 0) := by
  intro q q₀ x
  have h := (R).radical_point_in_coordinates (C := Bprod) p v (coarseCoordinates) _
    (centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc v)
  exact h.trans (centralContentIntermediate_coarseAdjoint μ q x)

/-- The nilradical equivalence intertwines the full relative compact
action with the central action at the actual intermediate product
point. This includes every component of the compact group. -/
theorem centralContentIntermediate_actualRadical_central_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    let b := p.comp ((Im).comp (compactLeviComplexRestriction r m₀)).toAlgHom
    let U := centralContentIntermediate_actualRadicalEquiv μ hμ hc
    (U (atPoint p (R).radical.coaction v)).val =
      atPoint b (originalSymplecticCartanPair r).pairCoordinates.adjoint (U v).val := by
  intro b U
  let q₀ := ((p.comp (R).compact.coordinate.toAlgHom).comp
    (coarseCoordinates).symm.toAlgEquiv.toAlgHom).comp (productCoordinateInl A₀ Aₑ).toAlgHom
  have hq : b.comp (Zc).toBialgHom.toAlgHom = q₀ :=
    AlgHom.ext fun a ↦ congrArg p (centralContentIntermediate_centralCoordinate μ hμ hc a)
  have he : (U (atPoint p (R).radical.coaction v)).val =
      (Z).symm (atPoint q₀ (P₀K).adjoint ((Z) (U v).val)) := by
    have h := (centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc
      (atPoint p (R).radical.coaction v)).symm.trans
      (centralContentIntermediate_actualRadical_atPoint μ hμ hc p v)
    exact congrArg Prod.fst ((E).injective h)
  have ha := zeroGradePair_adjoint c₀ (zeroFirstProductAxes_zero_grading c) b (U v).val
  have hp := congrArg (fun k' ↦ atPoint k' (P₀K).adjoint ((Z) (U v).val)) hq
  exact he.trans ((congrArg (Z).symm (ha.trans hp).symm).trans ((Z).symm_apply_apply _))

def castIntermediateCompactMap {u : ℕ} {a b : Fin u → ℝ} (h : a = b)
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐc[ℂ] Bm) :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u b) →ₐc[ℂ] Bm := h ▸ f

private theorem castIntermediateCompactMap_restriction {u : ℕ} {a b : Fin u → ℝ} (h : a = b)
    (f : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐc[ℂ] Bm) :
    (castIntermediateCompactMap μ h f).comp (compactLeviComplexRestriction u b) =
      f.comp (compactLeviComplexRestriction u a) := by
  subst b
  rfl

/-- The compact inclusion of the intrinsic central fine Levi in the
intermediate Levi, on the prescribed original central axes. -/
def centralContentIntermediate_fineCompactMap :
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)) →ₐc[ℂ] Bm :=
  castIntermediateCompactMap μ (centralContentIntermediate_central μ hμ) (Im)

local notation "I₀" => centralContentIntermediate_fineCompactMap μ hμ

/-- The exterior coordinate map of the intermediate Levi uses the
same grading on the original exterior axes as the coarse Levi. -/
def centralContentIntermediate_exteriorCompactMap : (ℂ ⊗[ℝ] Aₑ) →ₐc[ℂ] Bm :=
  castIntermediateCompactMap μ (centralContentIntermediate_exterior μ)
    (originalCompactProductRightCoordinate n m (e) (Cmid))

local notation "Iₑ" => centralContentIntermediate_exteriorCompactMap μ
local notation "Lₑ" => originalCompactProductRightCoordinate n c (e) (coarseCoordinates)

/-- The exterior restriction is the identity in product coordinates. -/
theorem centralContentIntermediate_compactRestriction_exterior :
    (R).compact.coordinate.comp (Lₑ) = (Iₑ) := by
  apply DFunLike.ext
  intro a
  obtain ⟨x, rfl⟩ := compactLeviComplexRestriction_surjective k
    (c ∘ (e).symm ∘ Sum.inr) a
  let J := originalCompactProductRightCoordinate n m (e) (Cmid)
  have he := centralContentBlock_restriction c m
    (c ∘ (e).symm ∘ Sum.inr) (m ∘ (e).symm ∘ Sum.inr)
    (Sum.map (fun i ↦ (e).symm (.inr i)) (fun i ↦ (e).symm (.inr i)))
    (R).compact.coordinate (centralContentIntermediateNestedData μ hμ hc).compact_eq (Lₑ) J
    (originalCompactProductRightCoordinate_definingMatrix c (e) (coarseCoordinates)
      (compactLeviProductComplexHopfEquiv_matrix c (e)
        (fun i j h ↦ zeroFirstProductAxes_abs_disjoint c i j (congrArg abs h))))
    (originalCompactProductRightCoordinate_definingMatrix m (e) (Cmid)
      (compactLeviProductComplexHopfEquiv_matrix m (e) (centralIntermediateCompact_separation μ)))
  have hj := castIntermediateCompactMap_restriction μ (centralContentIntermediate_exterior μ) J
  exact DFunLike.congr_fun (hj.trans he).symm x

theorem productCoordinateLift_of_factors
    (A B : Type) [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    (F : (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐc[ℂ] D)
    (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] D) (g : (ℂ ⊗[ℝ] B) →ₐc[ℂ] D)
    (hf : ∀ x, F (productCoordinateInl A B x) = f x)
    (hg : ∀ y, F (productCoordinateInr A B y) = g y) :
    F = productCoordinateLift A B f g := by
  apply DFunLike.ext
  intro t
  obtain ⟨z, rfl⟩ := (productCoordinateTensorEquiv A B).surjective t
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [productCoordinateLift_tmul, productCoordinateTensorEquiv_tmul, map_mul, hf, hg]

/-- In product coordinates, the compact restriction of the relative
parabolic is restriction on the central factor and the identity on
the exterior factor, on the full rational coordinate algebras. -/
theorem centralContentIntermediate_compactRestriction_product :
    (R).compact.coordinate.comp (coarseCoordinates).symm.toBialgHom =
      productCoordinateLift A₀ Aₑ
        ((I₀).comp ((compactLeviComplexRestriction r (signedContent ν)).comp (Zc).toBialgHom))
        (Iₑ) := by
  apply productCoordinateLift_of_factors A₀ Aₑ
  · intro x
    have h := castIntermediateCompactMap_restriction μ
      (centralContentIntermediate_central μ hμ) (Im)
    exact (centralContentIntermediate_centralCoordinate μ hμ hc x).symm.trans
      (DFunLike.congr_fun h ((Zc) x)).symm
  · intro y
    exact DFunLike.congr_fun (centralContentIntermediate_compactRestriction_exterior μ hμ hc) y

local notation "U₀" => centralContentIntermediate_actualRadicalEquiv μ hμ hc
local notation "Krad" => originalGradedRadicalCoaction r (signedContent ν)

private theorem gradedRadical_inclusion_atPoint {u : ℕ} (a : Fin u → ℝ)
    (b : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra u a) →ₐ[ℂ] ℂ)
    (z : originalGradedRadical u a) :
    atPoint (b.comp (compactLeviComplexRestriction u a).toAlgHom)
      (originalSymplecticCartanPair u).pairCoordinates.adjoint z.val =
      (atPoint b (originalGradedRadicalCoaction u a) z).val := by
  exact (pairCoordinate_corestrict_atPoint (compactLeviComplexRestriction u a)
    (originalSymplecticCartanPair u).pairCoordinates.adjoint b z.val).symm.trans
    (atPoint_natural b (originalGradedRadical u a).incl.toLinearMap
      (originalGradedRadicalCoaction_adjoint u a) z)

/-- The entire compact coaction on the actual relative nilradical is
the intrinsic central compact coaction through the actual central
fine inclusion. -/
theorem centralContentIntermediate_actualRadical_fine_atPoint
    (p : Bm →ₐ[ℂ] ℂ) (v : (R).radical.V) :
    (U₀) (atPoint p (R).radical.coaction v) =
      atPoint (p.comp (I₀).toAlgHom) (Krad) ((U₀) v) := by
  have hb := castIntermediateCompactMap_restriction μ
    (centralContentIntermediate_central μ hμ) (Im)
  have hp := congrArg (fun f : K₀ →ₐc[ℂ] Bm ↦ atPoint (p.comp f.toAlgHom)
    (originalSymplecticCartanPair r).pairCoordinates.adjoint ((U₀) v).val) hb.symm
  exact Subtype.ext ((centralContentIntermediate_actualRadical_central_atPoint μ hμ hc p v).trans
    (hp.trans (gradedRadical_inclusion_atPoint (signedContent ν) (p.comp (I₀).toAlgHom) ((U₀) v))))

private theorem cut_conj_of_intertwines {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (U : V ≃ₗ[ℂ] W)
    (F : V →ₗ[ℂ] V) (H : W →ₗ[ℂ] W) (h : ∀ x, U (F x) = H (U x)) :
    U.conj F = H := by
  exact LinearMap.ext fun x ↦ (h (U.symm x)).trans (congrArg H (U.apply_symm_apply x))

/-- The compact determinant coefficient of the actual relative
nilradical is the pullback of the intrinsic central coefficient.
This is an identity of rational characters on the full compact
group. -/
theorem centralContentIntermediate_relativeRadical_determinant :
    letI := (R).radical_finite
    letI := (R).radical.coaction
    let A := (TauCeti.Comodule.coefficientMatrix (C := Bm)
      (Module.finBasis ℂ (R).radical.V)).det
    let B₀ := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r (signedContent ν)
    letI := (Krad)
    let B := (TauCeti.Comodule.coefficientMatrix (C := B₀)
      (Module.finBasis ℂ N₀)).det
    A = (I₀) B := by
  intro A B₀ B
  letI := (R).radical_finite
  apply compactLeviComplexAlgebraicPointsSeparate n m
  intro p
  let b := p.comp (I₀).toAlgHom
  let F := atPoint p (R).radical.coaction
  let H := atPoint b (Krad)
  have h := cut_conj_of_intertwines (U₀) F H
    (centralContentIntermediate_actualRadical_fine_atPoint μ hμ hc p)
  exact (det_atPoint p (R).radical.coaction).symm.trans
    ((LinearMap.det_conj F (U₀)).symm.trans
      ((congrArg LinearMap.det h).trans (det_atPoint b (Krad))))

private theorem centralContentIntermediate_parabolic_fst (X : (R).parabolic) :
    ((E).symm X.val).1 ∈ P₀ := by
  let Y : L := X.val
  have hY : Y.val ∈ originalGradedParabolic n m :=
    Eq.mp (congrArg (fun p : LieSubalgebra ℂ L ↦ Y ∈ p)
      (centralContentIntermediateNestedData μ hμ hc).parabolic_eq) X.property
  exact (centralContentIntermediate_relativeParabolic μ hμ ((E).symm Y)).mp
    (Eq.mpr (congrArg (fun z : L ↦ z.val ∈ originalGradedParabolic n m)
      ((E).apply_symm_apply Y)) hY)

private theorem centralContentIntermediate_bracket_fst (Y : L) (z : G₀) :
    ((E).symm ⁅Y, (E) (z, 0)⁆).1 = ⁅((E).symm Y).1, z⁆ := by
  rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply] <;> rfl

/-- The differential of the determinant character of the actual
relative nilradical is the central nilradical trace. The exterior
entry of a relative parabolic element contributes no trace. -/
theorem centralContentIntermediate_relativeRadical_trace (X : (R).parabolic) :
    let x := ((E).symm X.val).1
    have hx : x ∈ P₀ := centralContentIntermediate_parabolic_fst μ hμ hc X
    LinearMap.trace ℂ (R).radical.V ((R).radical.action X) =
      LinearMap.trace ℂ N₀
        ((LieAlgebra.ad ℂ G₀ x).restrict
          (fun _ hz ↦ originalGradedParabolic_lie_radical r (signedContent ν) hx hz)) := by
  intro x hx
  let U := centralContentIntermediate_actualRadicalEquiv μ hμ hc
  let A := (LieAlgebra.ad ℂ G₀ x).restrict
    (fun _ hz ↦ originalGradedParabolic_lie_radical r (signedContent ν) hx hz)
  have hi (v : (R).radical.V) : U ((R).radical.action X v) = A (U v) := by
    let Y : L := X.val
    have hv := centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc v
    have ha := centralContentIntermediate_actualRadicalEquiv_embedding μ hμ hc
      ((R).radical.action X v)
    have he : (E) ((U ((R).radical.action X v)).val, 0) = ⁅Y, (E) ((U v).val, 0)⁆ :=
      ha.symm.trans (((R).radical_action X v).trans (congrArg (fun z : L ↦ ⁅Y, z⁆) hv))
    have hfst := congrArg Prod.fst (((E).symm_apply_apply _).symm.trans (congrArg (E).symm he))
    exact Subtype.ext (hfst.trans (centralContentIntermediate_bracket_fst μ Y (U v).val))
  have hA := cut_conj_of_intertwines U ((R).radical.action X) A hi
  exact (LinearMap.trace_conj' ((R).radical.action X) U).symm.trans
    (congrArg (LinearMap.trace ℂ N₀) hA)

include hμ in
/-- The relative cohomological degree of the actual final stage is
the intrinsic degree of the central fine parabolic. -/
theorem centralContentIntermediate_relative_degree
    (h₀ : signedContent ν ≠ 0) :
    (R).degree = (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).degree := by
  let f := (L).incl.toLinearMap.comp
    ((E).toLinearEquiv.toLinearMap.comp (LinearMap.inl ℂ G₀ S))
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg Prod.fst ((E).injective (Subtype.ext h))
  let centralCompactLie := (originalSymplecticCartanPair r).k.toSubmodule
  let K := (originalSymplecticCartanPair n).k.toSubmodule
  let V₀ := (N₀).toSubmodule ⊓ centralCompactLie
  let V := ((originalGradedRadical n m).toSubmodule ⊓ (L).toSubmodule) ⊓ K
  have he : V₀.map f = V := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨(centralContentIntermediate_relativeRadical μ hμ (x, 0)).mpr ⟨hx.1, rfl⟩,
        ((E) (x, 0)).property⟩, (centralContentInclusion_compact_iff μ x).mpr hx.2⟩
    · intro hz
      let w : L := ⟨z, hz.1.2⟩
      let p := (E).symm w
      have hw : w.val ∈ originalGradedRadical n m := hz.1.1
      have hp : p.1 ∈ N₀ ∧ p.2 = 0 :=
        (centralContentIntermediate_relativeRadical μ hμ p).mp
          (Eq.mpr (congrArg (fun t : L ↦ t.val ∈ originalGradedRadical n m)
            ((E).apply_symm_apply w)) hw)
      have hzw : f p.1 = z := by
        change ((E) (p.1, 0)).val = w.val
        rw [← hp.2, Prod.eta]
        exact congrArg Subtype.val ((E).apply_symm_apply w)
      refine ⟨p.1, ⟨hp.1, (centralContentInclusion_compact_iff μ p.1).mp ?_⟩, hzw⟩
      change f p.1 ∈ K
      rw [hzw]
      exact hz.2
  have hA := (centralContentIntermediateNestedData μ hμ hc).relative_degree_eq_embedded
    (compactCoordinateAlgebraicPointsSeparate n)
  change (R).degree = Module.finrank ℂ V at hA
  change (R).degree = Module.finrank ℂ V₀
  rw [hA, ← he]
  exact (Submodule.equivMapOfInjective f hf V₀).finrank_eq.symm

/-- The actual relative determinant character has exactly the
intrinsic central compact coefficient and the intrinsic central
infinitesimal character under the parabolic inclusion. -/
theorem centralContentIntermediate_determinant_normalization (h₀ : signedContent ν ≠ 0) :
    let Q₀ := originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀
    ((R).determinant.value : Bm) = (I₀) Q₀.determinantCharacter ∧
    ∀ X : (R).parabolic,
      let x := ((E).symm X.val).1
      have hx : x ∈ P₀ := centralContentIntermediate_parabolic_fst μ hμ hc X
      (R).determinant.differential X =
        Q₀.determinantTrace (Q₀.projection ⟨x, hx⟩) := by
  intro Q₀
  constructor
  · exact (pow_one (pairDeterminantCoefficient (R).radical)).trans
      (centralContentIntermediate_relativeRadical_determinant μ hμ hc)
  · intro X x hx
    have h := centralContentIntermediate_relativeRadical_trace μ hμ hc X
    change LinearMap.trace ℂ (R).radical.V ((R).radical.action X) =
      LinearMap.trace ℂ Q₀.u (Q₀.radicalAction ⟨x, hx⟩) at h
    have h₁ (t : ℂ) : ((1 : ℕ) : ℂ) * t = t := by rw [Nat.cast_one, one_mul]
    exact (h₁ (LinearMap.trace ℂ (R).radical.V ((R).radical.action X))).trans
      (h.trans (Q₀.trace_radicalAction_eq_trace_levi ⟨x, hx⟩))

/-- Normalized inflation in the relative stage multiplies the compact
action by the intrinsic central determinant. -/
theorem centralContentIntermediate_normalizedInflation_atPoint
    (h₀ : signedContent ν ≠ 0)
    (W : Representations.{0} (originalGradedLeviPair n m)) (p : Bm →ₐ[ℂ] ℂ) (v : W.V) :
    let Q₀ := originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀
    atPoint p ((R).normalizedInflationFunctor.obj W).coaction v =
      (p.comp (I₀).toAlgHom) Q₀.determinantCharacter • atPoint p W.coaction v := by
  intro Q₀
  exact ((R).normalized_point W p v).trans
    (congrArg (fun a : Bm ↦ p a • atPoint p W.coaction v)
      (centralContentIntermediate_determinant_normalization μ hμ hc h₀).1)

/-- The middle degree of the intermediate parabolic splits into the
central-cut degree and the intrinsic central degree. -/
theorem centralContentIntermediate_degree_add (h₀ : signedContent ν ≠ 0) :
    (contentTransformParabolic n μ hμ centralContentIntermediateValue
      centralContentIntermediateValue_monotone centralContentIntermediateValue_odd
      (centralContentIntermediate_ne_zero μ hc)).degree =
      (centralContentParabolic n μ hμ hc).degree +
        (originalContentParabolic r ν (centralContentFactorWeight_antitone μ hμ) h₀).degree := by
  have he : centralContentValue ∘ m = c := funext fun a ↦ centralContentValue_intermediate (d a)
  have hle : originalGradedRadical n c ≤ originalGradedRadical n m := by
    simpa only [he] using originalGradedRadical_contentTransform_le n m centralContentValue
      centralContentValue_monotone centralContentValue_odd
  have hsplit : (originalGradedRadical n m).toSubmodule =
      (originalGradedRadical n c).toSubmodule ⊔
        ((originalGradedRadical n m).toSubmodule ⊓ (L).toSubmodule) := by
    simpa only [he] using originalGradedRadical_contentTransform_split n m centralContentValue
      centralContentValue_monotone centralContentValue_odd
  have h := (centralContentIntermediateNestedData μ hμ hc).degree_add
    (compactCoordinateAlgebraicPointsSeparate n) hle hsplit
  exact h.trans (congrArg (fun j ↦ (centralContentParabolic n μ hμ hc).degree + j)
    (centralContentIntermediate_relative_degree μ hμ hc h₀))

end ActualStage

end ClassicalFPP.SectionFour
