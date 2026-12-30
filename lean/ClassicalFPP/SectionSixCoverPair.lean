import AlgebraicFPP.ProductPresentation
import ClassicalFPP.SectionSixCoverHopf
import ClassicalFPP.SectionSixRationalHalfDeterminant
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! The determinant double cover as an algebraic pair. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.DeterminantRoot

open SectionFour WithConv Bialgebra
open ABPTV SectionTen Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped RingTheory.LinearMap
attribute [local instance] hopf

section Transport

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

/-- Extension of a coordinate isomorphism to the two quadratic algebras,
taking the chosen square root to the chosen square root. -/
private def coverEquiv (a : GroupLike ℂ A) (b : GroupLike ℂ B)
    (e : A ≃ₐc[ℂ] B) (he : e a.val = b.val) :
    Ring a.val ≃ₐc[ℂ] Ring b.val := by
  let f := lift a.val ((incl b.val).comp e.toAlgEquiv.toAlgHom) (z b.val)
    (by rw [z_sq, AlgHom.comp_apply]; exact congrArg (incl b.val) he.symm)
  let g := lift b.val ((incl a.val).comp e.symm.toAlgEquiv.toAlgHom) (z a.val)
    (by rw [z_sq, AlgHom.comp_apply]; exact congrArg (incl a.val) ((e.symm_apply_apply a.val).symm.trans (congrArg e.symm he)))
  have hf (x) : f (incl a.val x) = incl b.val (e x) := lift_incl _ _ _ _ x
  have hg (x) : g (incl b.val x) = incl a.val (e.symm x) := lift_incl _ _ _ _ x
  have hu : f (z a.val) = z b.val := lift_z _ _ _ _
  have hv : g (z b.val) = z a.val := lift_z _ _ _ _
  have gf : g.comp f = AlgHom.id ℂ (Ring a.val) := by
    apply hom_ext
    · intro x
      rw [AlgHom.comp_apply, hf, hg, e.symm_apply_apply, AlgHom.id_apply]
    rw [AlgHom.comp_apply, hu, hv, AlgHom.id_apply]
  have fg : f.comp g = AlgHom.id ℂ (Ring b.val) := by
    apply hom_ext
    · intro x
      rw [AlgHom.comp_apply, hg, hf, e.apply_symm_apply, AlgHom.id_apply]
    rw [AlgHom.comp_apply, hv, hu, AlgHom.id_apply]
  let r := (coordinate b).comp e.toBialgHom
  have hr (x) : f (coordinate a x) = r x := hf x
  refine BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom f g fg gf) ?_ ?_
  · apply hom_ext
    · intro x
      change Coalgebra.counit (R := ℂ) (f (coordinate a x)) =
        Coalgebra.counit (R := ℂ) (coordinate a x)
      rw [hr, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
    change Coalgebra.counit (R := ℂ) (f (z a.val)) = Coalgebra.counit (R := ℂ) (z a.val)
    rw [hu, (group_like b).counit_eq_one, (group_like a).counit_eq_one]
  apply hom_ext
  · intro x
    change TensorProduct.map f.toLinearMap f.toLinearMap
      (Coalgebra.comul (coordinate a x)) = Coalgebra.comul (f (coordinate a x))
    have h : f.toLinearMap.comp (coordinate a).toLinearMap = r.toLinearMap :=
      LinearMap.ext hr
    rw [hr, ← CoalgHomClass.map_comp_comul_apply (coordinate a),
      ← CoalgHomClass.map_comp_comul_apply r, TensorProduct.map_map]
    exact congrArg (fun l : A →ₗ[ℂ] Ring b.val ↦ TensorProduct.map l l (Coalgebra.comul x)) h
  change TensorProduct.map f.toLinearMap f.toLinearMap
    (Coalgebra.comul (z a.val)) = Coalgebra.comul (f (z a.val))
  rw [hu, (group_like a).comul_eq_tmul_self, (group_like b).comul_eq_tmul_self,
    TensorProduct.map_tmul]
  exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) hu hu

end Transport

section Mean

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] (a : GroupLike ℂ B)
local notation "U" => Ring a.val

/-- The projection to the constant coefficient is averaging over the
kernel of order two. It commutes with left translation. -/
private theorem cover_reductive (hB : AlgebraicPointsSeparate B)
    (h : IsLinearlyReductive.{0} B) : IsLinearlyReductive.{0} (U) := by
  have hs : AlgebraicPointsSeparate (U) :=
    separates a.val a.isGroupLikeElem_val.isUnit hB
  let avg : (U) →ₗ[ℂ] B := (QuadraticAlgebra.reₗ a.val 0).restrictScalars ℂ
  have hc (x : B) : avg (coordinate a x) = x := rfl
  have hz (x : B) : avg (coordinate a x * z a.val) = 0 := by
    change (algebraMap B (U) x * QuadraticAlgebra.omega).re = 0
    simp [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.omega]
  refine reductive_of_mean hB hs (pointPullback (coordinate a)) avg rfl ?_ h
  intro k t
  have hi (x : B) : leftTranslate k (coordinate a x) =
      coordinate a (leftTranslate (pointPullback (coordinate a) k) x) := by
    apply hs
    intro p
    let l : Points (U) := toConv p
    change l.ofConv (leftTranslate k _) =
      (pointPullback (coordinate a) l).ofConv (leftTranslate _ _)
    rw [leftTranslate_eval, leftTranslate_eval, ← map_mul]
    rfl
  have hu : leftTranslate k (z a.val) = k.ofConv (z a.val) • z a.val := by
    change LinearMap.tensorComponent k.ofConv.toLinearMap
      (TensorProduct.comm ℂ (U) (U) (Coalgebra.comul (z a.val))) = _
    rw [(group_like a).comul_eq_tmul_self, TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul]
    rfl
  have hm (x y : U) : leftTranslate k (x*y) = leftTranslate k x * leftTranslate k y := by
    apply hs
    intro p
    let l : Points (U) := toConv p
    change l.ofConv (leftTranslate k _) = l.ofConv (_ * _)
    rw [leftTranslate_eval k l (x*y), map_mul (k*l).ofConv, map_mul l.ofConv,
      leftTranslate_eval, leftTranslate_eval]
  conv_lhs => rw [decompose a.val t]
  change avg (leftTranslate k (coordinate a t.re + coordinate a t.im * z a.val)) =
    leftTranslate (pointPullback (coordinate a) k) t.re
  rw [map_add, map_add, hm, hi, hi, hu, mul_smul_comm, map_smul, hc, hz, smul_zero, add_zero]

end Mean

universe u
variable {D g : Type u} [CommRing D] [HopfAlgebra ℂ D] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates D g} [R : P.Presentation] (χ : PairCharacter P)

local notation "T" => Ring χ.value.val

/-- The covering compact group is defined by the original rational
character. The Lie algebra of the ambient group is unchanged. -/
def pair : GKCoordinates (T) g :=
  coordinateRestrictedPair P (coordinate χ.value)

def projection : GKCoordinates.CompactRestriction P (pair χ) :=
  coordinatePairRestriction P (coordinate χ.value)

def root : GroupLike ℂ (T) := ⟨z χ.value.val, group_like χ.value⟩

theorem root_sq : (root χ : T) ^ 2 = (projection χ).coordinate (χ.value : D) :=
  z_sq χ.value.val

/-- A complex point of the cover is exactly a point of the base together
with a choice of the indicated square root. -/
def points : ((T) →ₐ[ℂ] ℂ) ≃ {p : (D →ₐ[ℂ] ℂ) × ℂ // p.2 ^ 2 = p.1 χ.value.val} where
  toFun p := ⟨(p.comp (projection χ).coordinate.toAlgHom, p (root χ : T)), by
    exact (map_pow p (root χ : T) 2).symm.trans (congrArg p (root_sq χ))⟩
  invFun p := lift χ.value.val p.val.1 p.val.2 p.property
  left_inv p := by
    apply hom_ext
    · intro d
      rw [lift_incl]
      rfl
    rw [lift_z]
    rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply AlgHom.ext
      intro x
      exact lift_incl χ.value.val p.val.1 p.val.2 p.property x
    exact lift_z χ.value.val p.val.1 p.val.2 p.property

theorem point_surjective (k : D →ₐ[ℂ] ℂ) :
    ∃ p : (T) →ₐ[ℂ] ℂ, p.comp (projection χ).coordinate.toAlgHom = k := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (k χ.value.val) (n := 2) (by decide)
  exact ⟨lift χ.value.val k w hw, AlgHom.ext fun x ↦ lift_incl _ _ _ hw x⟩

def minusPoint : (T) →ₐ[ℂ] ℂ :=
  lift χ.value.val (counitAlgHom ℂ D) (-1) (by
    rw [neg_sq, one_pow]
    exact χ.value.isGroupLikeElem_val.counit_eq_one.symm)

theorem minusPoint_projection :
    (minusPoint χ).comp (projection χ).coordinate.toAlgHom = counitAlgHom ℂ D := by
  apply AlgHom.ext
  intro x
  change minusPoint χ (incl χ.value.val x) = _
  rw [minusPoint, lift_incl]

theorem minusPoint_root : minusPoint χ (root χ : T) = -1 := by
  change minusPoint χ (z χ.value.val) = _
  rw [minusPoint, lift_z]

def half : PairCharacter (pair χ) :=
  squareRootPairCharacter (projection χ) χ (root χ) (root_sq χ)


/-- The differential of the double covering is injective. On the
additional generator its value is half the differential of the character. -/
private theorem cover_injective : Function.Injective (pair χ).inclusion := by
  intro X Y he
  have ht : coordinateTangentMap (coordinate χ.value) X =
      coordinateTangentMap (coordinate χ.value) Y := R.injective he
  have h (d : D) : tangentFunctional (T) X (incl χ.value.val d) =
      tangentFunctional (T) Y (incl χ.value.val d) := by
    have e := congrArg (fun t ↦ tangentFunctional D t d) ht
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional] at e
    exact e
  have hu : tangentFunctional (T) X (z χ.value.val) =
      tangentFunctional (T) Y (z χ.value.val) := by
    have e := h χ.value.val
    rw [← z_sq] at e
    change tangentFunctional (T) X ((root χ : T) ^ 2) =
      tangentFunctional (T) Y ((root χ : T) ^ 2) at e
    rw [tangentFunctional_groupLike_pow, tangentFunctional_groupLike_pow] at e
    exact mul_left_cancel₀ (by norm_num : ((2 : ℕ) : ℂ) ≠ 0) e
  apply tangentFunctional_injective
  ext t
  rw [decompose χ.value.val t, map_add, map_add, tangentFunctional_mul,
    tangentFunctional_mul, h, h, hu]

/-- The compact action on the Lie algebra is the pullback of the given
action. The coordinate algebra of the cover is obtained by adjoining
the same square root to the coordinate algebra of the given pair. -/
instance coverPresentation : (pair χ).Presentation := by
  letI := R.pair.finite
  letI := R.pair.group.finiteType
  let b : GroupLike ℂ R.pair.group.Coord :=
    ⟨R.coord χ.value.val, χ.value.isGroupLikeElem_val.map R.coord.toBialgHom⟩
  letI : HopfAlgebra ℂ (Ring b.val) := hopf b
  letI : Algebra.FiniteType ℂ (Ring b.val) :=
    Algebra.FiniteType.trans R.pair.group.finiteType
      (inferInstanceAs (Algebra.FiniteType R.pair.group.Coord (Ring b.val)))
  have hr := cover_reductive b (canonicalPresentation R.pair).separates
    (canonicalPresentation R.pair).linearReductivity
  have hs : AlgebraicPointsSeparate (T) :=
    separates _ χ.value.isGroupLikeElem_val.isUnit R.separates
  refine presentationOfEquiv (pair χ) (coverEquiv χ.value b R.coord rfl) hr
    (cover_injective χ) ?_ ?_ ?_
  · exact corestrict_preserves_bracket P.adjoint R.preservesBracket (coordinate χ.value)
  · intro X x
    change LinearMap.tensorComponent (tangentFunctional (T) X)
      (TensorProduct.map LinearMap.id (coordinate χ.value).toCoalgHom.toLinearMap
        (P.adjoint.coact x)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional]
    exact R.adjoint_differential (coordinateTangentMap (coordinate χ.value) X) x
  · intro p X
    let r := coordinate χ.value
    change atPoint p.ofConv (coordinateRestrictedPair P r).adjoint
      (P.inclusion (coordinateTangentMap r X)) =
      P.inclusion (coordinateTangentMap r (conjugateTangent p X))
    refine (pairCoordinate_corestrict_atPoint r P.adjoint p.ofConv
      (P.inclusion (coordinateTangentMap r X))).trans ?_
    change atPoint (pointPullback r p).ofConv P.adjoint
      (P.inclusion (coordinateTangentMap r X)) = _
    rw [R.equivariance, conjugate_tangent_map _ hs]

def genuine (W : Representations.{u} P) : Representations.{u} (pair χ) :=
  pairCharacterTwist (half χ) (Representations.restrictCompact (projection χ) W)

/-- The nontrivial point of the kernel acts by minus the identity on
the twisted pullback of every rational joint module. -/
theorem genuine_kernel (W : Representations.{u} P) (v : W.V) :
    atPoint (minusPoint χ) (genuine χ W).coaction v = -v := by
  refine (pairCharacterTwist_atPoint (half χ) (Representations.restrictCompact (projection χ) W)
    (minusPoint χ) v).trans ?_
  change minusPoint χ (root χ : T) •
    atPoint (minusPoint χ) (Representations.restrictCompact (projection χ) W).coaction v = _
  rw [minusPoint_root, neg_one_smul]
  apply congrArg Neg.neg
  refine (Representations.restrictCompact_atPoint (projection χ) W (minusPoint χ) v).trans ?_
  rw [minusPoint_projection]
  change pointRepresentation W.coaction (1 : WithConv (D →ₐ[ℂ] ℂ)) v = v
  rw [map_one]
  rfl

end ClassicalFPP.SectionSix.DeterminantRoot
