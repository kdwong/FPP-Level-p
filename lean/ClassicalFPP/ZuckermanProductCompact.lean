import ClassicalFPP.ZuckermanProductFinite

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

open ProductZuckerman
attribute [local instance] ProductZuckerman.productCoordinatePointGroup

section CompactSummands

local notation "K" => ℂ ⊗[ℝ] C
local notation "J" => Quotient (CompactType.isomorphismSetoid C)

private theorem atPoint_mem_isotypic (N : Representations.{u} T) (τ : CompactType C)
    (a : K →ₐ[ℂ] ℂ) {v : N.V} (hv : v ∈ τ.isotypic N.coaction) :
    atPoint a N.coaction v ∈ τ.isotypic N.coaction := by
  letI := N.coaction
  let S := τ.isotypicComodule N.coaction
  have hv' : v ∈ S := by
    change v ∈ S.toSubmodule
    simpa only [S, CompactType.isotypicComodule_toSubmodule] using hv
  have hs := S.rid_lTensor_coact_mem a.toLinearMap hv'
  change atPoint a N.coaction v ∈ S.toSubmodule at hs
  simpa only [S, CompactType.isotypicComodule_toSubmodule] using hs

private def compactSummand (hC : AlgebraicPointsSeparate K) (hT : Function.Surjective T.inclusion)
    (N : Representations.{u} T) (τ : CompactType C) : N.StableSubmodule := by
  letI := N.coaction
  let U := subcomoduleOfAlgebraicPoints hC N.coaction (τ.isotypic N.coaction)
    (fun a v hv ↦ atPoint_mem_isotypic T N τ a hv)
  refine ⟨U, ?_⟩
  intro x v hv
  obtain ⟨D, rfl⟩ := hT x
  let u : U := ⟨v, hv⟩
  letI := U.instComodule
  have hd := differential_natural D U.subtype u
  rw [LinearMap.congr_fun (N.differential D) v]
  change coactComponent (tangentFunctional K D) (U.subtype u) ∈ U
  rw [hd]
  exact (coactComponent (tangentFunctional K D) u).property

private def compactSummandProjection (hC : AlgebraicPointsSeparate K)
    (hred : IsLinearlyReductive.{u} K) (hT : Function.Surjective T.inclusion)
    (N : Representations.{u} T) (i : J) : N ⟶ (compactSummand T hC hT N i.out).asGK := by
  let U := compactSummand T hC hT N i.out
  let p : N.V →ₗ[ℂ] U.asGK.V := CompactType.isotypicProjection hC hred N.coaction i
  apply ofMap p
  apply intertwines_of_full_compact (P := T) hT p
  apply colinear_of_algebraicPoints hC
  intro a v
  apply Subtype.ext
  have e := atPoint_natural a U.inclusion U.inclusion_intertwines.2.symm (p v)
  change U.inclusion (p (atPoint a N.coaction v)) =
    U.inclusion (atPoint a U.asGK.coaction (p v))
  rw [← e]
  exact CompactType.isotypicProjection_of_preserving hC hred (atPoint a N.coaction)
    (fun i v hv ↦ atPoint_mem_isotypic T N i.out a hv) i v

private theorem right_type_point (X : Representations.{u} (PP)) (τ : CompactType C) (b : productCoordinatePoints C)
    {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    secondAction T X b v ∈ τ.isotypic (rightPart T X).coaction := by
  rw [← rightPart_atPoint T X b]
  exact atPoint_mem_isotypic T (rightPart T X) τ b.ofConv hv

private theorem centralLie_preserves_right_type (hC : AlgebraicPointsSeparate K)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (X : Representations.{u} (PP))
    (τ : CompactType C) (x : g) {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    X.action (x, 0) v ∈ τ.isotypic (rightPart T X).coaction := by
  apply CompactType.map_mem_isotypic τ (X.action (x, 0)) _ hv
  apply rightPart_colinear_of_secondAction T hC (X.action (x, 0))
  intro p w
  have he := (rightCompact_intertwines_left T hA X p).1 x w
  change secondAction T X p (X.action (x, 0) w) =
    X.action (x, 0) (secondAction T X p w) at he
  exact he.symm

private theorem centralPoint_preserves_right_type (hC : AlgebraicPointsSeparate K)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (X : Representations.{u} (PP))
    (τ : CompactType C) (a : productCoordinatePoints A) {v : X.V} (hv : v ∈ τ.isotypic (rightPart T X).coaction) :
    firstAction T X a v ∈ τ.isotypic (rightPart T X).coaction := by
  apply CompactType.map_mem_isotypic τ (firstAction T X a) _ hv
  apply rightPart_colinear_of_secondAction T hC (firstAction T X a)
  intro p w
  exact first_second_commute T hA X a p w

private theorem equality_on_rightType (hC : AlgebraicPointsSeparate K)
    (hred : IsLinearlyReductive.{u} K) (hT : Function.Surjective T.inclusion)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (I : Representations.{u} P) (N : Representations.{u} T) (X : Representations.{u} (PP))
    (f : X.V →ₗ[ℂ] I.V ⊗[ℂ] N.V)
    (hf : X.Intertwines (productPairTensor P T hAc I N) f) (i : J)
    (v : i.out.isotypic (rightPart T X).coaction) :
    TensorProduct.map LinearMap.id
      ((compactSummand T hC hT N i.out).inclusion.comp
        (linearMap (compactSummandProjection T hC hred hT N i))) (f v.val) = f v.val := by
  let W := productPairTensor P T hAc I N
  let p := (compactSummand T hC hT N i.out).inclusion.comp
    (linearMap (compactSummandProjection T hC hred hT N i))
  apply (TensorProduct.comm ℂ I.V N.V).injective
  rw [← TensorProduct.map_comm]
  apply tensor_eq_of_dual_components
  intro l
  change LinearMap.tensorComponent l
      (p.rTensor I.V ((TensorProduct.comm ℂ I.V N.V) (f v.val))) =
    LinearMap.tensorComponent l ((TensorProduct.comm ℂ I.V N.V) (f v.val))
  rw [tensorComponent_left]
  let F : X.V →ₗ[ℂ] N.V := (LinearMap.tensorComponent l).comp
    ((TensorProduct.comm ℂ I.V N.V).toLinearMap.comp f)
  have hF : F.rTensor K ∘ₗ (rightPart T X).coact = N.coact ∘ₗ F := by
    apply colinear_of_algebraicPoints hC
    intro b x
    rw [rightPart_atPoint T X (toConv b)]
    have he := atPoint_intertwinesRestriction (AlgHom.id ℂ _) hf
      ((productPoint A C) (1, toConv b)).ofConv x
    change secondAction T W (toConv b) (f x) = f (secondAction T X (toConv b) x) at he
    rw [tensor_atPoint_second T hAc I N] at he
    change LinearMap.tensorComponent l (TensorProduct.comm ℂ I.V N.V
      (f (secondAction T X (toConv b) x))) = atPoint b N.coaction (F x)
    rw [← he, LinearMap.lTensor_def, ← TensorProduct.map_comm]
    exact tensorComponent_left (atPoint b N.coaction) l
      ((TensorProduct.comm ℂ I.V N.V) (f x))
  have hv : F v.val ∈ i.out.isotypic N.coaction := CompactType.map_mem_isotypic i.out F hF v.property
  change (CompactType.isotypicProjection hC hred N.coaction i (F v.val) : N.V) = F v.val
  classical
  simpa using (CompactType.isotypicProjection_restrict hC hred N.coaction i i ⟨F v.val, hv⟩)

/-- After restricting the exterior Lie algebra to its compact Lie
algebra, tensoring with the admissible exterior module preserves
injectives in the central pair category. Extend on each finite exterior
isotypic summand and assemble on the algebraic direct sum of the source. -/
theorem isInjective_productPairTensor_of_admissibleCompact
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hC : AlgebraicPointsSeparate K)
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hred : IsLinearlyReductive.{u} K)
    (integral : WithConv (K →ₗ[ℂ] ℂ))
    (hInt : CompactHecke.IsLeftIntegral integral) (hone : integral (1 : K) = 1)
    (hT : Function.Surjective T.inclusion) (I : Representations.{u} P) (hI : I.IsInjective)
    (N : Representations.{u} T) (hN : HasFiniteMultiplicities N.coaction) :
    (productPairTensor P T hAc I N).IsInjective := by
  classical
  let W := productPairTensor P T hAc I N
  intro X Y j f hj hjinj hf
  let S (i : J) := compactSummand T hC hT N i.out
  let N₀ (i : J) := (S i).asGK
  let j₀ (i : J) : N₀ i ⟶ N := ofMap (S i).inclusion (S i).inclusion_intertwines
  let p₀ (i : J) := compactSummandProjection T hC hred hT N i
  let W₀ (i : J) := productPairTensor P T hAc I (N₀ i)
  let f₀ (i : J) : X ⟶ W₀ i := ofMap f hf ≫ productPairTensorMap P T hAc (𝟙 I) (p₀ i)
  have hW (i : J) : (W₀ i).IsInjective := by
    letI : FiniteDimensional ℂ (N₀ i).V := by
      change FiniteDimensional ℂ (i.out.isotypic N.coaction)
      exact i.out.isotypic_finite N.coaction hC hN
    exact isInjective_productPairTensor_of_finiteCompact T hA hC hAc integral hInt hone hT I hI (N₀ i)
  let extensions (i : J) := hW i X Y j (linearMap (f₀ i)) hj hjinj (morphism_intertwines (f₀ i))
  let F (i : J) : Y.V →ₗ[ℂ] (W₀ i).V := Classical.choose (extensions i)
  have hF (i : J) : Y.Intertwines (W₀ i) (F i) := (Classical.choose_spec (extensions i)).1
  have hFj (i : J) : (F i).comp j = linearMap (f₀ i) :=
    (Classical.choose_spec (extensions i)).2
  let G (i : J) : Y ⟶ W := ofMap (F i) (hF i) ≫ productPairTensorMap P T hAc (𝟙 I) (j₀ i)
  let c := (rightPart T Y).coaction
  let H : Y.V →ₗ[ℂ] W.V :=
    CompactType.assembleIsotypic hC hred c (fun i ↦ (linearMap (G i)).comp (i.out.isotypic c).subtype)
  have hH (i : J) (v : i.out.isotypic c) : H v.val = linearMap (G i) v.val :=
    CompactType.assembleIsotypic_apply_coe hC hred c _ i v
  have hComm (a : Y.V →ₗ[ℂ] Y.V) (b : W.V →ₗ[ℂ] W.V)
      (ha : ∀ (i : J) (v : Y.V), v ∈ i.out.isotypic c → a v ∈ i.out.isotypic c)
      (hG : ∀ (i : J) v, linearMap (G i) (a v) = b (linearMap (G i) v)) (v : Y.V) :
      H (a v) = b (H v) := by
    have he : H.comp a = b.comp H := by
      apply CompactType.linearMap_ext_isotypic hC hred c
      intro i v
      change H (a v.val) = b (H v.val)
      exact (hH i ⟨a v.val, ha i v.val v.property⟩).trans
        ((hG i v.val).trans (congrArg b (hH i v).symm))
    exact LinearMap.congr_fun he v
  have hL (x : g) (v : Y.V) : H (Y.action (x, 0) v) = W.action (x, 0) (H v) :=
    hComm (Y.action (x, 0)) (W.action (x, 0))
      (fun i _ hv ↦ centralLie_preserves_right_type T hC hA Y i.out x hv)
      (fun i v ↦ (morphism_intertwines (G i)).1 (x, 0) v) v
  have hK (a : productCoordinatePoints A) (v : Y.V) : H (firstAction T Y a v) = firstAction T W a (H v) :=
    hComm (firstAction T Y a) (firstAction T W a)
      (fun i _ hv ↦ centralPoint_preserves_right_type T hC hA Y i.out a hv)
      (fun i v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) (morphism_intertwines (G i))
        ((productPoint A C) (a, 1)).ofConv v).symm) v
  have hE (b : productCoordinatePoints C) (v : Y.V) : H (secondAction T Y b v) = secondAction T W b (H v) :=
    hComm (secondAction T Y b) (secondAction T W b) (fun i _ hv ↦ right_type_point T Y i.out b hv)
      (fun i v ↦ (atPoint_intertwinesRestriction (AlgHom.id ℂ _) (morphism_intertwines (G i))
        ((productPoint A C) (1, b)).ofConv v).symm) v
  have hcol : H.rTensor K ∘ₗ (rightPart T Y).coact = (rightPart T W).coact ∘ₗ H := by
    exact rightPart_colinear_of_secondAction T hC H hE
  have hR := (intertwines_of_full_compact (P := T) (X := rightPart T Y) (Y := rightPart T W) hT H hcol).1
  have hi := productIntertwinesRestriction_of_factors T (GKCoordinates.CompactRestriction.identity P)
    (Y := W) H hAc hL hR hK hE
  rw [productPairCoordinates_restrictFirst_identity_coordinate] at hi
  refine ⟨H, hi, ?_⟩
  apply CompactType.linearMap_ext_isotypic hC hred (rightPart T X).coaction
  intro i v
  have hv : j v.val ∈ i.out.isotypic c :=
    CompactType.map_mem_isotypic i.out j (rightPart_colinear T hC j hj) v.property
  change H (j v.val) = f v.val
  refine (hH i ⟨j v.val,hv⟩).trans ?_
  have he := LinearMap.congr_fun (hFj i) v.val
  change F i (j v.val) = (TensorProduct.map LinearMap.id (linearMap (p₀ i))) (f v.val) at he
  change (TensorProduct.map LinearMap.id (linearMap (j₀ i))) (F i (j v.val)) = f v.val
  rw [he, TensorProduct.map_map, LinearMap.id_comp]
  exact equality_on_rightType T hC hred hT hAc I N X f hf i v

end CompactSummands

end ClassicalFPP.Representations
