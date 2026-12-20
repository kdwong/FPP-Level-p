import ClassicalFPP.OrdinaryInductionGeometry
import ClassicalFPP.OrdinaryConjugateParabolicData
import ClassicalFPP.ExternalFineLanglandsQuotient
import ClassicalFPP.OrdinarySplitProjection

/-! Conjugation of the two ordinary flags in the SR--V correspondence. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.SRV

open SectionFour
universe u

variable {A₀ B O T g₀ : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing O] [HopfAlgebra ℂ O] [CommRing T] [HopfAlgebra ℂ T]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} {C : BottomLayerCartan D Q}
  {α : Module.Dual ℂ D.h} {G : CartanGeometry Q D C α}

local notation "g" => ℂ ⊗[ℝ] g₀

/-- An ambient Lie equivalence fixing the compact inducing subgroup.
The tangent equality is the differential of the pointwise commutation
on that subgroup. -/
structure FixedInducingCompact
    {A B h : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing h] [LieAlgebra ℂ h] {K : AlgebraicPair A h} {K' : AlgebraicPair B h}
    (r : AlgebraicPair.CompactRestriction K K') (e : h ≃ₗ⁅ℂ⁆ h) : Prop where
  inclusion : ∀ t, e (K'.inclusion t) = K'.inclusion t
  adjoint : (e.toLinearEquiv.toLinearMap.rTensor B).comp K'.adjoint.coact =
    K'.adjoint.coact.comp e.toLinearEquiv.toLinearMap

theorem fixedInducingCompact_of_point
    {A B h : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing h] [LieAlgebra ℂ h] {K : AlgebraicPair A h} {K' : AlgebraicPair B h}
    (r : AlgebraicPair.CompactRestriction K K') (e : h ≃ₗ⁅ℂ⁆ h)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (hB : AlgebraicPointsSeparate B)
    (he : ∀ x, e x = atPoint k.ofConv K.adjoint x)
    (hinc : ∀ t, e (K'.inclusion t) = K'.inclusion t)
    (hk : ∀ p : B →ₐ[ℂ] ℂ, Commute k (toConv (p.comp r.coordinate.toAlgHom))) :
    FixedInducingCompact r e := by
  refine ⟨hinc, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p x
  have hAt (y : h) : atPoint p K'.adjoint y =
      atPoint (p.comp r.coordinate.toAlgHom) K.adjoint y := by
    have h := LinearMap.congr_fun r.adjoint_eq y
    change K'.adjoint.coact y =
      TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (K.adjoint.coact y) at h
    change LinearMap.tensorComponent p.toLinearMap (K'.adjoint.coact y) = _
    rw [h, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  change e (atPoint p K'.adjoint x) = atPoint p K'.adjoint (e x)
  rw [hAt, he, hAt, he, ← atPoint_convMul, ← atPoint_convMul, (hk p).eq]

variable (J : InductionGeometry G O T)

/-- The geometric effect of a compact conjugation, before transporting
any inducing representation. All maps refer to the given Cartan,
the actual two Levi subalgebras, and the given split projection. -/
structure OrdinaryFlagConjugacy where
  ambient : g ≃ₗ⁅ℂ⁆ g
  inFineLevi : Q.l ≃ₗ⁅ℂ⁆ Q.l
  inOrdinaryLevi : G.levi ≃ₗ⁅ℂ⁆ G.levi
  onCartan : G.cartan ≃ₗ⁅ℂ⁆ G.cartan
  onSplit : G.splitSpace ≃ₗ[ℂ] G.splitSpace
  fine_apply : ∀ z : Q.l, (inFineLevi z : g) = ambient z.val
  levi_apply : ∀ z : G.levi, (inOrdinaryLevi z : g) = ambient z.val
  cartan_apply : ∀ z : G.cartan, (onCartan z : g) = ambient z.val
  split_projection : ∀ z : g, J.splitProjection (ambient z) = onSplit (J.splitProjection z)
  real_grade : ∃ z : g₀, (onCartan J.ordinaryGrading : g) = (1 : ℂ) ⊗ₜ[ℝ] z
  theta_grade : G.thetaCartan (onCartan J.ordinaryGrading) = -onCartan J.ordinaryGrading
  levi_grade : elementCentralizer (onCartan J.ordinaryGrading : g) = G.levi
  roots_real : ∀ β : G.cartan.root, (β.1 (onCartan J.ordinaryGrading)).im = 0
  outer_map : J.data.outer.parabolicData.parabolic.map ambient.toLieHom =
    nonnegativeRootSubalgebra G.cartan (onCartan J.ordinaryGrading)
  inner_map : J.data.inner.parabolicData.parabolic.map inFineLevi.toLieHom =
    (nonnegativeRootSubalgebra G.cartan (onCartan J.ordinaryGrading)).comap Q.l.incl
  positive_map : (positiveRootSubalgebra G.cartan J.ordinaryGrading).map ambient.toLieHom =
    positiveRootSubalgebra G.cartan (onCartan J.ordinaryGrading)
  outer_compact : FixedInducingCompact J.data.outer.parabolicData.compact ambient
  inner_compact : FixedInducingCompact J.data.inner.parabolicData.compact inFineLevi
  levi_inclusion : ∀ t, inOrdinaryLevi (J.leviPair.inclusion t) = J.leviPair.inclusion t
  levi_adjoint : (inOrdinaryLevi.toLinearEquiv.toLinearMap.rTensor O).comp J.leviPair.adjoint.coact =
    J.leviPair.adjoint.coact.comp inOrdinaryLevi.toLinearEquiv.toLinearMap
  cartan_inclusion : ∀ t, onCartan (J.cartanPair.inclusion t) = J.cartanPair.inclusion t
  cartan_adjoint : (onCartan.toLinearEquiv.toLinearMap.rTensor T).comp J.cartanPair.adjoint.coact =
    J.cartanPair.adjoint.coact.comp onCartan.toLinearEquiv.toLinearMap

namespace OrdinaryFlagConjugacy

variable {J} (F : OrdinaryFlagConjugacy J)

local notation "outer" => J.data.outer
local notation "inner" => J.data.inner
local notation "d₀" => J.data.outer.parabolicData.parabolic
local notation "p₀" => J.data.inner.parabolicData.parabolic
local notation "d₁" => nonnegativeRootSubalgebra G.cartan (F.onCartan J.ordinaryGrading)
local notation "p₁" => LieSubalgebra.comap Q.l.incl d₁

def outerChange : d₁ ≃ₗ⁅ℂ⁆ d₀ :=
  (F.ambient.ofSubalgebras d₀ d₁ F.outer_map).symm

def innerChange : p₁ ≃ₗ⁅ℂ⁆ p₀ :=
  (F.inFineLevi.ofSubalgebras p₀ p₁ F.inner_map).symm

theorem outerChange_val (x : d₁) :
    F.ambient.symm (x : g) = (F.outerChange x : g) := rfl

theorem innerChange_val (x : p₁) :
    F.inFineLevi.symm (x : Q.l) = (F.innerChange x : Q.l) := rfl

def outerNormalized : NormalizedData P.algebraicPair J.leviPair :=
  (outer).conjugateParabolicWithLevi d₁ F.outerChange F.ambient F.inOrdinaryLevi
    F.outerChange_val F.outer_compact.inclusion F.outer_compact.adjoint F.levi_inclusion F.levi_adjoint

def innerNormalized : NormalizedData Q.leviPair J.cartanPair :=
  (inner).conjugateParabolicWithLevi p₁ F.innerChange F.inFineLevi F.onCartan
    F.innerChange_val F.inner_compact.inclusion F.inner_compact.adjoint F.cartan_inclusion F.cartan_adjoint

def outerSplit : SplitData F.outerNormalized G.splitSpace :=
  (outer).conjugateSplitData d₁ F.outerChange F.ambient F.inOrdinaryLevi
    F.outerChange_val F.outer_compact.inclusion F.outer_compact.adjoint F.levi_inclusion F.levi_adjoint
    J.data.outerSplit F.onSplit

def innerSplit : SplitData F.innerNormalized G.splitSpace :=
  (inner).conjugateSplitData p₁ F.innerChange F.inFineLevi F.onCartan
    F.innerChange_val F.inner_compact.inclusion F.inner_compact.adjoint F.cartan_inclusion F.cartan_adjoint
    J.data.innerSplit F.onSplit

def comparison : ComparisonData Q J.leviPair J.cartanPair G.splitSpace :=
  ⟨F.innerNormalized, F.innerSplit, J.data.cartan, F.outerNormalized, F.outerSplit, J.data.leviBracket⟩

private theorem levi_le_outer : G.levi ≤ d₁ := by
  intro x hx
  have h : F.ambient.symm x ∈ d₀ := by
    let u : G.levi := F.inOrdinaryLevi.symm ⟨x, hx⟩
    have he : F.ambient (u : g) = x :=
      (F.levi_apply u).symm.trans (congrArg Subtype.val (F.inOrdinaryLevi.apply_symm_apply ⟨x, hx⟩))
    have he' : F.ambient.symm x = u.val :=
      F.ambient.injective ((F.ambient.apply_symm_apply x).trans he.symm)
    rw [he']
    exact J.levi_le_outer u.property
  rw [← F.outer_map]
  exact ⟨F.ambient.symm x, h, F.ambient.apply_symm_apply x⟩

private theorem outerRetracts (x : G.levi) :
    F.outerNormalized.parabolicData.projection (LieSubalgebra.inclusion F.levi_le_outer x) = x := by
  change F.inOrdinaryLevi ((outer).parabolicData.projection (F.outerChange _)) = x
  have he : F.outerChange (LieSubalgebra.inclusion F.levi_le_outer x) =
      LieSubalgebra.inclusion J.levi_le_outer (F.inOrdinaryLevi.symm x) := by
    apply Subtype.ext
    change F.ambient.symm x.val = (F.inOrdinaryLevi.symm x).val
    have h : F.ambient (F.inOrdinaryLevi.symm x).val = x.val :=
      (F.levi_apply (F.inOrdinaryLevi.symm x)).symm.trans
        (congrArg Subtype.val (F.inOrdinaryLevi.apply_symm_apply x))
    exact F.ambient.injective ((F.ambient.apply_symm_apply x.val).trans h.symm)
  rw [he, J.outer_retraction, F.inOrdinaryLevi.apply_symm_apply]

private theorem outerKernel (x : d₁) :
    F.outerNormalized.parabolicData.projection x = 0 ↔
      x.val ∈ positiveRootSubalgebra G.cartan (F.onCartan J.ordinaryGrading) := by
  let y := (outer).parabolicData.projection (F.outerChange x)
  have hz : F.inOrdinaryLevi y = 0 ↔ y = 0 := by
    have hzero : F.inOrdinaryLevi 0 = 0 := map_zero F.inOrdinaryLevi.toLinearEquiv
    exact ⟨fun h ↦ F.inOrdinaryLevi.injective (h.trans hzero.symm),
      fun h ↦ (congrArg F.inOrdinaryLevi h).trans hzero⟩
  refine hz.trans ((J.outer_kernel (F.outerChange x)).trans ?_)
  rw [← F.positive_map]
  constructor
  · intro h
    refine ⟨(F.outerChange x : g), h, ?_⟩
    exact (congrArg F.ambient (F.outerChange_val x)).symm.trans
      (F.ambient.apply_symm_apply x.val)
  · rintro ⟨z, hz, hz'⟩
    have he : (F.outerChange x : g) = z :=
      (F.outerChange_val x).symm.trans ((congrArg F.ambient.symm hz').symm.trans
        (F.ambient.symm_apply_apply z))
    exact he.symm ▸ hz

private def innerCartanLift : G.cartan →ₗ⁅ℂ⁆ p₁ :=
  F.innerChange.symm.toLieHom.comp
    (J.innerCartanLift.comp F.onCartan.symm.toLieHom)

private theorem innerCartanLift_include (x : G.cartan) :
    ((F.innerCartanLift x : p₁) : Q.l).val = x.val := by
  let y := J.innerCartanLift (F.onCartan.symm x)
  have h : ((F.innerChange.symm y : p₁) : Q.l) = F.inFineLevi (y : Q.l) := by
    apply F.inFineLevi.symm.injective
    exact (F.innerChange_val (F.innerChange.symm y)).trans
      ((congrArg (fun z : p₀ ↦ (z : Q.l)) (F.innerChange.apply_symm_apply y)).trans
        (F.inFineLevi.symm_apply_apply (y : Q.l)).symm)
  change ((F.innerChange.symm y : p₁) : Q.l).val = x.val
  calc
    _ = (F.inFineLevi (y : Q.l)).val := congrArg Subtype.val h
    _ = F.ambient (y : Q.l).val := F.fine_apply y
    _ = F.ambient (F.onCartan.symm x).val :=
      congrArg F.ambient (J.innerCartanLift_include (F.onCartan.symm x))
    _ = (F.onCartan (F.onCartan.symm x)).val := (F.cartan_apply (F.onCartan.symm x)).symm
    _ = x.val := congrArg Subtype.val (F.onCartan.apply_symm_apply x)

private theorem innerOuterRetractions (x : p₁) (y : d₁)
    (h : (x : Q.l).val = y.val) :
    (F.innerNormalized.parabolicData.projection x : g) =
      (F.outerNormalized.parabolicData.projection y : g) := by
  have hf : (F.inFineLevi.symm (x : Q.l)).val = F.ambient.symm (x : Q.l).val :=
    F.ambient.injective ((F.fine_apply (F.inFineLevi.symm (x : Q.l))).symm.trans
      ((congrArg Subtype.val (F.inFineLevi.apply_symm_apply (x : Q.l))).trans
        (F.ambient.apply_symm_apply (x : Q.l).val).symm))
  have h' : ((F.innerChange x : p₀) : Q.l).val = (F.outerChange y : d₀).val :=
    (congrArg (fun z : Q.l ↦ z.val) (F.innerChange_val x)).symm.trans
      (hf.trans ((congrArg F.ambient.symm h).trans (F.outerChange_val y)))
  let x₀ := (inner).parabolicData.projection (F.innerChange x)
  let y₀ := (outer).parabolicData.projection (F.outerChange y)
  change (F.onCartan x₀ : g) = (F.inOrdinaryLevi y₀ : g)
  exact (F.cartan_apply x₀).trans
    ((congrArg F.ambient (J.inner_outer_retractions _ _ h')).trans (F.levi_apply y₀).symm)

/-- The normalized flags have the original common compact Cartan and
the original inducing Levi, with their actual compact restrictions. -/
def geometry : InductionGeometry G O T where
  leviPair := J.leviPair
  cartanPair := J.cartanPair
  data := F.comparison
  ordinaryGrading := F.onCartan J.ordinaryGrading
  ordinaryGrading_real := F.real_grade
  ordinaryGrading_noncompact := F.theta_grade
  ordinaryGrading_levi := F.levi_grade
  ordinaryGrading_roots_real := F.roots_real
  outer_parabolic := rfl
  inner_parabolic := rfl
  cartan_parabolic := J.cartan_parabolic
  levi_le_outer := F.levi_le_outer
  outer_retraction := F.outerRetracts
  outer_kernel := F.outerKernel
  innerCartanLift := F.innerCartanLift
  innerCartanLift_include := F.innerCartanLift_include
  innerCartanLift_retraction := fun x ↦ by
    change F.onCartan ((inner).parabolicData.projection
      (F.innerChange (F.innerChange.symm (J.innerCartanLift (F.onCartan.symm x))))) = x
    rw [F.innerChange.apply_symm_apply, J.innerCartanLift_retraction, F.onCartan.apply_symm_apply]
  cartanLift := J.cartanLift
  cartanLift_include := J.cartanLift_include
  cartanLift_retraction := J.cartanLift_retraction
  inner_outer_retractions := F.innerOuterRetractions
  cartan_theta_retractions := J.cartan_theta_retractions
  levi_inclusion := J.levi_inclusion
  levi_adjoint := J.levi_adjoint
  compact_outer_surjective := J.compact_outer_surjective
  compact_outer_kernel := J.compact_outer_kernel
  compact_cartan_surjective := J.compact_cartan_surjective
  compact_maps := J.compact_maps
  compact_cartan_kernel := J.compact_cartan_kernel
  cartan_adjoint_trivial := J.cartan_adjoint_trivial
  cartan_inclusion := J.cartan_inclusion
  cartan_adjoint := J.cartan_adjoint
  splitProjection := J.splitProjection
  splitProjection_cartan := J.splitProjection_cartan
  splitProjection_orthogonal := J.splitProjection_orthogonal
  inner_split := fun x ↦ by
    change F.onSplit (J.data.innerSplit.projection (F.innerChange x)) =
      J.splitProjection (x : Q.l).val
    calc
      _ = F.onSplit (J.splitProjection ((F.innerChange x : p₀) : Q.l).val) :=
        congrArg F.onSplit (J.inner_split (F.innerChange x))
      _ = F.onSplit (J.splitProjection (F.inFineLevi.symm (x : Q.l)).val) :=
        congrArg (fun z : Q.l ↦ F.onSplit (J.splitProjection z.val)) (F.innerChange_val x).symm
      _ = J.splitProjection (F.ambient (F.inFineLevi.symm (x : Q.l)).val) :=
        (F.split_projection _).symm
      _ = J.splitProjection (F.inFineLevi (F.inFineLevi.symm (x : Q.l))).val :=
        congrArg J.splitProjection (F.fine_apply _).symm
      _ = J.splitProjection (x : Q.l).val :=
        congrArg (fun z : Q.l ↦ J.splitProjection z.val) (F.inFineLevi.apply_symm_apply (x : Q.l))
  outer_split := fun x ↦ by
    change F.onSplit (J.data.outerSplit.projection (F.outerChange x)) = J.splitProjection x.val
    calc
      _ = F.onSplit (J.splitProjection (F.outerChange x : g)) :=
        congrArg F.onSplit (J.outer_split (F.outerChange x))
      _ = F.onSplit (J.splitProjection (F.ambient.symm x.val)) :=
        congrArg (fun z : g ↦ F.onSplit (J.splitProjection z)) (F.outerChange_val x).symm
      _ = J.splitProjection (F.ambient (F.ambient.symm x.val)) := (F.split_projection _).symm
      _ = J.splitProjection x.val := congrArg J.splitProjection (F.ambient.apply_symm_apply x.val)

theorem geometry_sameCompactRestrictions : J.SameCompactRestrictions F.geometry :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- The continuous parameter transported by the same split map in both
orders of induction. -/
def parameter (ν : Module.Dual ℂ G.splitSpace) : Module.Dual ℂ G.splitSpace :=
  ν.comp F.onSplit.symm.toLinearMap

/-- A fine inducing weight trivial on the split Cartan is invariant
under a change of split coordinates fixing the compact Cartan. -/
theorem fineWeight_invariant
    (hzero : ∀ x : G.splitSpace, (G.lambda - G.rhoU) x.val = 0)
    (hfixed : ∀ x : G.cartan,
      F.onCartan (x - (G.splitPart x).val) = x - (G.splitPart x).val)
    (hSplit : ∀ x : G.splitSpace, F.onCartan x.val = (F.onSplit x).val)
    (x : G.cartan) :
    (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x := by
  let a := G.splitPart x
  let f := G.lambda - G.rhoU
  have hmap : F.onCartan (x - a.val) = F.onCartan x - F.onCartan a.val :=
    map_sub F.onCartan.toLinearEquiv x a.val
  have ha : f (F.onCartan a.val) = 0 := by
    rw [hSplit a]
    exact hzero (F.onSplit a)
  calc
    f (F.onCartan x) = f (F.onCartan (x - a.val)) := by
      rw [hmap, f.map_sub, ha, sub_zero]
    _ = f (x - a.val) := congrArg f (hfixed x)
    _ = f x := by rw [f.map_sub, hzero a, sub_zero]

set_option maxHeartbeats 1600000 in
private theorem ordinaryIso
    (Z : PairModule.{u} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
    (k : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hk : Commute (toConv ((Algebra.ofId ℂ O).comp k.ofConv))
      (toConv (outer).parabolicData.compact.coordinate.toAlgHom))
    (ha : ∀ x : d₁, atPoint k.ofConv P.algebraicPair.adjoint (x : g) = (F.outerChange x : g))
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hUZ : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor O).comp Z.coact)
    (hUL : ∀ x z, U (Z.action x z) = Z.action (F.inOrdinaryLevi x) (U z)) :
    Nonempty (J.data.ordinaryFrom Z ν ≅ F.geometry.data.ordinaryFrom Z (F.parameter ν)) := by
  obtain ⟨E, _⟩ := (outer).exists_conjugateSplitIso d₁ F.outerChange F.ambient F.inOrdinaryLevi
    F.outerChange_val F.outer_compact.inclusion F.outer_compact.adjoint F.levi_inclusion F.levi_adjoint
    J.data.outerSplit F.onSplit ν Z U P.preservesBracket k
    (fun X ↦ restrictedPoint_colinear _ k hk X.coaction) ha hUZ hUL
  dsimp only [ComparisonData.ordinaryFrom, geometry, comparison, outerSplit,
    outerNormalized, parameter]
  exact ⟨E⟩

set_option maxHeartbeats 1600000 in
private theorem innerPrincipalIso
    (γ : PairModule.{u} J.cartanPair) (ν : Module.Dual ℂ G.splitSpace)
    (k : WithConv (B →ₐ[ℂ] ℂ))
    (hk : Commute (toConv ((Algebra.ofId ℂ T).comp k.ofConv))
      (toConv (inner).parabolicData.compact.coordinate.toAlgHom))
    (ha : ∀ x : p₁, atPoint k.ofConv Q.leviPair.adjoint (x : Q.l) = (F.innerChange x : Q.l))
    (hγ : OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU))
    (hγweight : ∀ x, (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x) :
    Nonempty (J.data.innerPrincipal γ ν ≅ F.geometry.data.innerPrincipal γ (F.parameter ν)) := by
  let U : γ.V ≃ₗ[ℂ] γ.V := LinearEquiv.refl ℂ γ.V
  have hcoact : γ.coact.comp U.toLinearMap = (U.toLinearMap.rTensor T).comp γ.coact := by
    simp [U]
  have hLie (x : G.cartan) (z : γ.V) : U (γ.action x z) = γ.action (F.onCartan x) (U z) := by
    change γ.action x z = γ.action (F.onCartan x) z
    exact (hγ.2.2 x z).trans ((congrArg (fun a : ℂ ↦ a • z) (hγweight x).symm).trans
      (hγ.2.2 (F.onCartan x) z).symm)
  obtain ⟨E, _⟩ := (inner).exists_conjugateSplitIso p₁ F.innerChange F.inFineLevi F.onCartan
    F.innerChange_val F.inner_compact.inclusion F.inner_compact.adjoint F.cartan_inclusion F.cartan_adjoint
    J.data.innerSplit F.onSplit ν γ U Q.levi_preservesBracket k
    (fun X ↦ restrictedPoint_colinear _ k hk X.coaction) ha hcoact hLie
  dsimp only [ComparisonData.innerPrincipal, geometry, comparison, innerSplit,
    innerNormalized, parameter]
  exact ⟨E⟩

private theorem quotientAlongIso {A m : Type u} [CommRing A] [Bialgebra ℂ A]
    [LieRing m] [LieAlgebra ℂ m] {K : AlgebraicPair A m}
    {M N V : PairModule.{u} K} (e : M ≅ N) (q : M ⟶ V)
    (hq : Function.Surjective (PairModule.linearMap q)) :
    e.hom ≫ (e.inv ≫ q) = q ∧ Function.Surjective (PairModule.linearMap (e.inv ≫ q)) := by
  refine ⟨by simp, ?_⟩
  have he : Function.Surjective (PairModule.linearMap e.inv) := fun x ↦
    ⟨PairModule.linearMap e.hom x, LinearMap.congr_fun (congrArg PairModule.linearMap e.hom_inv_id) x⟩
  exact hq.comp he

/-- Both prescribed quotient maps transport through the normalized
induction isomorphisms for the same parameter. The identifications
commute with the two original quotient maps. -/
theorem transportPrescribedQuotients
    (Z : PairModule.{u} J.leviPair) (γ : PairModule.{u} J.cartanPair)
    (ν : Module.Dual ℂ G.splitSpace)
    {X : PairModule.{u} P.algebraicPair} {Y : PairModule.{u} Q.leviPair}
    (q₀ : J.data.ordinaryFrom Z ν ⟶ X) (h₀ : Function.Surjective (PairModule.linearMap q₀))
    (q₁ : J.data.innerPrincipal γ ν ⟶ Y) (h₁ : Function.Surjective (PairModule.linearMap q₁))
    (k₀ : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (k₁ : WithConv (B →ₐ[ℂ] ℂ))
    (hk₀ : Commute (toConv ((Algebra.ofId ℂ O).comp k₀.ofConv))
      (toConv (outer).parabolicData.compact.coordinate.toAlgHom))
    (hk₁ : Commute (toConv ((Algebra.ofId ℂ T).comp k₁.ofConv))
      (toConv (inner).parabolicData.compact.coordinate.toAlgHom))
    (ha₀ : ∀ x : d₁, atPoint k₀.ofConv P.algebraicPair.adjoint (x : g) = (F.outerChange x : g))
    (ha₁ : ∀ x : p₁, atPoint k₁.ofConv Q.leviPair.adjoint (x : Q.l) = (F.innerChange x : Q.l))
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hUZ : Z.coact.comp U.toLinearMap = (U.toLinearMap.rTensor O).comp Z.coact)
    (hUL : ∀ x z, U (Z.action x z) = Z.action (F.inOrdinaryLevi x) (U z))
    (hγ : OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU))
    (hγweight : ∀ x, (G.lambda - G.rhoU) (F.onCartan x) = (G.lambda - G.rhoU) x) :
    ∃ (E₀ : J.data.ordinaryFrom Z ν ≅ F.geometry.data.ordinaryFrom Z (F.parameter ν))
      (E₁ : J.data.innerPrincipal γ ν ≅ F.geometry.data.innerPrincipal γ (F.parameter ν))
      (Q₀ : F.geometry.data.ordinaryFrom Z (F.parameter ν) ⟶ X)
      (Q₁ : F.geometry.data.innerPrincipal γ (F.parameter ν) ⟶ Y),
      E₀.hom ≫ Q₀ = q₀ ∧ E₁.hom ≫ Q₁ = q₁ ∧
        Function.Surjective (PairModule.linearMap Q₀) ∧
        Function.Surjective (PairModule.linearMap Q₁) := by
  obtain ⟨E₀⟩ := F.ordinaryIso Z ν k₀ hk₀ ha₀ U hUZ hUL
  obtain ⟨E₁⟩ := F.innerPrincipalIso γ ν k₁ hk₁ ha₁ hγ hγweight
  obtain ⟨hc₀, hs₀⟩ := quotientAlongIso E₀ q₀ h₀
  obtain ⟨hc₁, hs₁⟩ := quotientAlongIso E₁ q₁ h₁
  exact ⟨E₀, E₁, E₀.inv ≫ q₀, E₁.inv ≫ q₁, hc₀, hc₁, hs₀, hs₁⟩

end OrdinaryFlagConjugacy
end ClassicalFPP.OrdinaryInduction.SRV
