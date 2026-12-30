import ClassicalFPP.CompactMultiplicityOneSubquotients
import ClassicalFPP.SectionFiveQuaternionicMovingRealCoefficient
import ClassicalFPP.SectionFiveQuaternionicMovingCompactForm
import ClassicalFPP.SectionFiveQuaternionicOrdinaryFiniteMultiplicity

/-! The actual evaluated noncompact action along the quaternionic deformation. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (p q : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (p q : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
  TauCeti.GeneralLinear.coordinateHopfAlgebra
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
variable (n m : ℕ)
local notation "s" => n + 1
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "D" => originalQuaternionicCompactWeightData (s + m) s
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m (quaternionicResidualRegularParameters s)
local notation "Z" μ => quaternionicResidualOrdinarySymmetricCoefficient s m μ
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)))
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling (s + m) s
private local instance : AddCommGroup (P).k := inferInstance
private local instance : Module ℂ (P).k := inferInstance
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m (quaternionicResidualRegularParameters s)).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m (quaternionicResidualRegularParameters s)
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance
variable (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (n + 1 + m) (n + 1)))
local notation "U" => (Fin δ.dim → ℂ)
private local instance sourceTypeComodule : TauCeti.Comodule ℂ A U := δ.action
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m (quaternionicResidualRegularParameters s)
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m
local notation "S" μ:max x:max => (((N).parameterFunctor (χ μ x) (P).preservesBracket).obj (Z μ))
local notation "g₀" => quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))
local notation "g" => ℂ ⊗[ℝ] g₀

section OriginalCompactReference

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open AlgebraicGeometry CategoryTheory Scheme Langlands.AlgebraicGeometry Representation MeasureTheory
open scoped Manifold ContDiff CategoryTheory.MonObj

local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "X[" r "]" => Spec (CommRingCat.of R[r])
local notation "K[" r "]" => points ℝ X[r] ℝ

private local instance referenceDomainGroup
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (r : Representation ℂ G V) (N₁ : Subrepresentation r) : AddCommGroup N₁.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) N₁.toSubmodule

private local instance referencePointTopology (r : ℕ) : TopologicalSpace K[r] :=
  realPointsTopology X[r]
private local instance referencePointTopologicalGroup (r : ℕ) : IsTopologicalGroup K[r] :=
  realPoints_isTopologicalGroup (G := X[r])
private local instance referencePointT2 (r : ℕ) : T2Space K[r] := realPoints_t2Space X[r]
private local instance referencePointCompact (r : ℕ) : CompactSpace K[r] :=
  compactSpace_quaternionicCompactRealPoints r
private local instance referenceProductMeasurable (r t : ℕ) : MeasurableSpace (K[r] × K[t]) :=
  borel _
private local instance referenceProductBorel (r t : ℕ) : BorelSpace (K[r] × K[t]) := ⟨rfl⟩

local notation "K₀" => K[s + m] × K[s]
local notation "κ" => productPointHom R[s + m] R[s]
  (CompactRealPoints.pointHom R[s + m]) (CompactRealPoints.pointHom R[s])
local notation:max "ρ" «μ»:max x:max => (pointRepresentation (S «μ» x).coaction).comp κ
local notation:max "ev" «μ»:max x:max => (N).parameterEvaluation (P).preservesBracket (χ «μ» x) (Z «μ»)

/-- The original deformation datum constructs one affine compact family,
one positive invariant form making every real moving direction symmetric,
and the canonical neighbouring type with a nonzero real matrix coefficient
for every nonzero original lowest-type embedding. -/
theorem quaternionicResidualOrdinaryStandard_exists_detecting_symmetric_family
    («μ» : Weight s) (hμ : Antitone «μ»)
    (hδ : (D).IsHighestWeight δ (originalQuaternionicRowWeight (s + m) s (fun _ ↦ 0) «μ»))
    (F : QuaternionicDeformationParameters s m «μ») :
    ∃ E : ∀ v : ℝ, (S «μ» (F.exponentsAt 0)).V ≃ₗ[ℂ] (S «μ» (F.exponentsAt v)).V,
      (∀ v, (E v).toLinearMap.rTensor A ∘ₗ (S «μ» (F.exponentsAt 0)).coact =
        (S «μ» (F.exponentsAt v)).coact ∘ₗ (E v).toLinearMap) ∧
      (∀ v u, ev «μ» (F.exponentsAt v) (E v u) = ev «μ» (F.exponentsAt 0) u) ∧
      ∃ π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S «μ» (F.exponentsAt 0)).V,
        (∀ v X u, E v (π v X u) = (S «μ» (F.exponentsAt v)).action X (E v u)) ∧
        (∀ v X u, π v X u = π 0 X u + (v : ℂ) • (π 1 X u - π 0 X u)) ∧
        (∀ v (k : K₀) X u, ρ «μ» (F.exponentsAt 0) k (π v X u) =
          π v (atPoint (κ k).ofConv (P).pairCoordinates.adjoint X)
            (ρ «μ» (F.exponentsAt 0) k u)) ∧
        ∃ B : (S «μ» (F.exponentsAt 0)).V →ₗ⋆[ℂ] (S «μ» (F.exponentsAt 0)).V →ₗ[ℂ] ℂ,
          B.IsSymm ∧ (∀ u ≠ 0, 0 < (B u u).re) ∧
          (∀ k : K₀, ∀ u w,
            B (ρ «μ» (F.exponentsAt 0) k u) (ρ «μ» (F.exponentsAt 0) k w) = B u w) ∧
          (∀ (Y : g₀) u w,
            B (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) u - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) u) w =
              B u (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) w - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) w)) ∧
          (let := (S «μ» (F.exponentsAt 0)).coaction
           (∃ J : ℝ → Representations.{0} (P).pairCoordinates, ∀ v,
             (J v).IsIrreducible ∧ HasFiniteMultiplicities (J v).coaction ∧
               Representations.IsSubquotient (J v) (S «μ» (F.exponentsAt v)) ∧
               δ.Occurs (J v).coaction ∧
               (∀ Y : Representations.{0} (P).pairCoordinates,
                 Y.IsIrreducible → Representations.IsSubquotient Y (S «μ» (F.exponentsAt v)) →
                   δ.Occurs Y.coaction → Nonempty (CategoryTheory.Iso (J v) Y)) ∧
               ∃ (M : Representations.{0} (P).pairCoordinates)
                 (i : M ⟶ S «μ» (F.exponentsAt v)) (q : M ⟶ J v),
                 Function.Injective (ClassicalFPP.Representations.linearMap i) ∧
                   Function.Surjective (ClassicalFPP.Representations.linearMap q) ∧
                   letI := M.coaction
                   ∃ j : Hom ℂ A U M.V,
                     Function.Injective ((ClassicalFPP.Representations.linearMap q).comp j.toLinearMap) ∧
                     isotypic ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt v)) =
                       ((ClassicalFPP.Representations.linearMap i).comp j.toLinearMap).range ∧
                     ∃ (N₀ : Subrepresentation (ρ «μ» (F.exponentsAt 0)))
                       (q₀ : N₀.toRepresentation.IntertwiningMap
                         ((pointRepresentation (J v).coaction).comp κ)),
                       Function.Surjective q₀ ∧
                         ∃ hU : isotypic ((pointRepresentation δ.action).comp κ)
                             (ρ «μ» (F.exponentsAt 0)) ≤ N₀.toSubmodule,
                           Function.Injective (fun u : isotypic ((pointRepresentation δ.action).comp κ)
                               (ρ «μ» (F.exponentsAt 0)) ↦ q₀ ⟨u, hU u.property⟩) ∧
                           (∃ hN : ∀ X u, u ∈ N₀.toSubmodule → π v X u ∈ N₀.toSubmodule,
                             ∀ X (u : N₀.toSubmodule),
                               q₀ ⟨π v X u, hN X u u.property⟩ = (J v).action X (q₀ u)) ∧
                           ∃ hNU : ∀ (D₀ : UniversalEnvelopingAlgebra ℂ g) u,
                               u ∈ N₀.toSubmodule →
                                 UniversalEnvelopingAlgebra.lift ℂ (π v) D₀ u ∈ N₀.toSubmodule,
                             ∀ (D₀ : UniversalEnvelopingAlgebra ℂ g) (u : N₀.toSubmodule),
                               q₀ ⟨UniversalEnvelopingAlgebra.lift ℂ (π v) D₀ u,
                                 hNU D₀ u u.property⟩ =
                                   UniversalEnvelopingAlgebra.lift ℂ (J v).action D₀ (q₀ u)) ∧
           (Module.finrank ℂ (Representation.IntertwiningMap
             ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt 0))) = 1) ∧
           (∃ j : TauCeti.Comodule.Hom ℂ A U (S «μ» (F.exponentsAt 0)).V, j ≠ 0) ∧
           ∀ (j : TauCeti.Comodule.Hom ℂ A U (S «μ» (F.exponentsAt 0)).V), j ≠ 0 →
            ∃ σ : Fin s ⊕ Fin s,
              (Antitone (minusculeShift «μ» σ) ∧ ∀ i, 0 ≤ minusculeShift «μ» σ i) ∧
              (if ∃ i ∈ F.moving, «μ» i = 1 then
                ∃ R, σ = .inr R ∧ «μ» R = 1 ∧ ∀ i, R < i → «μ» i ≠ 1
               else ∃ R, σ = .inl R ∧ «μ» R = 0 ∧ ∀ i, i < R → «μ» i ≠ 0) ∧
              ∃ θ : CompactType A₀,
                (D).IsHighestWeight θ
                  (originalQuaternionicCompactWeightEquiv (s + m) s
                    (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (s + m))),
                      minusculeRowWeight (fun i ↦ («μ» i : ℂ)) + minusculeSignedWeight σ)) ∧
                (D).IsNeighbor δ θ ∧
                ∃ (Y : g₀)
                  (u : isotypic ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt 0)))
                  (w : isotypic ((pointRepresentation θ.action).comp κ) (ρ «μ» (F.exponentsAt 0))),
                  B w (π 1 ((1 : ℂ) ⊗ₜ[ℝ] Y) u - π 0 ((1 : ℂ) ⊗ₜ[ℝ] Y) u) ≠ 0) := by
  classical
  have hcompact_subquotient
      {K₁ V₁ M₁ J₁ 𝔩 : Type} [Group K₁]
      [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup M₁] [Module ℂ M₁]
      [AddCommGroup J₁] [Module ℂ J₁] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
      (r : Representation ℂ K₁ V₁) (c : Representation ℂ K₁ M₁)
      (b : Representation ℂ K₁ J₁)
      (i : c.IntertwiningMap r) (hi : Function.Injective i)
      (q : c.IntertwiningMap b) (hq : Function.Surjective q)
      (β : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V₁)
      (middleAction : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ M₁)
      («η» : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ J₁)
      (hiLie : ∀ X z, i (middleAction X z) = β X (i z))
      (hqLie : ∀ X z, q (middleAction X z) = «η» X (q z)) :
      ∃ (N₁ : Subrepresentation r) (p : N₁.toRepresentation.IntertwiningMap b),
        Function.Surjective p ∧
          (∃ hN : ∀ X z, z ∈ N₁.toSubmodule → β X z ∈ N₁.toSubmodule,
            ∀ X (z : N₁.toSubmodule), p ⟨β X z, hN X z z.property⟩ = «η» X (p z)) ∧
          ∃ hNU : ∀ (a : UniversalEnvelopingAlgebra ℂ 𝔩) z,
              z ∈ N₁.toSubmodule → UniversalEnvelopingAlgebra.lift ℂ β a z ∈ N₁.toSubmodule,
            ∀ (a : UniversalEnvelopingAlgebra ℂ 𝔩) (z : N₁.toSubmodule),
              p ⟨UniversalEnvelopingAlgebra.lift ℂ β a z, hNU a z z.property⟩ =
                UniversalEnvelopingAlgebra.lift ℂ «η» a (p z) := by
    have htower {W : Type} [AddCommGroup W] [Module ℂ W]
        (a : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ W) :
        let := Module.compHom W (UniversalEnvelopingAlgebra.lift ℂ a).toRingHom
        IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ 𝔩) W := by
      let := Module.compHom W (UniversalEnvelopingAlgebra.lift ℂ a).toRingHom
      constructor
      intro c b z
      change UniversalEnvelopingAlgebra.lift ℂ a (c • b) z =
        c • UniversalEnvelopingAlgebra.lift ℂ a b z
      simpa only [map_smul, LinearMap.smul_apply]
    let := Module.compHom V₁ (UniversalEnvelopingAlgebra.lift ℂ β).toRingHom
    let := Module.compHom M₁ (UniversalEnvelopingAlgebra.lift ℂ middleAction).toRingHom
    let := Module.compHom J₁ (UniversalEnvelopingAlgebra.lift ℂ «η»).toRingHom
    let := htower β
    let := htower middleAction
    let := htower «η»
    have hiU (a : UniversalEnvelopingAlgebra ℂ 𝔩) (z : M₁) :
        i (UniversalEnvelopingAlgebra.lift ℂ middleAction a z) =
          UniversalEnvelopingAlgebra.lift ℂ β a (i z) := by
      exact TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul i.toLinearMap
        (fun X z ↦ by
          change i (UniversalEnvelopingAlgebra.lift ℂ middleAction (UniversalEnvelopingAlgebra.ι ℂ X) z) =
            UniversalEnvelopingAlgebra.lift ℂ β (UniversalEnvelopingAlgebra.ι ℂ X) (i z)
          simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hiLie X z) a z
    have hqU (a : UniversalEnvelopingAlgebra ℂ 𝔩) (z : M₁) :
        q (UniversalEnvelopingAlgebra.lift ℂ middleAction a z) =
          UniversalEnvelopingAlgebra.lift ℂ «η» a (q z) := by
      exact TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul q.toLinearMap
        (fun X z ↦ by
          change q (UniversalEnvelopingAlgebra.lift ℂ middleAction (UniversalEnvelopingAlgebra.ι ℂ X) z) =
            UniversalEnvelopingAlgebra.lift ℂ «η» (UniversalEnvelopingAlgebra.ι ℂ X) (q z)
          simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hqLie X z) a z
    let N₁ := i.range
    let e : M₁ ≃ₗ[ℂ] N₁.toSubmodule := LinearEquiv.ofInjective i.toLinearMap hi
    have he (z : N₁.toSubmodule) : i (e.symm z) = z.val :=
      congrArg Subtype.val (e.apply_symm_apply z)
    let p : N₁.toRepresentation.IntertwiningMap b :=
      ⟨q.toLinearMap.comp e.symm.toLinearMap, fun k ↦ LinearMap.ext fun z ↦ by
        have hz : e.symm (N₁.toRepresentation k z) = c k (e.symm z) := by
          apply hi
          exact (he (N₁.toRepresentation k z)).trans
            ((congrArg (r k) (he z).symm).trans
              (i.isIntertwining c r k (e.symm z)).symm)
        change q (e.symm (N₁.toRepresentation k z)) = b k (q (e.symm z))
        rw [hz]
        exact q.isIntertwining c b k (e.symm z)⟩
    have hp : Function.Surjective p := by
      intro z
      obtain ⟨y, hy⟩ := hq z
      refine ⟨e y, ?_⟩
      change q (e.symm (e y)) = z
      rw [e.symm_apply_apply]
      exact hy
    have hN (X : 𝔩) (z : V₁) (hz : z ∈ N₁.toSubmodule) :
        β X z ∈ N₁.toSubmodule := by
      obtain ⟨y, rfl⟩ := hz
      exact ⟨middleAction X y, hiLie X y⟩
    have hNU (a : UniversalEnvelopingAlgebra ℂ 𝔩) (z : V₁)
        (hz : z ∈ N₁.toSubmodule) : UniversalEnvelopingAlgebra.lift ℂ β a z ∈ N₁.toSubmodule := by
      obtain ⟨y, rfl⟩ := hz
      exact ⟨UniversalEnvelopingAlgebra.lift ℂ middleAction a y, hiU a y⟩
    refine ⟨N₁, p, hp, ⟨hN, ?_⟩, hNU, ?_⟩
    · intro X z
      have hz : e.symm ⟨β X z, hN X z z.property⟩ = middleAction X (e.symm z) := by
        apply hi
        rw [he, hiLie, he]
      change q (e.symm ⟨β X z, hN X z z.property⟩) = «η» X (q (e.symm z))
      rw [hz]
      exact hqLie X (e.symm z)
    · intro a z
      have hz : e.symm ⟨UniversalEnvelopingAlgebra.lift ℂ β a z, hNU a z z.property⟩ =
          UniversalEnvelopingAlgebra.lift ℂ middleAction a (e.symm z) := by
        apply hi
        rw [he, hiU, he]
      change q (e.symm ⟨UniversalEnvelopingAlgebra.lift ℂ β a z, hNU a z z.property⟩) =
        UniversalEnvelopingAlgebra.lift ℂ «η» a (q (e.symm z))
      rw [hz]
      exact hqU a (e.symm z)
  refine (quaternionicResidualOrdinaryStandard_exists_symmetricCompactFamily
    n m «μ» F).elim fun E hTransport ↦ ?_
  refine hTransport.2.2.elim fun π hAction ↦ ?_
  refine hAction.2.2.2.elim fun B hForm ↦ ?_
  have hE := hTransport.1
  have hπ := hAction.1
  have hcov := hAction.2.2.1
  have hsB := hForm.1
  have hpB := hForm.2.1
  have hKB := hForm.2.2.1
  have hEval := hForm.2.2.2.2
  refine ⟨E, hE, hTransport.2.1, π, hπ, hAction.2.1, hcov,
    B, hsB, hpB, hKB, hForm.2.2.2.1, ?_⟩
  have hsep := (quaternionicCompactPair_real_points (s + m) s).1
  have hred : IsLinearlyReductive.{0} A := by
    exact CompactHecke.isLinearlyReductive_of_compactPoints κ
      (continuous_productPointHom R[s + m] R[s] _ _
        (CompactRealPoints.continuous_evaluation R[s + m])
        (CompactRealPoints.continuous_evaluation R[s]))
      (quaternionicCompactPair_real_points (s + m) s).1
  have hocc (v : ℝ) : δ.Occurs (S «μ» (F.exponentsAt v)).coaction :=
    (quaternionicResidualOrdinaryStandardModule_occurs_iff
      s m δ «μ» (F.exponentsAt v)).mpr
        (quaternionicResidualOrdinaryHom_nonzero s m δ «μ» hδ)
  have hsource_admissible (v : ℝ) : HasFiniteMultiplicities (S «μ» (F.exponentsAt v)).coaction := by
    intro r c _
    exact quaternionicResidualOrdinaryStandardModule_compactHom_finite s m «μ» (F.exponentsAt v) c
  have hmult (v : ℝ) : Module.finrank ℂ (Representation.IntertwiningMap
      ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt v))) = 1 := by
    let := (S «μ» (F.exponentsAt v)).coaction
    exact (restrictionHomEquiv κ (quaternionicCompactPair_real_points (s + m) s).1
      δ.action (S «μ» (F.exponentsAt v)).coaction).finrank_eq.symm.trans
        (quaternionicResidualOrdinaryStandardModule_multiplicity_one
          s m δ «μ» (F.exponentsAt v) hδ)
  constructor
  · have hselected (v : ℝ) :
        ∃ Y : Representations.{0} (P).pairCoordinates,
          Y.IsIrreducible ∧ HasFiniteMultiplicities Y.coaction ∧
            Representations.IsSubquotient Y (S «μ» (F.exponentsAt v)) ∧
            δ.Occurs Y.coaction ∧
            (∀ W : Representations.{0} (P).pairCoordinates,
              W.IsIrreducible → Representations.IsSubquotient W (S «μ» (F.exponentsAt v)) →
                δ.Occurs W.coaction → Nonempty (CategoryTheory.Iso Y W)) ∧
            ∃ (M : Representations.{0} (P).pairCoordinates)
              (i : M ⟶ S «μ» (F.exponentsAt v)) (q : M ⟶ Y),
              Function.Injective (ClassicalFPP.Representations.linearMap i) ∧
                Function.Surjective (ClassicalFPP.Representations.linearMap q) ∧
                letI := M.coaction
                ∃ j : Hom ℂ A U M.V,
                  Function.Injective ((ClassicalFPP.Representations.linearMap q).comp j.toLinearMap) ∧
                  isotypic ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt v)) =
                    ((ClassicalFPP.Representations.linearMap i).comp j.toLinearMap).range ∧
                  ∃ (N₀ : Subrepresentation (ρ «μ» (F.exponentsAt 0)))
                    (q₀ : N₀.toRepresentation.IntertwiningMap
                      ((pointRepresentation Y.coaction).comp κ)),
                    Function.Surjective q₀ ∧
                      ∃ hU : isotypic ((pointRepresentation δ.action).comp κ)
                          (ρ «μ» (F.exponentsAt 0)) ≤ N₀.toSubmodule,
                        Function.Injective (fun u : isotypic ((pointRepresentation δ.action).comp κ)
                            (ρ «μ» (F.exponentsAt 0)) ↦ q₀ ⟨u, hU u.property⟩) ∧
                        (∃ hN : ∀ X u, u ∈ N₀.toSubmodule → π v X u ∈ N₀.toSubmodule,
                          ∀ X (u : N₀.toSubmodule),
                            q₀ ⟨π v X u, hN X u u.property⟩ = Y.action X (q₀ u)) ∧
                        ∃ hNU : ∀ (D₀ : UniversalEnvelopingAlgebra ℂ g) u,
                            u ∈ N₀.toSubmodule →
                              UniversalEnvelopingAlgebra.lift ℂ (π v) D₀ u ∈ N₀.toSubmodule,
                          ∀ (D₀ : UniversalEnvelopingAlgebra ℂ g) (u : N₀.toSubmodule),
                            q₀ ⟨UniversalEnvelopingAlgebra.lift ℂ (π v) D₀ u,
                              hNU D₀ u u.property⟩ =
                                UniversalEnvelopingAlgebra.lift ℂ Y.action D₀ (q₀ u) := by
      let := (S «μ» (F.exponentsAt v)).coaction
      refine (hocc v).elim fun f hf ↦ ?_
      have selected := ClassicalFPP.Representations.exists_irreducible_subquotient_preserving_compact_type
        (S «μ» (F.exponentsAt v)) (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
        δ.action δ.simple.2 f hf
      refine selected.elim fun Y hY₀ ↦ ?_
      refine hY₀.elim fun M hM ↦ ?_
      refine hM.elim fun i hi₀ ↦ ?_
      refine hi₀.elim fun q hq₀ ↦ ?_
      have hY := hq₀.1
      have hi := hq₀.2.1
      have hq := hq₀.2.2.1
      let := M.coaction
      let := Y.coaction
      refine hq₀.2.2.2.elim fun j hj₀ ↦ ?_
      have hji := hj₀.1
      have hj := hj₀.2
      let jY : Hom ℂ A U Y.V :=
        (ClassicalFPP.Representations.toComoduleHom
          (ClassicalFPP.Representations.morphism_intertwines q)).comp j
      have hjY : jY.toLinearMap ≠ 0 := by
        let : Nontrivial U := δ.simple.1
        obtain ⟨u, hu⟩ := exists_ne (0 : U)
        intro hz
        apply hu
        apply hj
        change jY u = jY 0
        exact (LinearMap.congr_fun hz u).trans (map_zero jY.toLinearMap).symm
      have hY_admissible : HasFiniteMultiplicities Y.coaction := by
        intro r c hc
        let := c
        let T := Hom ℂ A (Fin r → ℂ) (S «μ» (F.exponentsAt v)).V
        let : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
        let : Module.Finite ℂ T := hsource_admissible v r c hc
        let iC := ClassicalFPP.Representations.toComoduleHom
          (ClassicalFPP.Representations.morphism_intertwines i)
        let qC := ClassicalFPP.Representations.toComoduleHom
          (ClassicalFPP.Representations.morphism_intertwines q)
        let : Module.Finite ℂ (Hom ℂ A (Fin r → ℂ) M.V) :=
          Module.Finite.of_injective (RationalComodule.postcompose iC)
            (RationalComodule.postcompose_injective iC hi)
        exact Module.Finite.of_surjective (RationalComodule.postcompose qC)
          (RationalComodule.postcompose_surjective hred qC hq)
      have hsub : Representations.IsSubquotient Y (S «μ» (F.exponentsAt v)) :=
        ⟨M, i, q, hi, hq⟩
      have hyocc : δ.Occurs Y.coaction := ⟨jY, hjY⟩
      refine ⟨Y, hY, hY_admissible, hsub, hyocc, ?_, M, i, q, hi, hq, j, hj, ?_, ?_⟩
      · intro W hW hWsub hWocc
        exact ClassicalFPP.Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
          (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
          hred hY hW hsub hWsub δ.action δ.simple.2 hyocc hWocc
          (quaternionicResidualOrdinaryStandardModule_multiplicity_one
            s m δ «μ» (F.exponentsAt v) hδ)
      · let L := restrictionHomEquiv κ hsep δ.action (S «μ» (F.exponentsAt v)).coaction
        let fK := L f
        have hfK : fK ≠ 0 := fun h ↦ hf (congrArg Hom.toLinearMap
          (L.injective (h.trans L.map_zero.symm)))
        exact (isotypic_eq_range_of_multiplicity_one
          ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt v)) fK hfK (hmult v)).trans
          (congrArg LinearMap.range hji.symm)
      · let EK : Representation.Equiv (ρ «μ» (F.exponentsAt 0)) (ρ «μ» (F.exponentsAt v)) :=
          Representation.Equiv.mk (E v) (fun k ↦ LinearMap.ext fun u ↦
            (atPoint_natural (c := (S «μ» (F.exponentsAt 0)).coaction) (d := (S «μ» (F.exponentsAt v)).coaction)
              (κ k).ofConv (E v).toLinearMap (hE v) u).symm)
        let ρM := (pointRepresentation M.coaction).comp κ
        let ρY := (pointRepresentation Y.coaction).comp κ
        let iK₀ := restrictionHomEquiv κ hsep M.coaction (S «μ» (F.exponentsAt v)).coaction
          (ClassicalFPP.Representations.toComoduleHom (ClassicalFPP.Representations.morphism_intertwines i))
        let iK := EK.symm.toIntertwiningMap.comp iK₀
        let qK := restrictionHomEquiv κ hsep M.coaction Y.coaction
          (ClassicalFPP.Representations.toComoduleHom (ClassicalFPP.Representations.morphism_intertwines q))
        have hiK : Function.Injective iK := by
          intro u w hu
          exact hi ((E v).symm.injective hu)
        have hiLie (X : g) (z : M.V) : iK (M.action X z) = π v X (iK z) := by
          let L := ClassicalFPP.Representations.linearMap i
          have h₁ := (E v).apply_symm_apply (L (M.action X z))
          have h₂ := (ClassicalFPP.Representations.morphism_intertwines i).1 X z
          have h₃ := congrArg ((S «μ» (F.exponentsAt v)).action X) ((E v).apply_symm_apply (L z))
          exact (E v).injective ((h₁.trans h₂).trans
            (h₃.symm.trans (hπ v X ((E v).symm (L z))).symm))
        refine (hcompact_subquotient
          (ρ «μ» (F.exponentsAt 0)) ρM ρY iK hiK qK hq
          (π v) M.action Y.action hiLie
          (ClassicalFPP.Representations.morphism_intertwines q).1).elim fun N₀ hN₀ ↦ ?_
        refine hN₀.elim fun q₀ hquot ↦ ?_
        let : Representation.IsIrreducible ((pointRepresentation δ.action).comp κ) :=
          restriction_irreducible κ (quaternionicCompactPair_real_points (s + m) s).1 δ.action δ.simple
        let : Representation.IsSemisimpleRepresentation (ρ «μ» (F.exponentsAt 0)) :=
          restriction_semisimple κ (quaternionicCompactPair_real_points (s + m) s).1
            hred (S «μ» (F.exponentsAt 0)).coaction
        let L := restrictionHomEquiv κ hsep δ.action Y.coaction
        let fJ := L jY
        have hfJ : fJ ≠ 0 := fun h ↦ hjY (congrArg Hom.toLinearMap
          (L.injective (h.trans L.map_zero.symm)))
        refine (isotypic_in_subquotient_of_multiplicity_one
          ((pointRepresentation δ.action).comp κ) (ρ «μ» (F.exponentsAt 0)) ρY
          N₀ q₀ hquot.1 (hmult 0) fJ hfJ).elim fun hU hlowest ↦ ?_
        exact ⟨N₀, q₀, hquot.1, hU, hlowest.2, hquot.2⟩
    have hfamily := Classical.axiomOfChoice hselected
    exact hfamily
  · constructor
    · exact hmult 0
    · constructor
      · let := (S «μ» (F.exponentsAt 0)).coaction
        refine (hocc 0).elim fun j hj ↦ ?_
        exact ⟨j, fun hz ↦ hj (congrArg Hom.toLinearMap hz)⟩
      · exact quaternionicResidualOrdinaryStandard_exists_real_detecting_coefficient
          n m δ «μ» hμ hδ F π hcov
          (fun X u ↦ by simpa only [Complex.ofReal_one, one_mul] using hEval 1 X u)
          B hsB hpB hKB

end OriginalCompactReference


end ClassicalFPP.SectionFive
